/-
The Hilbert function of a module over operators that commute up to factors is a polynomial.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PolynomialSum
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Multiset.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hilbert functions over operators which commute up to factors

Finite-dimensional subspaces `H n` of a vector space and operators `c i` are given, which take `H n`
onto `H (n + 1)` together.  The operators have weights, of which finitely many lie below any bound,
and commute up to a factor and up to products of lower weight.  Then the dimension of `H n` is a
polynomial in `n` for large `n`.

The words in the `c i` are ordered by their letters, first by weight.  Let `U a` be the subspace of
the vectors of `H 0` which the word with the letters `a` takes into the span of the earlier words.
It grows with `a`, and the dimension of `H n` is the sum of the codimensions of the `U a` with `n`
letters.  Only finitely many letters `i` have `U {i} ≠ H 0`.

* `FurtherProofs.QuiverAzumaya.exists_finrank_eq_sum`: the dimension as a sum.
* `FurtherProofs.QuiverAzumaya.exists_polynomial_finrank`: the dimension as a polynomial.
-/

open Finset

namespace FurtherProofs.QuiverAzumaya

universe u
variable {K M : Type*} {ι : Type u} [Field K] [AddCommGroup M] [Module K M]

/-- The finite multisets have a linear order which goes by weight first and is kept by adding an
element. -/
theorem exists_multiset_order (w : ι → ℝ) :
    ∃ (Γ : Type u) (_ : LinearOrder Γ) (f : Multiset ι → Γ), Function.Injective f ∧
      (∀ i a b, f a < f b → f (i ::ₘ a) < f (i ::ₘ b)) ∧
      ∀ a b, (a.map w).sum < (b.map w).sum → f a < f b := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let f (a : Multiset ι) : ℝ ×ₗ Lex (ι →₀ ℕ) :=
    toLex ((a.map w).sum, toLex (Multiset.toFinsupp a))
  refine ⟨ℝ ×ₗ Lex (ι →₀ ℕ), inferInstance, f, fun a b h => ?_, fun i a b h => ?_, fun a b h => ?_⟩
  · exact Multiset.toFinsupp.injective (toLex.injective (congrArg Prod.snd (toLex.injective h)))
  · simp only [f, Prod.Lex.toLex_lt_toLex, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.sum_add, map_add] at h ⊢
    refine h.imp (fun h => by simpa using h) fun h => ⟨by simpa using h.1, ?_⟩
    exact add_lt_add_right h.2 _
  · exact Prod.Lex.toLex_lt_toLex.2 (.inl h)

/-- Only finitely many multisets of a given cardinality have weight at most `x`. -/
theorem finite_card_eq_and_sum_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hfin : ∀ x, {i | w i ≤ x}.Finite)
    (n : ℕ) (x : ℝ) : {a : Multiset ι | a.card = n ∧ (a.map w).sum ≤ x}.Finite := by
  classical
  refine (Set.finite_Iic (n • (hfin x).toFinset.val)).subset fun a ⟨ha, hx⟩ =>
    Multiset.le_iff_count.2 fun i => ?_
  rw [Multiset.count_nsmul]
  by_cases hi : i ∈ a
  · rw [Multiset.count_eq_one_of_mem (hfin x).toFinset.nodup, mul_one, ← ha]
    · exact Multiset.count_le_card _ _
    · exact ((hfin x).mem_toFinset).2 ((Multiset.single_le_sum (by simpa using fun i _ => hw i) _
        (Multiset.mem_map_of_mem w hi)).trans hx)
  · simp [Multiset.count_eq_zero_of_notMem hi]

/-- If the operators `c i` commute up to a factor and up to words of lower weight, then two words
with the same letters agree up to a factor and up to words of lower weight. -/
theorem exists_prod_map_sub_smul_mem {c : ι → Module.End K M} {w : ι → ℝ}
    (hcomm : ∀ i j, ∃ s : K, s ≠ 0 ∧ c i * c j - s • (c j * c i) ∈
      Submodule.span K {f | ∃ i' j', w i' + w j' < w i + w j ∧ f = c i' * c j'})
    {l l' : List ι} (h : l.Perm l') :
    ∃ s : K, s ≠ 0 ∧ (l.map c).prod - s • (l'.map c).prod ∈
      Submodule.span K {f | ∃ m : List ι, m.length = l.length ∧ (m.map w).sum < (l.map w).sum ∧
        f = (m.map c).prod} := by
  induction h with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | @cons i l l' h ih =>
    obtain ⟨s, hs, h⟩ := ih
    refine ⟨s, hs, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_smul_comm, ← mul_sub]
    refine (Submodule.span_le (p := (Submodule.span K _).comap (LinearMap.mulLeft K (c i)))).2 ?_ h
    rintro _ ⟨m, hm, hw, rfl⟩
    exact Submodule.subset_span ⟨i :: m, by simp [hm], by simpa using hw, by simp⟩
  | swap i j l =>
    obtain ⟨s, hs, h⟩ := hcomm j i
    refine ⟨s, hs, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← smul_mul_assoc, ← sub_mul]
    refine (Submodule.span_le
      (p := (Submodule.span K _).comap (LinearMap.mulRight K (l.map c).prod))).2 ?_ h
    rintro _ ⟨i', j', hw, rfl⟩
    exact Submodule.subset_span ⟨i' :: j' :: l, by simp, by simpa [← add_assoc] using hw,
      by simp [mul_assoc]⟩
  | @trans l l' l'' h h' ih ih' =>
    obtain ⟨s, hs, hl⟩ := ih
    obtain ⟨s', hs', hl'⟩ := ih'
    refine ⟨s * s', mul_ne_zero hs hs', ?_⟩
    rw [← h.length_eq, ← (h.map w).sum_eq] at hl'
    convert add_mem hl (Submodule.smul_mem _ s hl') using 1
    rw [smul_sub, smul_smul, sub_add_sub_cancel]

/-- The dimension of the sum of `X` and the image of `V` under `f`. -/
theorem finrank_sup_map_add_finrank_comap (X V : Submodule K M) [FiniteDimensional K X]
    [FiniteDimensional K V] (f : Module.End K M) :
    Module.finrank K (X ⊔ V.map f : Submodule K M) +
      Module.finrank K ((X.comap f).comap V.subtype) = Module.finrank K X + Module.finrank K V := by
  have h := (X.mkQ ∘ₗ f ∘ₗ V.subtype).finrank_range_add_finrank_ker
  have h' := (X.mkQ ∘ₗ (X ⊔ V.map f).subtype).finrank_range_add_finrank_ker
  have hr : (X.mkQ ∘ₗ f ∘ₗ V.subtype).range = (X.mkQ ∘ₗ (X ⊔ V.map f).subtype).range := by
    simp [LinearMap.range_comp]
  have hk : (X.mkQ ∘ₗ f ∘ₗ V.subtype).ker = (X.comap f).comap V.subtype := by
    simp [LinearMap.ker_comp, Submodule.comap_comp]
  have hk' : (X.mkQ ∘ₗ (X ⊔ V.map f).subtype).ker = X.comap (X ⊔ V.map f).subtype := by
    simp [LinearMap.ker_comp]
  rw [hr, hk] at h
  rw [hk', (Submodule.comapSubtypeEquivOfLe le_sup_left).finrank_eq] at h'
  omega

/-- The dimension of a sum of images of `V`, added one after the other in the order of `k`: each
adds the codimension of the vectors that it takes into the sum of the earlier ones. -/
theorem finrank_biSup_map {T Γ : Type*} [LinearOrder Γ] {k : T → Γ} (hk : Function.Injective k)
    {V : Submodule K M} [FiniteDimensional K V] {P : T → Module.End K M} {F : T → Submodule K M}
    {S : Finset T} (hF : ∀ t ∈ S, F t = ⨆ u ∈ S, ⨆ _ : k u < k t, V.map (P u)) :
    Module.finrank K (⨆ t ∈ S, V.map (P t) : Submodule K M) =
      ∑ t ∈ S, (Module.finrank K V - Module.finrank K (((F t).comap (P t)).comap V.subtype)) := by
  classical
  induction S using Finset.induction_on_max_value k with
  | empty =>
    rw [show (⨆ t ∈ (∅ : Finset T), V.map (P t)) = ⊥ by simp]
    simp
  | insert a s ha hmax ih =>
    have hFa : F a = ⨆ t ∈ s, V.map (P t) := by
      rw [hF a (by simp), Finset.iSup_insert]
      simp only [lt_irrefl, iSup_false, bot_sup_eq]
      exact biSup_congr fun t ht => iSup_pos ((hmax t ht).lt_of_ne fun h => ha (hk h ▸ ht))
    have : FiniteDimensional K (F a) := by
      rw [hFa, ← Finset.sup_eq_iSup]
      infer_instance
    have h := finrank_sup_map_add_finrank_comap (F a) V (P a)
    have h' := Submodule.finrank_le (((F a).comap (P a)).comap V.subtype)
    rw [Finset.iSup_insert, sum_insert ha, ← ih, sup_comm, ← hFa]
    · omega
    · intro t ht
      rw [hF t (by simp [ht]), Finset.iSup_insert]
      simp [(hmax t ht).not_gt]

/-- Induction on words of a given length, by an order with finite initial segments. -/
theorem word_induction {Γ : Type*} [LinearOrder Γ] {f : Multiset ι → Γ}
    (hf : ∀ (n : ℕ) (a : Multiset ι), {b : Multiset ι | b.card = n ∧ f b ≤ f a}.Finite)
    {p : List ι → Prop}
    (h : ∀ l : List ι, (∀ m : List ι, m.length = l.length → f m < f l → p m) → p l)
    (l : List ι) : p l := by
  induction hn : {b : Multiset ι | b.card = l.length ∧ f b < f l}.ncard using
    Nat.strong_induction_on generalizing l with
  | h n ih =>
    refine h l fun m hm hl => ih _ ?_ m rfl
    rw [← hn, hm]
    refine Set.ncard_lt_ncard ⟨fun b hb => ⟨hb.1, hb.2.trans hl⟩, fun h => ?_⟩
      ((hf l.length l).subset fun b hb => ⟨hb.1, hb.2.le⟩)
    exact lt_irrefl _ (h (show (m : Multiset ι) ∈ _ from ⟨by simpa using hm, hl⟩)).2

/-- If the operators `c i` take `H n` onto `H (n + 1)` together, then `H n` is the sum of the images
of `H 0` under the words of length `n`. -/
theorem eq_iSup_map_prod {H : ℕ → Submodule K M} {c : ι → Module.End K M}
    (hgen : ∀ n, H (n + 1) = ⨆ i, (H n).map (c i)) (n : ℕ) :
    H n = ⨆ l : {l : List ι // l.length = n}, (H 0).map (l.1.map c).prod := by
  induction n with
  | zero =>
    refine le_antisymm (le_iSup_of_le ⟨[], rfl⟩ ?_) (iSup_le ?_)
    · simp [Module.End.one_eq_id]
    · rintro ⟨l, hl⟩
      simp [List.length_eq_zero_iff.1 hl, Module.End.one_eq_id]
  | succ n ih =>
    rw [hgen, ih]
    simp only [Submodule.map_iSup]
    refine le_antisymm (iSup₂_le fun i l => le_iSup_of_le ⟨i :: l.1, by simp [l.2]⟩ ?_)
      (iSup_le ?_)
    · simp [Submodule.map_comp, Module.End.mul_eq_comp]
    · rintro ⟨_ | ⟨i, l⟩, hl⟩
      · simp at hl
      · refine le_iSup₂_of_le i ⟨l, by simpa using hl⟩ ?_
        simp [Submodule.map_comp, Module.End.mul_eq_comp]

/-- **The dimension of `H n` is the sum of an antitone function over the tuples of total `n`** if
the operators `c i` take `H n` onto `H (n + 1)` together and commute up to factors and lower
weight. -/
theorem exists_finrank_eq_sum (H : ℕ → Submodule K M) [∀ n, FiniteDimensional K (H n)]
    (c : ι → Module.End K M) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hfin : ∀ x, {i | w i ≤ x}.Finite)
    (hcomm : ∀ i j, ∃ s : K, s ≠ 0 ∧ c i * c j - s • (c j * c i) ∈
      Submodule.span K {f | ∃ i' j', w i' + w j' < w i + w j ∧ f = c i' * c j'})
    (hgen : ∀ n, H (n + 1) = ⨆ i, (H n).map (c i)) :
    ∃ (d : ℕ) (r : (Fin d → ℕ) → ℕ), Antitone r ∧
      ∀ n, Module.finrank K (H n) = ∑ a ∈ Nat.antidiagonalTuple d n, r a := by
  classical
  obtain ⟨Γ, _, f, hf, hcons, hlt⟩ := exists_multiset_order w
  have hbelow (n : ℕ) (a : Multiset ι) : {b : Multiset ι | b.card = n ∧ f b ≤ f a}.Finite :=
    (finite_card_eq_and_sum_le hw hfin n (a.map w).sum).subset
      fun b hb => ⟨hb.1, not_lt.1 fun h => (hlt _ _ h).not_ge hb.2⟩
  let F (a : Multiset ι) : Submodule K M :=
    ⨆ m : {m : List ι // m.length = a.card ∧ f m < f a}, (H 0).map (m.1.map c).prod
  let P (a : Multiset ι) : Module.End K M := (a.toList.map c).prod
  let U (a : Multiset ι) : Submodule K (H 0) := ((F a).comap (P a)).comap (H 0).subtype
  have hF {m : List ι} {a : Multiset ι} (hm : m.length = a.card) (h : f m < f a) :
      (H 0).map (m.map c).prod ≤ F a := le_iSup_of_le ⟨m, hm, h⟩ le_rfl
  have hperm {l l' : List ι} (h : l.Perm l') : ∃ s : K, s ≠ 0 ∧ ∀ v ∈ H 0,
      (l.map c).prod v - s • (l'.map c).prod v ∈ F l := by
    obtain ⟨s, hs, h⟩ := exists_prod_map_sub_smul_mem hcomm h
    refine ⟨s, hs, fun v hv => ?_⟩
    refine (Submodule.span_le (p := (F l).comap (LinearMap.applyₗ v))).2 ?_ h
    rintro _ ⟨m, hm, hw, rfl⟩
    exact hF (by simpa using hm) (hlt _ _ (by simpa using hw)) (Submodule.mem_map_of_mem hv)
  have hU (i : ι) (a : Multiset ι) : U a ≤ U (i ::ₘ a) := by
    intro v hv
    obtain ⟨s, hs, h⟩ := hperm (l := (i ::ₘ a).toList) (l' := i :: a.toList)
      (by rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe]; simp)
    have hi : (F a).map (c i) ≤ F (i ::ₘ a) := by
      simp only [F, Submodule.map_iSup]
      refine iSup_le fun ⟨m, hm, h⟩ => le_trans (le_of_eq ?_)
        (hF (m := i :: m) (by simp [hm]) (hcons i _ _ h))
      simp [Submodule.map_comp, Module.End.mul_eq_comp]
    rw [Multiset.coe_toList] at h
    simpa [U, P] using add_mem (h v v.2) ((F _).smul_mem s (hi (Submodule.mem_map_of_mem hv)))
  have hmono {a b : Multiset ι} (h : a ≤ b) : U a ≤ U b := by
    obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h
    rw [add_comm]
    induction t using Multiset.induction_on with
    | empty => simp
    | cons i t ih =>
      rw [Multiset.cons_add]
      exact (ih (by simp)).trans (hU _ _)
  have htop (n : ℕ) : {a : Multiset ι | a.card = n ∧ U a ≠ ⊤}.Finite := by
    obtain ⟨L, hL⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
      ((Submodule.fg_iff_compact (H n)).1 (Module.Finite.iff_fg.1 inferInstance)) _
      (eq_iSup_map_prod hgen n).le
    refine (L.finite_toSet.biUnion fun l _ => hbelow n l.1).subset fun a ⟨ha, h⟩ => ?_
    contrapose! h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ha, true_and, not_exists, not_le] at h
    have hn : H n ≤ F a := hL.trans (iSup₂_le fun l hl => hF (by rw [l.2, ha]) (h l hl))
    refine eq_top_iff.2 fun v _ => hn ?_
    rw [eq_iSup_map_prod hgen n]
    exact Submodule.mem_iSup_of_mem ⟨a.toList, by simpa using ha⟩ (Submodule.mem_map_of_mem v.2)
  have hJ : {i | U {i} ≠ ⊤}.Finite :=
    ((htop 1).preimage (f := fun i : ι => ({i} : Multiset ι))
      fun _ _ _ _ h => Multiset.singleton_inj.1 h).subset fun i hi => ⟨by simp, hi⟩
  let J := hJ.toFinset
  let e : Fin J.card ≃ J := J.equivFin.symm
  let g (x : Fin J.card → ℕ) : Multiset ι := ∑ i, x i • {(e i : ι)}
  have hcard (x : Fin J.card → ℕ) : (g x).card = ∑ i, x i := by simp [g]
  have hg : Function.Injective g := by
    intro x y h
    funext i
    have := congrArg (Multiset.count (e i : ι)) h
    simpa [g, Multiset.count_sum', Multiset.count_singleton] using this
  have hsurj {a : Multiset ι} (ha : U a ≠ ⊤) : ∃ x, g x = a := by
    have h {i : ι} (hi : i ∈ a) : i ∈ J := hJ.mem_toFinset.2
      fun h => ha (top_le_iff.1 (h ▸ hmono (Multiset.singleton_le.2 hi)))
    refine ⟨fun i => a.count (e i : ι), Multiset.ext.2 fun i => ?_⟩
    simp only [g, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    by_cases hi : i ∈ a
    · rw [sum_eq_single (e.symm ⟨i, h hi⟩)]
      · simp
      · intro j _ hj
        rw [if_neg fun h => hj (by simp [h]), mul_zero]
      · simp
    · rw [Multiset.count_eq_zero_of_notMem hi]
      refine sum_eq_zero fun j _ => ?_
      split_ifs with h
      · rw [← h, Multiset.count_eq_zero_of_notMem hi, zero_mul]
      · rw [mul_zero]
  refine ⟨J.card, fun x => Module.finrank K (H 0) - Module.finrank K (U (g x)),
    fun x y h => ?_, fun n => ?_⟩
  · exact Nat.sub_le_sub_left (Submodule.finrank_mono (hmono (sum_le_sum fun i _ =>
      nsmul_le_nsmul_left zero_le (h i)))) _
  have hP {x : Fin J.card → ℕ} {n : ℕ} (hx : x ∈ Nat.antidiagonalTuple J.card n) :
      (g x).toList.length = n := by
    rw [Multiset.length_toList, hcard, Nat.mem_antidiagonalTuple.1 hx]
  have hspan (l : List ι) : (H 0).map (l.map c).prod ≤ ⨆ x ∈ Nat.antidiagonalTuple J.card l.length,
      ⨆ _ : f (g x) ≤ f l, (H 0).map (P (g x)) := by
    induction l using word_induction hbelow with
    | h l ih =>
      have hl : F l ≤ ⨆ x ∈ Nat.antidiagonalTuple J.card l.length,
          ⨆ _ : f (g x) ≤ f l, (H 0).map (P (g x)) := by
        refine iSup_le fun ⟨m, hm, h⟩ => (ih m (by simpa using hm) h).trans ?_
        rw [show m.length = l.length by simpa using hm]
        exact iSup₂_mono fun x _ => iSup_mono' fun hx => ⟨hx.trans h.le, le_rfl⟩
      obtain ⟨s, hs, h⟩ := hperm (Multiset.coe_eq_coe.1 (Multiset.coe_toList (l : Multiset ι)).symm)
      rintro _ ⟨v, hv, rfl⟩
      rw [← sub_add_cancel ((l.map c).prod v) (s • P l v)]
      refine add_mem (hl (h v hv)) (Submodule.smul_mem _ s ?_)
      by_cases ht : U l = ⊤
      · exact hl (show ⟨v, hv⟩ ∈ U l from ht ▸ Submodule.mem_top)
      · obtain ⟨x, hx⟩ := hsurj ht
        have hl : x ∈ Nat.antidiagonalTuple J.card l.length := by
          rw [Nat.mem_antidiagonalTuple, ← hcard, hx, Multiset.coe_card]
        rw [← hx]
        exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hl
          (Submodule.mem_iSup_of_mem le_rfl (Submodule.mem_map_of_mem hv)))
  refine (congrArg (fun X : Submodule K M => Module.finrank K X) (le_antisymm ?_ ?_)).trans
    (finrank_biSup_map (hf.comp hg) (P := P ∘ g) (F := F ∘ g) fun x hx => le_antisymm ?_ ?_)
  · rw [eq_iSup_map_prod hgen n]
    refine iSup_le fun ⟨l, hl⟩ => (hspan l).trans ?_
    rw [hl]
    exact iSup₂_mono fun x _ => iSup_le fun _ => le_rfl
  · rw [eq_iSup_map_prod hgen n]
    exact iSup₂_le fun x hx => le_iSup_of_le ⟨(g x).toList, hP hx⟩ le_rfl
  · refine iSup_le fun ⟨m, hm, h⟩ => (hspan m).trans ?_
    rw [hm, hcard, Nat.mem_antidiagonalTuple.1 hx]
    exact iSup₂_mono fun y _ => iSup_mono' fun hy => ⟨hy.trans_lt h, le_rfl⟩
  · refine iSup₂_le fun y hy => iSup_le fun h => hF ?_ ?_
    · rw [hP hy, hcard, Nat.mem_antidiagonalTuple.1 hx]
    · simpa using h

/-- **The Hilbert function is a polynomial for large arguments**: so is the dimension of `H n` if,
from some `k` on, the operators `c i` take `H n` onto `H (n + 1)` together, and if they commute up
to factors and lower weight. -/
theorem exists_polynomial_finrank (H : ℕ → Submodule K M) [∀ n, FiniteDimensional K (H n)]
    (c : ι → Module.End K M) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hfin : ∀ x, {i | w i ≤ x}.Finite)
    (hcomm : ∀ i j, ∃ s : K, s ≠ 0 ∧ c i * c j - s • (c j * c i) ∈
      Submodule.span K {f | ∃ i' j', w i' + w j' < w i + w j ∧ f = c i' * c j'})
    {k : ℕ} (hgen : ∀ n ≥ k, H (n + 1) = ⨆ i, (H n).map (c i)) :
    ∃ (P : Polynomial ℂ) (N : ℕ), ∀ n ≥ N, (Module.finrank K (H n) : ℂ) = P.eval (n : ℂ) := by
  obtain ⟨d, r, hr, h⟩ := exists_finrank_eq_sum (fun n => H (k + n)) c w hw hfin hcomm
    fun n => hgen (k + n) (by omega)
  obtain ⟨P, N, hP⟩ := exists_polynomial_sum_antidiagonalTuple hr
  refine ⟨P.comp (.X - .C (k : ℂ)), N + k, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  simpa [← h] using hP m (by omega)

end FurtherProofs.QuiverAzumaya
