/-
Bases of sorted monomials in elements that exchange up to lighter words.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SortedBasis
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bases of sorted monomials

Let finitely many generators of an algebra, with positive weights, exchange up to scalars and words
that are not longer and are lighter.  Then the sorted monomials span the algebra.  They are a basis
if there are as many independent elements as sorted monomials of every degree.

## Main results

* `FurtherProofs.QuiverAzumaya.lighter`: the span of the shorter and lighter words.
* `FurtherProofs.QuiverAzumaya.fallingWord`: the sorted words.
* `FurtherProofs.QuiverAzumaya.exists_isSortedBasis`: the basis.
-/

noncomputable section

open Matrix

namespace FurtherProofs.QuiverAzumaya

section Words

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {ι : Type*} {x : ι → A} {w : ι → ℕ}

variable (k x w) in
/-- The span of the words of length at most `n` and weight below `W`. -/
def lighter (n W : ℕ) : Submodule k A :=
  Submodule.span k {a | ∃ l : List ι, l.length ≤ n ∧ (l.map w).sum < W ∧ (l.map x).prod = a}

/-- Words multiply the lighter parts. -/
theorem prod_mul_lighter_mul_prod (a b : List ι) {n W : ℕ} {z : A} (hz : z ∈ lighter k x w n W) :
    (a.map x).prod * z * (b.map x).prod ∈ lighter k x w (a.length + n + b.length)
      ((a.map w).sum + W + (b.map w).sum) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, hw, rfl⟩ := hz
    rw [← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append]
    refine Submodule.subset_span ⟨_, ?_, ?_, rfl⟩
    · simp only [List.length_append]
      omega
    · simp only [List.map_append, List.sum_append]
      omega
  | zero => simp
  | add y z _ _ hy hz => simpa [mul_add, add_mul] using add_mem hy hz
  | smul r z _ hz => simpa [mul_smul_comm, smul_mul_assoc] using Submodule.smul_mem _ r hz

/-- Words with the same letters agree up to a scalar and lighter terms. -/
theorem perm_prod_lighter
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ lighter k x w 2 (w u + w v))
    {l l' : List ι} (h : l.Perm l') :
    ∃ c : k, (l.map x).prod - c • (l'.map x).prod ∈ lighter k x w l.length (l.map w).sum := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | cons u _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c, ?_⟩
    simpa [mul_sub, mul_smul_comm, add_comm] using prod_mul_lighter_mul_prod [u] [] hc
  | swap u v l =>
    obtain ⟨c, hc⟩ := hex v u
    refine ⟨c, ?_⟩
    simpa [sub_mul, smul_mul_assoc, mul_assoc, add_comm, add_left_comm, add_assoc] using
      prod_mul_lighter_mul_prod [] l hc
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨c', hc'⟩ := ih₂
    refine ⟨c * c', ?_⟩
    rw [h₁.length_eq, (h₁.map w).sum_eq] at hc ⊢
    rw [mul_smul, ← sub_add_sub_cancel _ (c • _), ← smul_sub]
    exact add_mem hc (Submodule.smul_mem _ c hc')

end Words

section Sorted

variable {m : ℕ}

/-- The word with given multiplicities, the smallest letter last. -/
def fallingWord (a : Fin m → ℕ) : List (Fin m) :=
  (∑ u, Multiset.replicate (a u) u).sort (· ≥ ·)

/-- The multiplicities of a sorted word. -/
theorem count_fallingWord (a : Fin m → ℕ) (u : Fin m) : (fallingWord a).count u = a u := by
  rw [← Multiset.coe_count, fallingWord, Multiset.sort_eq, Multiset.count_sum']
  simp [Multiset.count_replicate]

/-- A word is a permutation of the sorted word with its multiplicities. -/
theorem perm_fallingWord {l : List (Fin m)} {a : Fin m → ℕ} (h : ∀ u, l.count u = a u) :
    l.Perm (fallingWord a) :=
  List.perm_iff_count.2 fun u => by rw [count_fallingWord, h]

/-- The empty word. -/
theorem fallingWord_zero : fallingWord (0 : Fin m → ℕ) = [] := by
  simp [fallingWord]

/-- A letter that is not larger than those of a sorted word is added at its end. -/
theorem fallingWord_add_single {a : Fin m → ℕ} {u : Fin m} (h : ∀ v < u, a v = 0) :
    fallingWord (a + Pi.single u 1) = fallingWord a ++ [u] := by
  refine ((perm_fallingWord fun v => ?_).eq_of_pairwise' (r := (· ≥ ·)) ?_
    (Multiset.pairwise_sort _ _)).symm
  · rw [List.count_append, count_fallingWord, Pi.add_apply, List.count_singleton, Pi.single_apply]
    by_cases h : v = u <;> simp [h, Ne.symm]
  · refine List.pairwise_append.2 ⟨Multiset.pairwise_sort _ _, List.pairwise_singleton _ _,
      fun v hv u' hu' => ?_⟩
    obtain rfl := List.mem_singleton.1 hu'
    by_contra hlt
    have := List.count_pos_iff.2 hv
    rw [count_fallingWord, h v (not_le.1 hlt)] at this
    exact this.false

/-- The length of a sorted word. -/
theorem length_fallingWord (a : Fin m → ℕ) : (fallingWord a).length = ∑ u, a u := by
  simp [fallingWord]

/-- The weight of a sorted word. -/
theorem sum_map_fallingWord (w a : Fin m → ℕ) :
    ((fallingWord a).map w).sum = w ⬝ᵥ a := by
  have h : ((fallingWord a).map w).sum = Multiset.sumAddMonoidHom.comp
      (Multiset.mapAddMonoidHom w) (∑ u, Multiset.replicate (a u) u) := by
    conv_rhs => rw [← Multiset.sort_eq (∑ u, Multiset.replicate (a u) u) (· ≥ ·)]
    rfl
  rw [h, map_sum, dotProduct]
  simp [mul_comm]

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {x : Fin m → A} {w : Fin m → ℕ}

/-- A word is a combination of sorted monomials that are not longer or heavier. -/
theorem prod_mem_span_fallingWord
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ lighter k x w 2 (w u + w v))
    (l : List (Fin m)) : (l.map x).prod ∈ Submodule.span k {b | ∃ a : Fin m → ℕ,
      ∑ u, a u ≤ l.length ∧ w ⬝ᵥ a ≤ (l.map w).sum ∧ ((fallingWord a).map x).prod = b} := by
  generalize hW : (l.map w).sum = W
  induction W using Nat.strong_induction_on generalizing l with
  | _ W ih =>
    have hp : l.Perm (fallingWord fun u => l.count u) := perm_fallingWord fun _ => rfl
    obtain ⟨c, hc⟩ := perm_prod_lighter hex hp
    rw [← sub_add_cancel (l.map x).prod (c • ((fallingWord fun u => l.count u).map x).prod)]
    refine add_mem (Submodule.span_le.2 ?_ hc) (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ?_, ?_, rfl⟩))
    · rintro _ ⟨l', hl', hw', rfl⟩
      rw [hW] at hw'
      refine Submodule.span_mono ?_ (ih _ hw' l' rfl)
      rintro _ ⟨a, ha, ha', rfl⟩
      exact ⟨a, ha.trans hl', ha'.trans hw'.le, rfl⟩
    · rw [← length_fallingWord, hp.length_eq]
    · rw [← sum_map_fallingWord, ← hW, (hp.map w).sum_eq]

/-- The words of length at most `n` are combinations of sorted monomials of degree at most `n`. -/
theorem pow_le_span_fallingWord
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ lighter k x w 2 (w u + w v)) (n : ℕ) :
    Submodule.span k (insert 1 (Set.range x)) ^ n ≤ Submodule.span k
      {b | ∃ a : Fin m → ℕ, ∑ u, a u ≤ n ∧ ((fallingWord a).map x).prod = b} := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono (Set.singleton_subset_iff.2 ⟨0, by simp, ?_⟩)
    rw [fallingWord_zero, List.map_nil, List.prod_nil]
  | succ n ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨y, hy, _, ⟨a, ha, rfl⟩, rfl⟩
    rcases hy with rfl | ⟨u, rfl⟩
    · exact Submodule.subset_span ⟨a, ha.trans n.le_succ, (one_mul _).symm⟩
    · refine Submodule.span_mono ?_ (prod_mem_span_fallingWord hex (u :: fallingWord a))
      rintro _ ⟨b, hb, -, rfl⟩
      refine ⟨b, hb.trans ?_, rfl⟩
      rw [List.length_cons, length_fallingWord]
      omega

end Sorted

section Basis

variable {k S : Type*} [Field k] [Ring S] [Algebra k S] {m : ℕ}

variable {x : Fin m → S} {w : Fin m → ℕ}

/-- If there are as many independent elements as sorted monomials of every degree, then the sorted
monomials are independent, and lie in the span of these elements. -/
theorem linearIndependent_fallingWord
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ lighter k x w 2 (w u + w v))
    {y : (Fin m → ℕ) → S}
    (hy : ∀ a, y a ∈ Submodule.span k (insert 1 (Set.range x)) ^ ∑ u, a u)
    (hind : LinearIndependent k y) :
    LinearIndependent k (fun a => ((fallingWord a).map x).prod) ∧
      ∀ a, ((fallingWord a).map x).prod ∈ Submodule.span k (Set.range y) := by
  have h1 : (1 : S) ∈ Submodule.span k (insert 1 (Set.range x)) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hmono : Monotone fun n => Submodule.span k (insert 1 (Set.range x)) ^ n :=
    pow_right_monotone (Submodule.one_le.2 h1)
  have key : ∀ n, LinearIndependent k (fun a : {a : Fin m → ℕ // ∑ u, a u ≤ n} =>
      ((fallingWord a).map x).prod) ∧ ∀ a : Fin m → ℕ, ∑ u, a u ≤ n →
        ((fallingWord a).map x).prod ∈ Submodule.span k (Set.range y) := by
    intro n
    let I := {a : Fin m → ℕ // ∑ u, a u ≤ n}
    have : Finite I := Set.Finite.subset (Set.finite_Iic fun _ : Fin m => n) fun a ha u =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans ha
    have := Fintype.ofFinite I
    let s : I → S := fun a => ((fallingWord a).map x).prod
    let y' : I → S := fun a => y a
    have hle : Submodule.span k (Set.range y') ≤ Submodule.span k (Set.range s) := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
      refine Submodule.span_mono ?_ (pow_le_span_fallingWord hex n (hmono a.2 (hy a)))
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    have hfin := FiniteDimensional.span_of_finite k (Set.finite_range s)
    have hc : Fintype.card I = Module.finrank k (Submodule.span k (Set.range y')) :=
      (finrank_span_eq_card (hind.comp _ Subtype.val_injective)).symm
    refine ⟨linearIndependent_iff_card_le_finrank_span.2 (hc.le.trans
      (Submodule.finrank_mono hle)), fun a ha => ?_⟩
    have h := Submodule.eq_of_le_of_finrank_le hle ((finrank_range_le_card s).trans hc.le)
    have hs : s ⟨a, ha⟩ ∈ Submodule.span k (Set.range y') := h ▸ Submodule.subset_span ⟨_, rfl⟩
    exact Submodule.span_mono (Set.range_comp_subset_range Subtype.val y) hs
  refine ⟨linearIndependent_iff_finset_linearIndependent.2 fun s => ?_,
    fun a => (key _).2 a le_rfl⟩
  exact (key (s.sup fun a => ∑ u, a u)).1.comp
    (fun a : s => ⟨a, Finset.le_sup (f := fun a => ∑ u, a u) a.2⟩)
    fun a b h => Subtype.ext (Subtype.mk.inj h)

/-- **A basis of sorted monomials**, if there are as many independent elements as sorted monomials
of every degree.  These elements span the algebra too. -/
theorem exists_isSortedBasis (hw : ∀ u, 0 < w u) (htop : Algebra.adjoin k (Set.range x) = ⊤)
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ lighter k x w 2 (w u + w v))
    {y : (Fin m → ℕ) → S}
    (hy : ∀ a, y a ∈ Submodule.span k (insert 1 (Set.range x)) ^ ∑ u, a u)
    (hind : LinearIndependent k y) :
    (∃ b : Module.Basis (Fin m → ℕ) k S, IsSortedBasis w b) ∧
      Submodule.span k (Set.range y) = ⊤ := by
  obtain ⟨hli, hmem⟩ := linearIndependent_fallingWord hex hy hind
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun a => ((fallingWord a).map x).prod) := by
    rw [← Algebra.top_toSubmodule, ← htop, Algebra.adjoin_eq_span, Submodule.span_le]
    intro a ha
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure ha
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map x) := by
      rw [Set.range_list_map]
      exact hl
    refine Submodule.span_mono ?_ (prod_mem_span_fallingWord hex l)
    rintro _ ⟨a, -, -, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨⟨.mk hli hspan, hw, ?_, fun a u h => ?_, fun a c e he => ?_⟩, ?_⟩
  · rw [Module.Basis.mk_apply, fallingWord_zero, List.map_nil, List.prod_nil]
  · have h0 := fallingWord_add_single (a := 0) (u := u) fun _ _ => rfl
    rw [zero_add, fallingWord_zero, List.nil_append] at h0
    simp only [Module.Basis.mk_apply, fallingWord_add_single h, h0, List.map_append,
      List.prod_append]
  · by_cases hac : e = a + c
    · exact .inl hac
    right
    have hp : (fallingWord a ++ fallingWord c).Perm (fallingWord (a + c)) :=
      perm_fallingWord fun u => by
        rw [List.count_append, count_fallingWord, count_fallingWord, Pi.add_apply]
    obtain ⟨r, hr⟩ := perm_prod_lighter hex hp
    rw [List.map_append, List.sum_append, sum_map_fallingWord, sum_map_fallingWord,
      ← dotProduct_add] at hr
    set b : Module.Basis (Fin m → ℕ) k S := .mk hli hspan
    have hb : ∀ a, b a = ((fallingWord a).map x).prod := fun a => Module.Basis.mk_apply ..
    have hz : b a * b c - r • b (a + c) ∈ Submodule.span k (b '' {e | w ⬝ᵥ e < w ⬝ᵥ (a + c)}) := by
      rw [hb, hb, hb, ← List.prod_append, ← List.map_append]
      refine Submodule.span_le.2 ?_ hr
      rintro _ ⟨l, -, hl, rfl⟩
      refine Submodule.span_mono ?_ (prod_mem_span_fallingWord hex l)
      rintro _ ⟨e, -, he, rfl⟩
      exact ⟨e, he.trans_lt hl, hb e⟩
    refine b.mem_span_image.1 hz (Finsupp.mem_support_iff.2 ?_)
    rwa [map_sub, map_smul, b.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hac, smul_zero, sub_zero]
  · refine eq_top_iff.2 (hspan.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    exact hmem a

end Basis

end FurtherProofs.QuiverAzumaya

end
