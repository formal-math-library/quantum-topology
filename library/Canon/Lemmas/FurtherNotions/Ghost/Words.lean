/-
Products of the modes of the ghosts at the vacuum.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Existence

/-!
# Products of ghost modes

The vectors of the Fock space of the ghosts are combinations of products of functions and one-forms
at the vacuum.  A subspace is everything when it contains the image of the locally constant
functions, the vectors of a wrong charge and the vector of the zero modes, and allows to reduce
functions to polar parts and power series.

## Main results

* `FurtherNotions.Ghost.map_prod_eq_zero`, `FurtherNotions.Ghost.map_prod_perm`: products of anticommuting
  operators.
* `FurtherNotions.Ghost.eq_top_of_reduction`: the criterion.
-/

noncomputable section

open FarTopology.ConformalBlocks.Connection (monomialAt residueSum)
open CFT.InsertionData (powerTuples)

namespace FurtherNotions.Ghost

section Anticommuting

variable {α V : Type*} [AddCommGroup V] [Module ℂ V] {A : α → Module.End ℂ V}

/-- An operator passes a product of operators with which it anticommutes. -/
theorem apply_map_prod {X : Module.End ℂ V} {l : List α}
    (h : ∀ a ∈ l, ∀ v, X (A a v) = -A a (X v)) (v : V) :
    X ((l.map A).prod v) = (-1 : ℂ) ^ l.length • (l.map A).prod (X v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), map_smul, List.length_cons, pow_succ,
      mul_neg_one, neg_smul, Module.End.mul_apply]

variable (hA : ∀ a b v, A a (A b v) = -A b (A a v))

include hA

/-- An anticommuting operator has the square zero. -/
theorem apply_apply_eq_zero (a : α) (v : V) : A a (A a v) = 0 := by
  have h : (2 : ℂ) • A a (A a v) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hA]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- **A product of anticommuting operators with a repeated factor vanishes.** -/
theorem map_prod_eq_zero {l : List α} (hl : ¬l.Nodup) (v : V) : (l.map A).prod v = 0 := by
  induction l with
  | nil => exact absurd List.nodup_nil hl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    by_cases ha : a ∈ l
    · clear ih hl
      induction l with
      | nil => exact absurd ha List.not_mem_nil
      | cons b l ih =>
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
        rcases List.mem_cons.1 ha with rfl | ha
        · exact apply_apply_eq_zero hA _ _
        · rw [hA, ih ha, map_zero, neg_zero]
    · rw [ih fun h => hl (List.nodup_cons.2 ⟨ha, h⟩), map_zero]

/-- **A product of anticommuting operators in another order** is the same up to a sign. -/
theorem map_prod_perm {l l' : List α} (h : l.Perm l') :
    ∃ ε : ℂ, ∀ v, (l.map A).prod v = ε • (l'.map A).prod v := by
  induction h with
  | nil => exact ⟨1, fun v => (one_smul ℂ _).symm⟩
  | cons a _ ih =>
    obtain ⟨ε, hε⟩ := ih
    refine ⟨ε, fun v => ?_⟩
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hε, map_smul]
    rfl
  | swap a b l =>
    refine ⟨-1, fun v => ?_⟩
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, hA, neg_one_smul]
    rfl
  | trans _ _ ih ih' =>
    obtain ⟨ε, hε⟩ := ih
    obtain ⟨ε', hε'⟩ := ih'
    exact ⟨ε * ε', fun v => by rw [hε, hε', smul_smul]⟩

end Anticommuting

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The span of the products of functions and of fewer than `l` one-forms at the vacuum. -/
def wordSpan (l : ℕ) : Submodule ℂ (Fock ι) :=
  Submodule.span ℂ {v | ∃ ys zs : List (ι → LaurentSeries ℂ), zs.length < l ∧
    v = (ys.map functionMode).prod ((zs.map formMode).prod (vacuum ι))}

theorem wordSpan_mono {l l' : ℕ} (h : l ≤ l') : wordSpan ι l ≤ wordSpan ι l' :=
  Submodule.span_mono fun _ ⟨ys, zs, hzs, hv⟩ => ⟨ys, zs, hzs.trans_le h, hv⟩

theorem word_mem_wordSpan (ys zs : List (ι → LaurentSeries ℂ)) {l : ℕ} (h : zs.length < l) :
    (ys.map functionMode).prod ((zs.map formMode).prod (vacuum ι)) ∈ wordSpan ι l :=
  Submodule.subset_span ⟨ys, zs, h, rfl⟩

/-- Functions keep the number of one-forms. -/
theorem functionMode_mem_wordSpan {l : ℕ} {v : Fock ι} (hv : v ∈ wordSpan ι l)
    (f : ι → LaurentSeries ℂ) : functionMode f v ∈ wordSpan ι l := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ys, zs, h, rfl⟩ := hv
    exact word_mem_wordSpan (f :: ys) zs h
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a v _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

/-- One-forms raise the number of one-forms by one at most. -/
theorem formMode_mem_wordSpan {l : ℕ} {v : Fock ι} (hv : v ∈ wordSpan ι l)
    (w : ι → LaurentSeries ℂ) : formMode w v ∈ wordSpan ι (l + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ys, zs, h, rfl⟩ := hv
    induction ys with
    | nil => exact word_mem_wordSpan [] (w :: zs) (Nat.succ_lt_succ h)
    | cons y ys ih =>
      have h1 := functionMode_formMode y w ((ys.map functionMode).prod
        ((zs.map formMode).prod (vacuum ι)))
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← sub_eq_iff_eq_add'.2
        (eq_sub_iff_add_eq.1 h1).symm]
      exact sub_mem (Submodule.smul_mem _ _ (word_mem_wordSpan ys zs (Nat.lt_succ_of_lt h)))
        (functionMode_mem_wordSpan ih y)
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a v _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

/-- Power series lower the number of one-forms. -/
theorem functionMode_word_mem {r : ι → LaurentSeries ℂ} (hr : r ∈ powerTuples ι)
    (ys zs : List (ι → LaurentSeries ℂ)) :
    functionMode r ((ys.map functionMode).prod ((zs.map formMode).prod (vacuum ι))) ∈
      wordSpan ι zs.length := by
  induction ys with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply]
    induction zs with
    | nil =>
      rw [List.map_nil, List.prod_nil, Module.End.one_apply, functionMode_vacuum hr]
      exact zero_mem _
    | cons z zs ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, functionMode_formMode]
      exact sub_mem (Submodule.smul_mem _ _ (word_mem_wordSpan [] zs (Nat.lt_succ_self _)))
        (formMode_mem_wordSpan ih z)
  | cons y ys ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, functionMode_functionMode]
    exact neg_mem (functionMode_mem_wordSpan ih y)

/-- **The products of functions and one-forms at the vacuum span the Fock space.** -/
theorem iSup_wordSpan : ⨆ l, wordSpan ι l = ⊤ := by
  classical
  have hdir : Directed (· ≤ ·) (wordSpan ι) := (monotone_nat_of_le_succ fun l =>
    wordSpan_mono (Nat.le_succ l)).directed_le
  refine eq_top_of_modes (Submodule.mem_iSup_of_mem 1 (word_mem_wordSpan [] [] one_pos))
    (fun i n v hv => ?_) fun i n v hv => ?_
  · obtain ⟨l, hl⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hv
    rw [← functionMode_monomialAt]
    exact Submodule.mem_iSup_of_mem l (functionMode_mem_wordSpan hl _)
  · obtain ⟨l, hl⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hv
    rw [← sub_add_cancel n 1, ← formMode_monomialAt]
    exact Submodule.mem_iSup_of_mem (l + 1) (formMode_mem_wordSpan hl _)

variable {L : Submodule ℂ (Fock ι)} {g h : ℕ} {p : Fin g → ι → LaurentSeries ℂ}
  {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι}

/-- A vector which a locally constant function kills is in the image of the function. -/
theorem mem_of_functionMode_eq_zero [DecidableEq ι]
    (hχq : ∀ k j, (χ k (q j)).coeff 0 = if k = j then 1 else 0)
    (hL : ∀ k v, functionMode (χ k) v ∈ L) {k : Fin h} {v : Fock ι}
    (hv : functionMode (χ k) v = 0) : v ∈ L := by
  have h1 := functionMode_formMode (χ k) (monomialAt (q k) (-1)) v
  rw [hv, map_zero, sub_zero, residueSum_comm,
    FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self, hχq, if_pos rfl,
    one_smul] at h1
  rw [← h1]
  exact hL k _

/-- The vector of the zero modes as a product of functions and one-forms. -/
theorem zeroModes_eq [DecidableEq ι] (p : Fin g → ι → LaurentSeries ℂ) (q : Fin h → ι) :
    zeroModes p q = ((List.ofFn p).map functionMode).prod
      (((List.ofFn fun k => monomialAt (q k) (-1)).map formMode).prod (vacuum ι)) := by
  rw [zeroModes, List.map_ofFn, List.map_ofFn]
  congr 4
  funext k
  rw [Function.comp_apply, formMode_monomialAt, neg_add_cancel]

/-- The products of dual polar parts and of one-forms which are zero modes or have no residues. -/
theorem prod_mem_of_special [DecidableEq ι] (hχ : ∀ k, χ k ∈ powerTuples ι)
    (hχq : ∀ k j, (χ k (q j)).coeff 0 = if k = j then 1 else 0)
    (hL : ∀ k v, functionMode (χ k) v ∈ L)
    (hcharge : ∀ v, chargePart ((h : ℤ) - g) v = 0 → v ∈ L) (hzero : zeroModes p q ∈ L)
    (as : List (Fin g)) {cs : List (ι → LaurentSeries ℂ)}
    (hcs : ∀ c ∈ cs, (∃ k, c = monomialAt (q k) (-1)) ∨ ∀ k, residueSum (χ k) c = 0) :
    ((as.map p).map functionMode).prod ((cs.map formMode).prod (vacuum ι)) ∈ L := by
  have hres : ∀ k j, residueSum (χ k) (monomialAt (q j) (-1)) = if k = j then 1 else 0 :=
    fun k j => by
      rw [residueSum_comm, FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self,
        hχq]
  by_cases has : as.Nodup
  swap
  · rw [List.map_map, map_prod_eq_zero (A := functionMode ∘ p)
      (fun a b v => functionMode_functionMode _ _ v) has]
    exact zero_mem _
  have hlen : as.length ≤ g := has.length_le_card.trans_eq (Fintype.card_fin g)
  by_cases hq : (h : ℤ) - g + as.length - cs.length = 0
  swap
  · refine hcharge _ ?_
    rw [chargePart_functionMode_prod, chargePart_formMode_prod, chargePart_vacuum, List.length_map,
      if_neg hq, map_zero, map_zero]
  by_cases hk : ∃ k, ∀ c ∈ cs, residueSum (χ k) c = 0
  · obtain ⟨k, hk⟩ := hk
    refine mem_of_functionMode_eq_zero hχq hL (k := k) ?_
    rw [apply_map_prod fun y _ v => functionMode_functionMode _ _ v, apply_map_prod fun c hc v => by
      rw [functionMode_formMode, hk c hc, zero_smul, zero_sub], functionMode_vacuum (hχ k),
      map_zero, smul_zero, map_zero, smul_zero]
  have hmem : ∀ k, monomialAt (q k) (-1) ∈ cs := fun k => by
    by_contra hne
    refine hk ⟨k, fun c hc => ?_⟩
    rcases hcs c hc with ⟨j, rfl⟩ | h0
    · rw [hres, if_neg]
      rintro rfl
      exact hne hc
    · exact h0 k
  have hinj : Function.Injective fun k => (monomialAt (q k) (-1) : ι → LaurentSeries ℂ) :=
    fun k j hkj => by
      by_contra hne
      have h1 := hres k k
      rw [if_pos rfl, show monomialAt (q k) (-1) = monomialAt (q j) (-1) from hkj, hres,
        if_neg hne] at h1
      exact zero_ne_one h1
  have hsub : (List.ofFn fun k => (monomialAt (q k) (-1) : ι → LaurentSeries ℂ)).Subperm cs :=
    List.subperm_of_subset (List.nodup_ofFn.2 hinj) fun c hc => by
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hc
      exact hmem k
  have hle := hsub.length_le
  rw [List.length_ofFn] at hle
  obtain ⟨ε, hε⟩ := map_prod_perm (A := functionMode ∘ p)
    (fun a b v => functionMode_functionMode _ _ v)
    ((List.subperm_of_subset has fun a _ => List.mem_finRange a).perm_of_length_le (by
      rw [List.length_finRange]
      omega))
  obtain ⟨ε', hε'⟩ := map_prod_perm (A := formMode) formMode_formMode
    (hsub.perm_of_length_le (by
      rw [List.length_ofFn]
      omega)).symm
  rw [List.map_map, hε, hε', map_smul, ← List.map_map, ← List.ofFn_eq_map, ← zeroModes_eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hzero)

/-- The products of dual polar parts and of any one-forms. -/
theorem prod_mem_of_forms [DecidableEq ι] (hχ : ∀ k, χ k ∈ powerTuples ι)
    (hχq : ∀ k j, (χ k (q j)).coeff 0 = if k = j then 1 else 0)
    (hL : ∀ k v, functionMode (χ k) v ∈ L)
    (hcharge : ∀ v, chargePart ((h : ℤ) - g) v = 0 → v ∈ L) (hzero : zeroModes p q ∈ L)
    (as : List (Fin g)) (zs : List (ι → LaurentSeries ℂ)) {cs : List (ι → LaurentSeries ℂ)}
    (hcs : ∀ c ∈ cs, (∃ k, c = monomialAt (q k) (-1)) ∨ ∀ k, residueSum (χ k) c = 0) :
    ((as.map p).map functionMode).prod (((zs ++ cs).map formMode).prod (vacuum ι)) ∈ L := by
  induction zs generalizing cs with
  | nil => exact prod_mem_of_special hχ hχq hL hcharge hzero as hcs
  | cons z zs ih =>
    set X := ((as.map p).map functionMode).prod
    set u := ((zs ++ cs).map formMode).prod (vacuum ι) with hu
    have hspecial : ∀ c, ((∃ k, c = monomialAt (q k) (-1)) ∨ ∀ k, residueSum (χ k) c = 0) →
        X (formModes c u) ∈ L := fun c hc => by
      have h1 := ih (cs := c :: cs) fun c' hc' => by
        rcases List.mem_cons.1 hc' with rfl | hc'
        exacts [hc, hcs c' hc']
      rw [formModes_apply, hu, List.map_append, List.prod_append, Module.End.mul_apply,
        apply_map_prod fun w _ v => formMode_formMode _ _ v, map_smul]
      rw [List.map_append, List.prod_append, Module.End.mul_apply] at h1
      exact Submodule.smul_mem _ _ h1
    have hz : z = ∑ k, residueSum (χ k) z • monomialAt (q k) (-1) +
        (z - ∑ k, residueSum (χ k) z • monomialAt (q k) (-1)) := (add_sub_cancel _ _).symm
    rw [List.cons_append, List.map_cons, List.prod_cons, Module.End.mul_apply, ← formModes_apply,
      hz, map_add, LinearMap.add_apply, map_add, map_sum, LinearMap.sum_apply, map_sum]
    refine add_mem (sum_mem fun k _ => ?_) (hspecial _ (Or.inr fun k => ?_))
    · rw [map_smul, LinearMap.smul_apply, map_smul]
      exact Submodule.smul_mem _ _ (hspecial _ (Or.inl ⟨k, rfl⟩))
    · rw [map_sub, map_sum, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), map_smul,
        residueSum_comm (χ k) (monomialAt _ _),
        FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self, hχq, if_pos rfl,
        smul_eq_mul, mul_one, sub_self]
      rw [map_smul, residueSum_comm (χ k) (monomialAt _ _),
        FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self, hχq, if_neg hj.symm,
        smul_zero]

/-- **The criterion**: a subspace of the Fock space is everything when it contains the image of the
locally constant functions `χ`, the vectors without a part of charge `h - g` and the vector of the
zero modes, and with the images of a vector under the polar parts `p` and the power series those
under all functions. -/
theorem eq_top_of_reduction [DecidableEq ι] (hχ : ∀ k, χ k ∈ powerTuples ι)
    (hχq : ∀ k j, (χ k (q j)).coeff 0 = if k = j then 1 else 0)
    (hL : ∀ k v, functionMode (χ k) v ∈ L)
    (hcharge : ∀ v, chargePart ((h : ℤ) - g) v = 0 → v ∈ L) (hzero : zeroModes p q ∈ L)
    (hred : ∀ v, (∀ a, functionMode (p a) v ∈ L) → (∀ r ∈ powerTuples ι, functionMode r v ∈ L) →
      ∀ y, functionMode y v ∈ L) : L = ⊤ := by
  refine top_unique ((iSup_wordSpan (ι := ι)).ge.trans (iSup_le fun l => ?_))
  induction l with
  | zero => exact Submodule.span_le.2 fun v ⟨_, _, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | succ l ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ys, zs, hzs, rfl⟩
    have key : ∀ as : List (Fin g), (ys.map functionMode).prod (((as.map p).map functionMode).prod
        ((zs.map formMode).prod (vacuum ι))) ∈ L := fun as => by
      induction ys generalizing as with
      | nil =>
        have h := prod_mem_of_forms hχ hχq hL hcharge hzero as zs (cs := []) (by simp)
        rwa [List.append_nil] at h
      | cons y ys ihy =>
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
        refine hred _ (fun a => ?_) (fun r hr => ih ?_) y
        · rw [apply_map_prod fun w _ v => functionMode_functionMode _ _ v]
          exact Submodule.smul_mem _ _ (ihy (a :: as))
        · have h := functionMode_word_mem hr (ys ++ as.map p) zs
          rw [List.map_append, List.prod_append, Module.End.mul_apply] at h
          exact wordSpan_mono (Nat.le_of_lt_succ hzs) h
    exact key []

end FurtherNotions.Ghost
