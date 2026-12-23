/-
Ghost vacua are determined by one value.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Anticommutators
import Canon.Lemmas.FurtherNotions.Ghost.Existence

/-!
# Reduction of words in the ghost modes

Let `E` be the expansions of the functions of a pointed curve, with one-forms `ω` and polar parts
`p` dual to them, and let `F` be a space of expansions of one-forms which holds the `ω` and, up to
power series and simple poles at points `q`, every tuple.  Then a linear form on the Fock space of
the ghosts which `E` and `F` kill is determined by its value at the vector of the zero modes.  At
another product of one-forms the value changes only with their classes up to `F` and power series.

## Main definitions

* `FurtherNotions.Ghost.pairModes`: the action of a pair of a function and a one-form.
* `FurtherNotions.Ghost.wordVector`: the vector of a word in the modes.

## Main results

* `FurtherNotions.Ghost.IsCurveData.eq_zero`: the linear form is determined by one value.
* `FurtherNotions.Ghost.IsCurveData.apply_wordVector_eq`: the change of the one-forms of a word.
-/

noncomputable section

open HahnSeries
open CFT.InsertionData (powerTuples)
open FarTopology.ConformalBlocks.Connection (residueSum monomialAt residueSum_monomialAt)

namespace FurtherNotions.Ghost

variable {ι : Type*} [Fintype ι]

/-- Pairs of tuples act on the Fock space, the first as a function, the second as a one-form. -/
def pairModes : (ι → LaurentSeries ℂ) × (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ (Fock ι) :=
  functionModes.coprod formModes

/-- The action of a pair. -/
theorem pairModes_apply (x : (ι → LaurentSeries ℂ) × (ι → LaurentSeries ℂ)) :
    pairModes x = functionMode x.1 + formMode x.2 := rfl

/-- The anticommutators of pairs are sums of residues. -/
theorem hasAnticommutators_pairModes : HasAnticommutators (pairModes (ι := ι))
    fun x y => residueSum x.1 y.2 + residueSum y.1 x.2 := fun x y v => by
  have h1 := LinearMap.congr_fun (functionMode_mul_functionMode_add x.1 y.1) v
  have h2 := LinearMap.congr_fun (formMode_mul_formMode_add x.2 y.2) v
  have h3 := LinearMap.congr_fun (functionMode_mul_formMode_add x.1 y.2) v
  have h4 := LinearMap.congr_fun (functionMode_mul_formMode_add y.1 x.2) v
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply,
    LinearMap.smul_apply, Module.End.one_apply] at h1 h2 h3 h4
  simp only [pairModes_apply, LinearMap.add_apply, map_add, add_smul]
  linear_combination (norm := module) h1 + h2 + h3 + h4

/-- The residues against a simple pole are a constant term. -/
theorem residueSum_simplePole [DecidableEq ι] (f : ι → LaurentSeries ℂ) (i : ι) :
    residueSum f (monomialAt i (-1)) = (f i).coeff 0 := by
  rw [residueSum_comm, residueSum_monomialAt, sub_self]

variable {g h : ℕ}

/-- The vector `b[p₁] ⋯ b[p_g] c[y₁] ⋯ c[y_h] |0⟩`. -/
def wordVector (p : Fin g → ι → LaurentSeries ℂ) (y : Fin h → ι → LaurentSeries ℂ) : Fock ι :=
  (List.ofFn fun i => functionMode (p i)).prod
    ((List.ofFn fun k => formMode (y k)).prod (vacuum ι))

/-- The letters of a word in the modes. -/
def letters (p : Fin g → ι → LaurentSeries ℂ) (y : Fin h → ι → LaurentSeries ℂ) :
    List ((ι → LaurentSeries ℂ) × (ι → LaurentSeries ℂ)) :=
  (List.ofFn fun i => (p i, 0)) ++ List.ofFn fun k => (0, y k)

/-- The vector of a word from its letters. -/
theorem prod_letters (p : Fin g → ι → LaurentSeries ℂ) (y : Fin h → ι → LaurentSeries ℂ) :
    ((letters p y).map pairModes).prod (vacuum ι) = wordVector p y := by
  have h1 : functionMode (0 : ι → LaurentSeries ℂ) = 0 := map_zero functionModes
  have h2 : formMode (0 : ι → LaurentSeries ℂ) = 0 := map_zero formModes
  simp [letters, wordVector, List.map_ofFn, Function.comp_def, pairModes, h1, h2]

omit [Fintype ι] in
/-- A property of all letters. -/
theorem forall_mem_letters {p : Fin g → ι → LaurentSeries ℂ} {y : Fin h → ι → LaurentSeries ℂ}
    {Q : (ι → LaurentSeries ℂ) × (ι → LaurentSeries ℂ) → Prop} :
    (∀ z ∈ letters p y, Q z) ↔ (∀ i, Q (p i, 0)) ∧ ∀ k, Q (0, y k) := by
  simp [letters, or_imp, forall_and, List.mem_ofFn]

/-- The square of the action of a one-form is zero. -/
theorem formMode_mul_self (u : ι → LaurentSeries ℂ) : formMode u * formMode u = 0 := by
  have h := formMode_mul_formMode_add u u
  rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h

/-- The vector of a word, as an alternating map of the one-forms. -/
def wordMap (p : Fin g → ι → LaurentSeries ℂ) (h : ℕ) :
    (ι → LaurentSeries ℂ) [⋀^Fin h]→ₗ[ℂ] Fock ι :=
  ((List.ofFn fun i => functionMode (p i)).prod ∘ₗ LinearMap.applyₗ (vacuum ι) ∘ₗ
    (ExteriorAlgebra.lift ℂ ⟨formModes, formMode_mul_self⟩).toLinearMap).compAlternatingMap
      (ExteriorAlgebra.ιMulti ℂ h)

/-- The values of the alternating map. -/
theorem wordMap_apply (p : Fin g → ι → LaurentSeries ℂ) (y : Fin h → ι → LaurentSeries ℂ) :
    wordMap p h y = wordVector p y := by
  have h1 : ∀ u : ι → LaurentSeries ℂ, ExteriorAlgebra.lift ℂ ⟨formModes, formMode_mul_self⟩
      (ExteriorAlgebra.ι ℂ u) = formMode u :=
    fun u => ExteriorAlgebra.lift_ι_apply _ _ _ u
  simp [wordMap, wordVector, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn,
    Function.comp_def, h1]

/-- A word with the one-forms in another order. -/
theorem wordVector_comp (p : Fin g → ι → LaurentSeries ℂ) (y : Fin h → ι → LaurentSeries ℂ)
    (σ : Equiv.Perm (Fin h)) : wordVector p (y ∘ σ) = Equiv.Perm.sign σ • wordVector p y := by
  rw [← wordMap_apply, AlternatingMap.map_perm, wordMap_apply]

variable [DecidableEq ι]

/-- The vector of the zero modes as that of a word. -/
theorem wordVector_simplePole (p : Fin g → ι → LaurentSeries ℂ) (q : Fin h → ι) :
    wordVector p (fun k => monomialAt (q k) (-1)) = zeroModes p q := by
  simp only [wordVector, zeroModes, formMode_monomialAt, neg_add_cancel]

namespace IsCurveData

variable {E F : Submodule ℂ (ι → LaurentSeries ℂ)} {p ω : Fin g → ι → LaurentSeries ℂ}
  {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι} (H : IsCurveData E p ω χ q)
  (hω : ∀ j, ω j ∈ F) {e : Module.Dual ℂ (Fock ι)}

include H hω

/-- Pairs are sums of one whose image the form kills and one which kills the vector. -/
theorem ker_sup_ker_eq_top (hsup : F ⊔ powerTuples ι ⊔
      Submodule.span ℂ (Set.range fun k => monomialAt (q k) (-1)) = ⊤)
    (hE : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0)
    (hF : ∀ u ∈ F, ∀ v, e (formMode u v) = 0) :
    LinearMap.ker (e.compRight ℂ ∘ₗ pairModes) ⊔ LinearMap.ker
      (LinearMap.applyₗ (zeroModes p q) ∘ₗ pairModes) = ⊤ := by
  have ha := hasAnticommutators_pairModes (ι := ι)
  have hD := (prod_letters p fun k => monomialAt (q k) (-1)).trans (wordVector_simplePole p q)
  set D := zeroModes p q
  set K := LinearMap.ker (e.compRight ℂ ∘ₗ pairModes)
  set N := LinearMap.ker (LinearMap.applyₗ D ∘ₗ pairModes)
  have hKE : ∀ f ∈ E, (f, 0) ∈ K := fun f hf => LinearMap.ext fun v => by
    change e (pairModes (f, 0) v) = 0
    rw [pairModes, LinearMap.coprod_apply, map_zero, add_zero]
    exact hE f hf v
  have hKF : ∀ u ∈ F, (0, u) ∈ K := fun u hu => LinearMap.ext fun v => by
    change e (pairModes (0, u) v) = 0
    rw [pairModes, LinearMap.coprod_apply, map_zero, zero_add]
    exact hF u hu v
  have hpm : ∀ i k, residueSum (p i) (monomialAt (q k) (-1)) = 0 := fun i k => by
    rw [residueSum_simplePole, ← H.polarPart_eq, coeff_polarPart, if_neg (lt_irrefl 0)]
  have hN : ∀ x ∈ letters p fun k => monomialAt (q k) (-1), x ∈ N := fun x hx => by
    change pairModes x D = 0
    rw [← hD]
    refine ha.apply_prod_of_mem hx ?_ _
    revert x
    simp only [forall_mem_letters, map_zero, LinearMap.zero_apply, add_zero, zero_add, hpm,
      implies_true, and_self]
  have hN' : ∀ x, pairModes x (vacuum ι) = 0 → (∀ i, residueSum (p i) x.2 = 0) →
      (∀ k, (x.1 (q k)).coeff 0 = 0) → x ∈ N := fun x h0 h1 h2 => by
    change pairModes x D = 0
    rw [← hD]
    refine ha.apply_prod_of_forall h0 ?_
    simp only [forall_mem_letters, map_zero, LinearMap.zero_apply, add_zero, h1, implies_true,
      true_and, residueSum_simplePole, h2]
  have h1 : E ⊔ powerTuples ι ≤ (K ⊔ N).comap (LinearMap.inl ℂ _ _) := by
    refine sup_le (fun f hf => Submodule.mem_sup_left (hKE f hf)) fun f hf => ?_
    set f' := f - ∑ k, (f (q k)).coeff 0 • χ k
    have hf' : f' ∈ powerTuples ι :=
      sub_mem hf (sum_mem fun k _ => Submodule.smul_mem _ _ (H.constant_mem k).2)
    have h1 : (f', 0) ∈ N := hN' _ (by
        rw [pairModes, LinearMap.coprod_apply, map_zero, add_zero]
        exact functionMode_vacuum hf') (fun i => map_zero _) fun l => by
      simp [f', H.coeff_constant]
    have h2 := hKE _ (sum_mem (t := Finset.univ) fun k _ =>
      E.smul_mem ((f (q k)).coeff 0) (H.constant_mem k).1)
    have h3 := add_mem (Submodule.mem_sup_right (S := K) h1) (Submodule.mem_sup_left h2)
    rwa [Prod.mk_add_mk, sub_add_cancel, add_zero] at h3
  have h2 : F ⊔ powerTuples ι ⊔ Submodule.span ℂ (Set.range fun k => monomialAt (q k) (-1)) ≤
      (K ⊔ N).comap (LinearMap.inr ℂ _ _) := by
    refine sup_le (sup_le (fun u hu => Submodule.mem_sup_left (hKF u hu)) fun u hu => ?_)
      (Submodule.span_le.2 ?_)
    · set u' := u - ∑ i, residueSum (p i) u • ω i
      have hu' : u' ∈ powerTuples ι :=
        sub_mem hu (sum_mem fun i _ => Submodule.smul_mem _ _ (H.form_mem i))
      have h1 : (0, u') ∈ N := hN' _ (by
          rw [pairModes, LinearMap.coprod_apply, map_zero, zero_add]
          exact formMode_vacuum hu') (fun i => by
        simp [u', H.dual]) fun l => coeff_zero
      have h2 := hKF _ (sum_mem (t := Finset.univ) fun i _ =>
        F.smul_mem (residueSum (p i) u) (hω i))
      have h3 := add_mem (Submodule.mem_sup_right (S := K) h1) (Submodule.mem_sup_left h2)
      rwa [Prod.mk_add_mk, sub_add_cancel, add_zero] at h3
    · rintro _ ⟨k, rfl⟩
      exact Submodule.mem_sup_right (hN _ (by simp [letters]))
  refine top_unique fun x _ => ?_
  have h3 : x.1 ∈ (K ⊔ N).comap (LinearMap.inl ℂ _ _) := by
    rw [← sub_add_cancel x.1 (∑ i, residueSum x.1 (ω i) • p i)]
    exact add_mem (h1 (H.reduction x.1)) (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.mem_sup_right (hN (p i, 0) (by simp [letters]))))
  have h4 : (x.1, 0) + (0, x.2) ∈ K ⊔ N := add_mem h3 (h2 (hsup ▸ Submodule.mem_top))
  rwa [Prod.fst_add_snd] at h4

/-- **A linear form which functions and one-forms kill is determined by one value.** -/
theorem eq_zero (hsup : F ⊔ powerTuples ι ⊔
      Submodule.span ℂ (Set.range fun k => monomialAt (q k) (-1)) = ⊤)
    (hE : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0)
    (hF : ∀ u ∈ F, ∀ v, e (formMode u v) = 0)
    (h0 : e (zeroModes p q) = 0) : e = 0 := by
  have ha := hasAnticommutators_pairModes (ι := ι)
  have hker := H.ker_sup_ker_eq_top hω hsup hE hF
  have hD := (prod_letters p fun k => monomialAt (q k) (-1)).trans (wordVector_simplePole p q)
  set D := zeroModes p q
  set M := Submodule.span ℂ (Set.range fun l : List _ => (l.map pairModes).prod D)
  have hM : ∀ x, ∀ u ∈ M, pairModes x u ∈ M := fun x u hu => by
    refine (Submodule.span_le (p := M.comap (pairModes x))).2 ?_ hu
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨x :: l, by simp⟩
  have hvac : vacuum ι ∈ M := by
    refine ha.mem_of_prod_mem hM (l := (List.ofFn fun i => ((0, ω i), (p i, 0))) ++
      List.ofFn fun k => ((χ k, 0), (0, monomialAt (q k) (-1)))) ?_ ?_ ?_ ?_
    · simp only [List.mem_append, List.mem_ofFn, or_imp, forall_and, forall_exists_index,
        forall_apply_eq_imp_iff, pairModes, LinearMap.coprod_apply, map_zero, zero_add, add_zero]
      exact ⟨fun i => formMode_vacuum (H.form_mem i),
        fun k => functionMode_vacuum (H.constant_mem k).2⟩
    · simp only [List.mem_append, List.mem_ofFn, or_imp, forall_and, forall_exists_index,
        forall_apply_eq_imp_iff, map_zero, zero_add, add_zero, H.dual,
        residueSum_simplePole, H.coeff_constant]
      simp
    · rw [List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, H.dual, residueSum_simplePole, H.coeff_constant]
      exact ⟨fun i j hij => if_neg hij.ne', fun i j hij => if_neg hij.ne, fun _ _ => coeff_zero⟩
    · have h : ((List.ofFn fun i => (((0 : ι → LaurentSeries ℂ), ω i), (p i, 0))) ++
          List.ofFn fun k => ((χ k, 0), (0, monomialAt (q k) (-1)))).map Prod.snd =
            letters p fun k => monomialAt (q k) (-1) := by
        simp [letters, List.map_ofFn, Function.comp_def]
      rw [h, hD]
      exact Submodule.subset_span ⟨[], by simp⟩
  have htop : M = ⊤ := eq_top_of_modes hvac (fun i n u hu => by
      have h := hM (monomialAt i n, 0) u hu
      rwa [pairModes, LinearMap.coprod_apply, map_zero, add_zero, functionModes_apply,
        functionMode_monomialAt] at h) (fun i n u hu => by
      have h := hM (0, monomialAt i (n - 1)) u hu
      rwa [pairModes, LinearMap.coprod_apply, map_zero, zero_add, formModes_apply,
        formMode_monomialAt, sub_add_cancel] at h)
  have hle : M ≤ LinearMap.ker e := Submodule.span_le.2 <| by
    rintro _ ⟨l, rfl⟩
    refine ha.apply_prod_eq_zero h0 (fun x => ?_) l
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hker ▸ Submodule.mem_top (x := x))
    exact ⟨y, fun u => LinearMap.congr_fun hy u, by rw [add_sub_cancel_left]; exact hz⟩
  exact LinearMap.ext fun v => hle (htop ▸ Submodule.mem_top)

omit [DecidableEq ι] in
/-- A word with a one-form in `F`, up to power series, among its letters has the value zero. -/
theorem apply_wordVector_eq_zero (hF : ∀ u ∈ F, ∀ v, e (formMode u v) = 0) {n : ℕ}
    {y : Fin n → ι → LaurentSeries ℂ} {k : Fin n} (hk : y k ∈ F ⊔ powerTuples ι) :
    e (wordVector p y) = 0 := by
  obtain ⟨u, hu, r, hr', hy⟩ := Submodule.mem_sup.1 hk
  set s := ∑ i, residueSum (p i) u • ω i
  have hy' : Function.update y k ((u - s) + (r + s)) = y := by
    rw [sub_add_add_cancel, hy, Function.update_eq_self]
  have h1 : e (wordVector p (Function.update y k (u - s))) = 0 := by
    rw [← prod_letters]
    refine hasAnticommutators_pairModes.apply_prod_eq_zero_of_mem (y := (0, u - s)) ?_ ?_ ?_ _
    · simp only [letters, List.mem_append, List.mem_ofFn]
      exact Or.inr ⟨k, by rw [Function.update_self]⟩
    · exact forall_mem_letters.2 ⟨fun i => by simp [s, H.dual], fun l => by simp⟩
    · intro v
      rw [pairModes, LinearMap.coprod_apply, map_zero, zero_add]
      exact hF _ (sub_mem hu (sum_mem fun i _ => F.smul_mem _ (hω i))) v
  have h2 : wordVector p (Function.update y k (r + s)) = 0 := by
    have hc : HasAnticommutators (formModes (ι := ι)) fun _ _ => 0 := fun u u' v => by
      rw [zero_smul]
      exact LinearMap.congr_fun (formMode_mul_formMode_add u u') v
    have h := hc.prod_eq_zero_of_mem (y := r + s) (l := List.ofFn (Function.update y k (r + s)))
      (formMode_vacuum (add_mem hr' (sum_mem fun i _ => Submodule.smul_mem _ _ (H.form_mem i))))
      (List.mem_ofFn.2 ⟨k, by rw [Function.update_self]⟩) fun _ _ => rfl
    rw [List.map_ofFn] at h
    exact (congrArg _ h).trans (map_zero _)
  rw [← hy', ← wordMap_apply, AlternatingMap.map_update_add, wordMap_apply, wordMap_apply, map_add,
    h1, h2, map_zero, add_zero]

omit [DecidableEq ι] in
/-- **The change of the one-forms** in a word by elements of `F` and power series. -/
theorem apply_wordVector_eq (hF : ∀ u ∈ F, ∀ v, e (formMode u v) = 0) {n : ℕ}
    {y y' : Fin n → ι → LaurentSeries ℂ} (hy : ∀ k, y k - y' k ∈ F ⊔ powerTuples ι) :
    e (wordVector p y) = e (wordVector p y') := by
  have h := (wordMap p n).toMultilinearMap.map_add_univ y' (y - y')
  rw [add_sub_cancel, AlternatingMap.coe_multilinearMap] at h
  rw [← wordMap_apply, h, map_sum, Finset.sum_eq_single Finset.univ (fun s _ hs => ?_) (by simp),
    Finset.piecewise_univ, wordMap_apply]
  obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by simpa [Finset.eq_univ_iff_forall] using hs
  rw [wordMap_apply]
  refine H.apply_wordVector_eq_zero hω hF (k := k) ?_
  rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
  exact hy k

end IsCurveData

end FurtherNotions.Ghost

end
