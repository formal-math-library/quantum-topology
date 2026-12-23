import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereCycles
import Canon.Lemmas.DerivedGeometry.LinearColimit.PairForms
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsClass
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ShiftedCoefficients
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Classes in the coefficients of a shift by two

For `C ⊕ N[2] → C` an element `ν` of `N` times the two-forms of the pairs of vertices gives tuples
of cycles of degree zero in the kernel with forms, with one coordinate not zero, as the sections of
cocycles require.  A functional on `N` with the integral over the triangle reads them off and
kills the alternating sums of the faces, so over a field of characteristic zero a cocycle that is
no coboundary gives, with a non-zero `ν`, a section outside the component of zero.

## Main definitions

* `LanglandsStatement.FormalLine.shiftPair`
* `LanglandsStatement.FormalLine.cocycleFamily`

## Main results

* `LanglandsStatement.FormalLine.π₀_cocycleFamily_ne`
-/

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.RelativeNerve
open InfinityCat.Monadicity (Family)
open scoped TensorProduct

namespace LanglandsStatement.FormalLine

open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.PolynomialForm CommDGAlgCat

universe u

variable {k : Type u} [Field k] (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N]
  [Module k N] [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N]

/-- An element of the module times forms. -/
def shiftForm (n : ℕ) (ν : N) : PolynomialForm k n →ₗ[k]
    ((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.carrier :=
  (formsCoefficients (squareZeroShift k C N 2) n).symm.toLinearMap ∘ₗ
    TensorProduct.mk k (squareZeroShift k C N 2).obj.carrier (PolynomialForm k n)
      (TrivSqZeroExt.inr ν)

/-- The element in degree two. -/
theorem inr_mem_deg (ν : N) :
    (TrivSqZeroExt.inr ν : TrivSqZeroExt C N) ∈ (squareZeroShift k C N 2).obj.deg 2 :=
  ⟨fun _ => TrivSqZeroExt.fst_inr C ν, fun h => absurd rfl h⟩

/-- An element times a closed two-form is a cycle of degree zero in the kernel. -/
theorem shiftForm_mem {n : ℕ} (ν : N) {w : PolynomialForm k n} (hw : w ∈ deg k n (-2))
    (hdw : PolynomialForm.d w = 0) :
    shiftForm C N n ν w ∈ kernelForms (squareZeroShiftFst k C N 2) (op ⦋n⦌) := by
  let X : CommDGAlgCat.{u} k := squareZeroShift k C N 2
  let s : X.obj.carrier := TrivSqZeroExt.inr ν
  change formTerm X n s w ∈ _
  have h₁ : formTerm X n s w ∈ (formsAlg X (op ⦋n⦌)).deg 0 := by
    have h := formTerm_mem (S := X) (a := s) (inr_mem_deg C N ν) hw
    rwa [show (2 : ℤ) + -2 = 0 by norm_num] at h
  have h₂ : (formsAlg X (op ⦋n⦌)).d (formTerm X n s w) = 0 := by
    rw [d_formTerm, hdw, formTerm_zero, add_zero]
    refine (formsCoefficients X n).injective ?_
    rw [formsCoefficients_formTerm, map_zero]
    exact TensorProduct.zero_tmul _ w
  have h₃ : ((tensorFormsHom (squareZeroShiftFst k C N 2)).app (op ⦋n⦌)).hom.toAlgHom
      (formTerm X n s w) = 0 := by
    refine (formsCoefficients (CommDGAlgCat.ofAlgebra k C) n).injective ?_
    rw [formsCoefficients_tensorFormsHom, formsCoefficients_formTerm, map_zero]
    exact (congrArg (· ⊗ₜ[k] w) (TrivSqZeroExt.fst_inr C ν)).trans (TensorProduct.zero_tmul _ _)
  exact mem_kernelCycles.2 ⟨h₁, h₂, h₃⟩

/-- The tuple at a pair of vertices, zero outside one coordinate. -/
def shiftPair {r : ℕ} (i₀ : Fin r) (ν : N) (n : ℕ) (a b : Fin (n + 1)) :
    ((kernelTuples (squareZeroShiftFst k C N 2) r).obj (op ⦋n⦌) : Type (u + 1)) :=
  ULift.up (Pi.single i₀
    ⟨shiftForm C N n ν (pairForm k a b), shiftForm_mem C N ν (pairForm_mem k a b)
      (d_pairForm k a b)⟩)

variable {r : ℕ} (i₀ : Fin r) (ν : N)

/-- A linear relation of the forms of pairs is one of the tuples. -/
theorem shiftPair_apply (n : ℕ) (a b : Fin (n + 1)) :
    ((shiftPair C N i₀ ν n a b).down i₀).1 = shiftForm C N n ν (pairForm k a b) :=
  congrArg Subtype.val (Pi.single_eq_same
    (M := fun _ : Fin r => kernelForms (squareZeroShiftFst k C N 2) (op ⦋n⦌)) i₀ _)

/-- The tuples vanish outside the coordinate. -/
theorem shiftPair_apply_of_ne (n : ℕ) (a b : Fin (n + 1)) {i : Fin r} (h : i ≠ i₀) :
    (shiftPair (k := k) C N i₀ ν n a b).down i = 0 :=
  Pi.single_eq_of_ne h _

/-- Tuples with the same entries are equal. -/
theorem kernelTuples_ext {n : ℕ}
    {x y : ((kernelTuples (squareZeroShiftFst k C N 2) r).obj (op ⦋n⦌) : Type (u + 1))}
    (h₀ : (x.down i₀).1 = (y.down i₀).1) (h : ∀ i, i ≠ i₀ → x.down i = y.down i) : x = y :=
  ULift.down_injective (funext fun i => by
    by_cases hi : i = i₀
    · subst hi
      exact Subtype.ext h₀
    · exact h i hi)

/-- The tuples alternate. -/
theorem shiftPair_swap (n : ℕ) (a b : Fin (n + 1)) :
    shiftPair (k := k) C N i₀ ν n a b = -shiftPair C N i₀ ν n b a := by
  refine kernelTuples_ext C N i₀ ?_ fun i hi => ?_
  · refine (shiftPair_apply C N i₀ ν n a b).trans ?_
    rw [pairForm_swap k a b, map_neg, ← shiftPair_apply C N i₀ ν n b a]
    rfl
  · refine (shiftPair_apply_of_ne C N i₀ ν n a b hi).trans ?_
    exact (neg_zero.symm.trans (congrArg Neg.neg (shiftPair_apply_of_ne C N i₀ ν n b a hi).symm))

/-- The tuples vanish on a repeated vertex. -/
theorem shiftPair_self (n : ℕ) (a : Fin (n + 1)) :
    shiftPair (k := k) C N i₀ ν n a a = 0 := by
  refine kernelTuples_ext C N i₀ ?_ fun i hi => shiftPair_apply_of_ne C N i₀ ν n a a hi
  rw [shiftPair_apply, pairForm_self, map_zero]
  rfl

/-- The entries of a sum of tuples. -/
theorem down_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (x : ι → ((kernelTuples (squareZeroShiftFst k C N 2) r).obj (op ⦋n⦌) : Type (u + 1)))
    (i : Fin r) : ((∑ l ∈ s, x l).down i).1 = ∑ l ∈ s, ((x l).down i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The tuples sum to zero over one vertex. -/
theorem sum_shiftPair (n : ℕ) (b : Fin (n + 1)) :
    ∑ a, shiftPair (k := k) C N i₀ ν n a b = 0 := by
  refine kernelTuples_ext C N i₀ ?_ fun i hi => Subtype.ext ?_
  · rw [down_sum]
    simp only [shiftPair_apply]
    rw [← map_sum, sum_pairForm, map_zero]
    rfl
  · rw [down_sum, Finset.sum_eq_zero fun a _ => congrArg Subtype.val
      (shiftPair_apply_of_ne C N i₀ ν n a b hi)]
    rfl

/-- The tuples move to the sums over the lifts of the pairs. -/
theorem map_shiftPair {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a b : Fin (n + 1)) :
    (kernelTuples (squareZeroShiftFst k C N 2) r).map θ.op (shiftPair C N i₀ ν n a b) =
      ∑ a' ∈ Finset.univ.filter (fun i => θ.toOrderHom i = a),
        ∑ b' ∈ Finset.univ.filter (fun i => θ.toOrderHom i = b), shiftPair C N i₀ ν m a' b' := by
  refine kernelTuples_ext C N i₀ ?_ fun i hi => Subtype.ext ?_
  · simp only [down_sum, shiftPair_apply]
    refine Eq.trans ?_ ((congrArg (shiftForm C N m ν)
      (pullback_pairForm k θ.toOrderHom a b)).trans (by simp only [map_sum]))
    refine Eq.trans (congrArg ((tensorForms _).map θ.op).hom.toAlgHom
      (shiftPair_apply C N i₀ ν n a b)) ?_
    rfl
  · simp only [down_sum]
    refine Eq.trans ?_ (Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
      congrArg Subtype.val (shiftPair_apply_of_ne C N i₀ ν m a' b' hi)).symm
    exact (congrArg (fun x : kernelForms (squareZeroShiftFst k C N 2) (op ⦋n⦌) =>
      ((tensorForms (squareZeroShift k C N 2)).map θ.op).hom.toAlgHom x.1)
      (shiftPair_apply_of_ne C N i₀ ν n a b hi)).trans (map_zero _)

variable (μ : N →ₗ[k] k)

/-- A functional on the module, on the extension. -/
abbrev moduleFunctional : (squareZeroShift k C N 2).obj.carrier →ₗ[k] k where
  toFun x := μ (TrivSqZeroExt.snd x)
  map_add' x y := (congrArg μ (TrivSqZeroExt.snd_add x y)).trans (map_add μ _ _)
  map_smul' a x := (congrArg μ (TrivSqZeroExt.snd_smul a x)).trans (map_smul μ a _)

/-- The form that a functional on the module makes of an element with forms. -/
def formValue (n : ℕ) :
    ((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.carrier →ₗ[k]
      PolynomialForm k n :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ
    LinearMap.rTensor (PolynomialForm k n) (moduleFunctional C N μ) ∘ₗ
      (formsCoefficients _ n).toLinearMap

/-- The form of a pure tensor. -/
theorem formValue_formTerm (n : ℕ) (s : (squareZeroShift k C N 2).obj.carrier)
    (w : PolynomialForm k n) :
    formValue C N μ n (formTerm _ n s w) = μ (TrivSqZeroExt.snd s) • w := by
  rw [formValue, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, formsCoefficients_formTerm, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul]
  rfl

/-- The form of a degree-zero element has degree minus two. -/
theorem formValue_mem_deg {n : ℕ}
    {x : ((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.carrier}
    (hx : x ∈ ((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.deg 0) :
    formValue C N μ n x ∈ deg k n (-2) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨i, j, s, w, hij, hs, hw, rfl⟩ := hx
    refine (formValue_formTerm C N μ n s w).symm ▸ ?_
    by_cases hi : i = 2
    · exact Submodule.smul_mem _ _ ((show j = -2 by omega) ▸ hw)
    · rw [hs.2 hi, map_zero]
      convert zero_mem (deg k n (-2))
      exact zero_smul k (w : PolynomialForm k n)

/-- Taking the form commutes with the differentials. -/
theorem formValue_d (n : ℕ)
    (x : ((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.carrier) :
    formValue C N μ n (((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.d x) =
      PolynomialForm.d (formValue C N μ n x) := by
  obtain ⟨y, rfl⟩ := (formsCoefficients (squareZeroShift k C N 2) n).symm.surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s w =>
    change formValue C N μ n ((formsAlg _ (op ⦋n⦌)).d (formTerm _ n s w)) =
      PolynomialForm.d (formValue C N μ n (formTerm _ n s w))
    rw [d_formTerm, map_add, formValue_formTerm, formValue_formTerm, formValue_formTerm,
      map_smul]
    rw [show μ (TrivSqZeroExt.snd ((squareZeroShift k C N 2).obj.d s)) = 0 from
      (congrArg μ rfl).trans (map_zero μ), zero_smul, zero_add]
    refine congrArg (· • PolynomialForm.d w) ?_
    change moduleFunctional C N μ (CommDGAlgCat.degreeSign _ s) = moduleFunctional C N μ s
    induction s using DirectSum.Decomposition.inductionOn
        (squareZeroShift k C N 2).obj.deg with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | @homogeneous i s =>
      rw [CommDGAlgCat.degreeSign_apply s.2, map_zsmul]
      by_cases hi : i = 2
      · subst hi
        simp
      · rw [show moduleFunctional C N μ s.1 = 0 from
          (congrArg μ (s.2.2 hi)).trans (map_zero μ), smul_zero]

/-- The functional on the tuples in dimension two. -/
def tupleFunctional (l : PolynomialForm k 2 →ₗ[k] k) :
    ((kernelTuples (squareZeroShiftFst k C N 2) r).obj (op ⦋2⦌) : Type (u + 1)) →ₗ[k] k :=
  l ∘ₗ formValue C N μ 2 ∘ₗ (kernelForms (squareZeroShiftFst k C N 2) (op ⦋2⦌)).subtype ∘ₗ
    LinearMap.proj i₀ ∘ₗ ULift.moduleEquiv.toLinearMap

/-- The functional at the pair of the last two vertices. -/
theorem tupleFunctional_shiftPair {l : PolynomialForm k 2 →ₗ[k] k}
    (hl : l (pairForm k (1 : Fin 3) 2) = 1) (hμ : μ ν = 1) :
    tupleFunctional C N i₀ μ l (shiftPair C N i₀ ν 2 1 2) = 1 := by
  change l (formValue C N μ 2 ((shiftPair C N i₀ ν 2 1 2).down i₀).1) = 1
  rw [shiftPair_apply]
  refine (congrArg l (formValue_formTerm C N μ 2 (TrivSqZeroExt.inr ν) _)).trans ?_
  rw [TrivSqZeroExt.snd_inr, hμ, one_smul, hl]

/-- The functional kills the alternating sums of faces. -/
theorem tupleFunctional_faces {l : PolynomialForm k 2 →ₗ[k] k}
    (hl : ∀ w ∈ deg k 3 (-2), PolynomialForm.d w = 0 →
      l (pullback (Fin.succAbove (0 : Fin 4)) w) - l (pullback (Fin.succAbove (1 : Fin 4)) w) +
        l (pullback (Fin.succAbove (2 : Fin 4)) w) -
        l (pullback (Fin.succAbove (3 : Fin 4)) w) = 0)
    (x : ((kernelTuples (squareZeroShiftFst k C N 2) r).obj (op ⦋3⦌) : Type (u + 1))) :
    let P := kernelTuples (squareZeroShiftFst k C N 2) r
    tupleFunctional C N i₀ μ l (P.δ 0 x) - tupleFunctional C N i₀ μ l (P.δ 1 x) +
      tupleFunctional C N i₀ μ l (P.δ 2 x) - tupleFunctional C N i₀ μ l (P.δ 3 x) = 0 := by
  intro P
  obtain ⟨h₁, h₂, -⟩ := mem_kernelCycles.1 (x.down i₀).2
  have e : ∀ j : Fin 4, tupleFunctional C N i₀ μ l (P.δ j x) =
      l (pullback j.succAbove (formValue C N μ 3 (x.down i₀).1)) := fun j => by
    refine congrArg l ?_
    obtain ⟨y, hy⟩ := (formsCoefficients (squareZeroShift k C N 2) 3).symm.surjective (x.down i₀).1
    change formValue C N μ 2 (((tensorForms _).map (SimplexCategory.δ j).op).hom.toAlgHom
      (x.down i₀).1) = _
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s w =>
      change formValue C N μ 2 ((formsAlgMap _ _).toAlgHom (formTerm _ 3 s w)) =
        pullback j.succAbove (formValue C N μ 3 (formTerm _ 3 s w))
      rw [formsAlgMap_δ_formTerm, formValue_formTerm, formValue_formTerm, map_smul]
  rw [e, e, e, e]
  exact hl _ (formValue_mem_deg C N μ h₁)
    ((formValue_d C N μ 3 _).symm.trans ((congrArg _ h₂).trans (map_zero _)))

variable {Q : ObjectProperty (LinePoint k)} {J : Q.FullSubcategory ⥤ Type u}
  (c : ∀ ⦃x y z : SheetsOf J⦄, (x ⟶ y) → (y ⟶ z) → (sheetsGroups J).obj z)
  (hc : ∀ ⦃x y z w : SheetsOf J⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
    (sheetsGroups J).map h (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0)
  (hn : ∀ ⦃x y : SheetsOf J⦄ (f : x ⟶ y), c f (𝟙 y) = 0 ∧ c (𝟙 x) f = 0)

/-- The section of a normalised cocycle times an element of the module. -/
abbrev cocycleFamily : Family (𝟙 (nerve (SheetsOf J)))
    (sheetsIncl J ⋙ coefficientGroup (kernelTuples (squareZeroShiftFst k C N 2) r) ⋙
      underlyingSSet) :=
  classFamily c (shiftPair C N i₀ ν) hc hn (shiftPair_swap C N i₀ ν) (shiftPair_self C N i₀ ν)
    (sum_shiftPair C N i₀ ν) (map_shiftPair C N i₀ ν)

include hn in
/-- **A cocycle that is no coboundary gives a section outside the component of zero.** -/
theorem π₀_cocycleFamily_ne [Algebra ℚ k] (hν : ν ≠ 0)
    (h : ¬∃ t : ∀ ⦃x y : SheetsOf J⦄, (x ⟶ y) → (sheetsGroups J).obj y,
      ∀ ⦃x y z : SheetsOf J⦄ (f : x ⟶ y) (g : y ⟶ z),
        c f g = (sheetsGroups J).map g (t f) - t (f ≫ g) + t g) :
    SSet.π₀.mk (sectionVertex (zeroFamily J (kernelTuples (squareZeroShiftFst k C N 2) r))) ≠
      SSet.π₀.mk (sectionVertex (cocycleFamily C N i₀ ν c hc hn)) := fun he => by
  obtain ⟨l, hl, hl'⟩ := exists_faces_functional k
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend_of_notMem (p := (⊥ : Submodule k N))
    (0 : (⊥ : Submodule k N) →ₗ[k] k) (v := ν) (by simpa using hν) 1 |>.imp fun g hg => hg.2
  exact h (exists_coboundary_of_π₀_classFamily_eq c (shiftPair C N i₀ ν) hc hn
    (shiftPair_swap C N i₀ ν) (shiftPair_self C N i₀ ν) (sum_shiftPair C N i₀ ν)
    (map_shiftPair C N i₀ ν) (tupleFunctional C N i₀ μ l)
    (tupleFunctional_shiftPair C N i₀ ν μ hl hμ) (tupleFunctional_faces C N i₀ μ hl') he)

end LanglandsStatement.FormalLine

end
