/-
The product of functions, pulled back along a morphism, as a multilinear map of complexes.
-/
import Canon.DerivedGeometry.ComplexMultilinearMap
import Canon.DerivedGeometry.DModulePullback
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# The product of functions as a multilinear map

The functions on a scheme, placed in every degree with zero differentials, are a complex of
D-modules.  Along a morphism `f : Y ⟶ X` the product of any number of functions on `X`, pulled back
to `Y`, is a multilinear map of the underlying complexes.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme DerivedGeometry

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

variable {k : Type u} [Field k]

/-- The functions in every degree, with the action of differential operators and zero
differentials. -/
def functionsComplex (X : Over (Spec (CommRingCat.of k))) :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ where
  X _ := structureModule X
  d _ _ := 0

/-- The underlying complex of sheaves of modules. -/
@[reducible] def functionsModules (X : Over (Spec (CommRingCat.of k))) :
    CochainComplex X.left.Modules ℤ :=
  haveI : (forgetAction X).Additive := SheafOfModules.instAdditiveRestrictScalars _
  ((forgetAction X).mapHomologicalComplex (ComplexShape.up ℤ)).obj (functionsComplex X)

variable {X Y : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- A section of the complex of functions, as a function. -/
def toFunction (x : GradedSection (functionsModules X) U) :
    Γ(X.left, U) :=
  x.2

/-- Functions act on functions by multiplication. -/
theorem functionSMul_structureModule (r s : Γ(X.left, U)) :
    functionSMul (structureModule X) r s = r * s :=
  congrArg (· * s) (restrictSections_self X U r)

/-- The product of functions pulled back along `f`, in the sum of the degrees and zero elsewhere. -/
def pulledProduct (f : Y ⟶ X) {ι : Type} [Fintype ι]
    (x : ι → GradedSection (functionsModules X) U) (n : ℤ) :
    Γ(Y.left, f.left ⁻¹ᵁ U) :=
  if ∑ a, (x a).1 = n then f.left.app U (∏ a, toFunction (x a)) else 0

/-- The product as a function of one factor. -/
theorem pulledProduct_update (f : Y ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → GradedSection (functionsModules X) U) (a : ι) (m : ℤ)
    (v : Γ(X.left, U)) (n : ℤ) :
    pulledProduct f (Function.update x a ⟨m, v⟩) n =
      if m + ∑ b ∈ Finset.univ \ {a}, (x b).1 = n then
        f.left.app U (v * ∏ b ∈ Finset.univ \ {a}, toFunction (x b)) else 0 := by
  have h := funext fun b => Function.apply_update (fun _
    (y : GradedSection (functionsModules X) U) => y.1) x a ⟨m, v⟩ b
  have h' := funext fun b => Function.apply_update (fun _ => toFunction) x a
    (⟨m, v⟩ : GradedSection (functionsModules X) U) b
  unfold pulledProduct
  rw [h, Finset.sum_update_of_mem (Finset.mem_univ a), h',
    Finset.prod_update_of_mem (Finset.mem_univ a)]
  rfl

/-- The product is additive in each factor. -/
theorem pulledProduct_add (f : Y ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → GradedSection (functionsModules X) U) (a : ι) (m : ℤ)
    (v w : Γ(X.left, U)) (n : ℤ) :
    pulledProduct f (Function.update x a ⟨m, v + w⟩) n =
      pulledProduct f (Function.update x a ⟨m, v⟩) n +
        pulledProduct f (Function.update x a ⟨m, w⟩) n := by
  simp only [pulledProduct_update]
  split_ifs
  · rw [add_mul, map_add]
  · rw [add_zero]

/-- The product is linear along `f` in each factor. -/
theorem pulledProduct_smul (f : Y ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → GradedSection (functionsModules X) U) (a : ι) (m : ℤ)
    (r v : Γ(X.left, U)) (n : ℤ) :
    pulledProduct f (Function.update x a ⟨m, r * v⟩) n =
      f.left.app U r * pulledProduct f (Function.update x a ⟨m, v⟩) n := by
  simp only [pulledProduct_update]
  split_ifs
  · rw [mul_assoc, map_mul]
  · rw [mul_zero]

/-- The product commutes with restrictions. -/
theorem restrictSections_pulledProduct (f : Y ⟶ X) {ι : Type} [Fintype ι] {V : X.left.Opens}
    (h : V ≤ U) (x : ι → GradedSection (functionsModules X) U)
    (n : ℤ) :
    restrictSections Y (f.left.preimage_mono h) (pulledProduct f x n) =
      pulledProduct f (fun a => (x a).restrict (homOfLE h)) n := by
  change _ = if ∑ a, (x a).1 = n then
    f.left.app V (∏ a, restrictSections X h (toFunction (x a))) else 0
  unfold pulledProduct
  split_ifs
  · rw [← map_prod]
    exact (congrArg (fun g => g.hom (∏ a, toFunction (x a)))
      (f.left.naturality (homOfLE h).op)).symm
  · exact map_zero _

/-- The product of functions pulled back along `f`, as a multilinear map of complexes. -/
def productMap (f : Y ⟶ X) (ι : Type) [Fintype ι] [LinearOrder ι] :
    ComplexMultilinearMap f.left
      (fun _ : ι => functionsModules X)
      (functionsModules Y) where
  app U x n := pulledProduct f x n
  app_eq_zero _ _ _ h := if_neg h
  map_add U x a m v w n := pulledProduct_add f x a m v w n
  map_smul U x a m r v n :=
    (congrArg (fun s : Γ(X.left, U) => pulledProduct f (Function.update x a ⟨m, s⟩) n)
      (functionSMul_structureModule r v)).trans ((pulledProduct_smul f x a m r v n).trans
        (functionSMul_structureModule _ _).symm)
  naturality {U V} i x n := restrictSections_pulledProduct f i.le x n
  leibniz U x n := by
    refine Eq.trans (b := 0) rfl (Finset.sum_eq_zero fun a _ => ?_).symm
    have h : pulledProduct f (Function.update x a ⟨(x a).1 + 1, (0 : Γ(X.left, U))⟩) (n + 1) = 0 :=
      (pulledProduct_update f x a _ 0 _).trans (by rw [zero_mul, map_zero, ite_self])
    have h' (q : ℤ) : q.negOnePow •
        pulledProduct f (Function.update x a ⟨(x a).1 + 1, (0 : Γ(X.left, U))⟩) (n + 1) = 0 := by
      rw [h, smul_zero]
    exact h' _

end FurtherNotions.KFlatTuples

end
