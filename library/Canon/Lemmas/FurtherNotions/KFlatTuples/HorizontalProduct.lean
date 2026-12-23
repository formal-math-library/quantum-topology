/-
The product of functions, pulled back along a morphism, as a horizontal multilinear map.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.ChainMaps
import Canon.Lemmas.DerivedGeometry.DModuleExamples
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.Derivative
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionDet
import Canon.Lemmas.FurtherNotions.KFlatTuples.PulledProduct

/-!
# The product of functions is horizontal

Let `f : Y ⟶ X` be a morphism of schemes over a field with `X` smooth.  The product of any number
of functions on `X`, pulled back to `Y`, is a multilinear map between complexes of D-modules that
respects the connections: vector fields on `Y` differentiate it one factor at a time.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme DerivedGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- In coordinates a vector field differentiates the product one factor at a time. -/
theorem vectorField_pulledProduct {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    (hU : IsAffineOpen U) {N : ℕ} (cs : CoordinateSystem k Γ(X.left, U) (Fin N))
    {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W}
    (hv : IsVectorField v)
    (x : ι → GradedSection ((forgetActionComplex X).obj (functionsComplex X)) U) (n : ℤ) :
    v.1 ⟨W, le_rfl⟩ (restrictSections Y h (pulledProduct f x n)) =
      coordinateSum (K := fun _ : ι => functionsComplex X) (productMap f ι) hU cs h v x n := by
  have hterm : ∀ a j, restrictSections Y h (pulledProduct f (Function.update x a
      ⟨(x a).1, cs.deriv j (toFunction (x a))⟩) n) = if ∑ b, (x b).1 = n then
        f.left.appLE U W h (cs.deriv j (toFunction (x a)) *
          ∏ b ∈ Finset.univ.erase a, toFunction (x b)) else 0 := fun a j => by
    rw [pulledProduct_update, Finset.sdiff_singleton_eq_erase,
      Finset.add_sum_erase _ (fun b => (x b).1) (Finset.mem_univ a)]
    split_ifs
    · rfl
    · exact map_zero _
  have hsum : coordinateSum (K := fun _ : ι => functionsComplex X) (productMap f ι) hU cs h v x n =
      ∑ a, ∑ j, v.1 ⟨W, le_rfl⟩ (f.left.appLE U W h (cs.coord j)) *
        restrictSections Y h (pulledProduct f (Function.update x a
          ⟨(x a).1, cs.deriv j (toFunction (x a))⟩) n) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    refine (functionSMul_structureModule _ _).trans ?_
    exact congrArg (fun s : Γ(X.left, U) => v.1 ⟨W, le_rfl⟩ (f.left.appLE U W h (cs.coord j)) *
      restrictSections Y h (pulledProduct f (Function.update x a ⟨(x a).1, s⟩) n))
        (coordinateField_apply hU cs j (toFunction (x a)))
  rw [hsum]
  simp only [hterm]
  unfold pulledProduct
  split_ifs
  · refine (vectorField_appLE_eq_sum cs h hv _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(cs.deriv j).map_prod_eq_sum, map_sum, Finset.mul_sum]
  · simp

/-- **The product of functions is horizontal.** -/
theorem isHorizontalMultilinear_productMap [Smooth X.hom] (f : Y ⟶ X) (ι : Type) [Fintype ι]
    [LinearOrder ι] :
    IsHorizontalMultilinear (f := f) (K := fun _ : ι => functionsComplex X)
      (L := functionsComplex Y) (productMap f ι) := by
  intro U x n r c m hx W h v hv
  refine Eq.trans ?_ (b := leibnizSum (K := fun _ : ι => functionsComplex X) (productMap f ι) h v x
    n c m) rfl
  refine ext_preimage_coordinates f (N := (forgetAction Y).obj (structureModule Y)) h
    fun U₂ hle hU₂ d cs W' hW h' => ?_
  refine Eq.trans ?_ ((res_leibnizSum (K := fun _ : ι => functionsComplex X) (productMap f ι) h hW v
    x n c m).trans ((leibnizSum_restrict (K := fun _ : ι => functionsComplex X) (productMap f ι) hle
      h' _ x n c m).symm.trans (leibnizSum_eq_coordinateSum (K := fun _ : ι => functionsComplex X)
        (productMap f ι) hU₂ cs h' (hv.restrict hW) _ n _ _ fun a => (hx a).restrict hle))).symm
  refine Eq.trans ?_ (vectorField_pulledProduct hU₂ cs h' (hv.restrict hW) _ n)
  refine (v.2.1 ⟨W, le_rfl⟩ ⟨W', hW⟩ hW (restrictSections Y h (pulledProduct f x n))).trans ?_
  refine congrArg (v.1 ⟨W', hW⟩) ?_
  rw [← restrictSections_pulledProduct, restrictSections_restrictSections,
    restrictSections_restrictSections]

/-- A horizontal map takes sections killed by all vector fields to one, in any number of
variables. -/
theorem operatorSMul_horizontal_eq_zero {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    {L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
    {φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj L)} (hφ : IsHorizontalMultilinear φ)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (hx : ∀ a (V : X.left.Opens) (h : V ≤ U) (v : differentialOperatorsOn X V), IsVectorField v →
      operatorSMul ((K a).X (x a).1) v (restrictDSection ((K a).X (x a).1) h (x a).2) = 0)
    (n : ℤ) {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W}
    (hv : IsVectorField v) :
    operatorSMul (L.X n) v (restrictDSection (L.X n) h (φ.app U x n)) = 0 :=
  (hφ U x n (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (fun a V h v hv => (hx a V h v hv).trans Finset.sum_empty.symm) W h v hv).trans (by simp)

open DModuleExamples DifferentialOperatorSheafTests Polynomial in
/-- On the affine line with coordinate `t`, the product of functions times `t` is linear over
functions in each variable and is not horizontal. -/
theorem not_isHorizontalMultilinear_scaled (ι : Type) [Fintype ι] [LinearOrder ι] :
    ¬ IsHorizontalMultilinear (f := 𝟙 (line k)) (K := fun _ : ι => functionsComplex (line k))
      (L := functionsComplex (line k))
      ((productMap (𝟙 (line k)) ι).postcomp
        (scaleComplex k ((forgetActionComplex (line k)).obj (functionsComplex (line k))))) := by
  intro hφ
  have hd : IsVectorField (derivationOperator (k := k) (A := k[X]) Polynomial.derivative') :=
    fun V a b => germ_injective fun x => localDerivation_mul _ (germ a x) (germ b x)
  have h := operatorSMul_horizontal_eq_zero hφ (U := ⊤) (fun _ => ⟨0, (1 : Γ((line k).left, ⊤))⟩)
    (fun a V h v hv => by
      have h1 : v.1 ⟨V, le_rfl⟩ 1 = 0 := by simpa using hv ⟨V, le_rfl⟩ 1 1
      refine Eq.trans (congrArg (v.1 ⟨V, le_rfl⟩) (map_one (restrictSections (line k) h))) h1)
    0 le_rfl hd
  have hone : pulledProduct (𝟙 (line k)) (U := ⊤)
      (fun _ : ι => ⟨0, (1 : Γ((line k).left, ⊤))⟩) 0 = 1 := by
    refine (if_pos (Finset.sum_const_zero)).trans ?_
    exact (congrArg ((𝟙 (line k) : line k ⟶ line k).left.app ⊤) Finset.prod_const_one).trans
      (map_one _)
  have hval : functionSMul (structureModule (line k))
      (restrictSections (line k) (le_top : ⊤ ≤ ⊤) (coordinate k))
      (pulledProduct (𝟙 (line k)) (U := ⊤) (fun _ : ι => ⟨0, (1 : Γ((line k).left, ⊤))⟩) 0) =
        coordinate k := by
    refine (functionSMul_structureModule _ _).trans ?_
    rw [restrictSections_self]
    exact (congrArg (coordinate k * ·) hone).trans (mul_one _)
  have h' : (derivationOperator (k := k) (A := k[X]) Polynomial.derivative').1 ⟨⊤, le_rfl⟩
      (coordinate k) = 0 :=
    (congrArg ((derivationOperator (k := k) (A := k[X]) Polynomial.derivative').1 ⟨⊤, le_rfl⟩)
      (hval.symm.trans (restrictSections_self (line k) ⊤ _).symm)).trans h
  have h1 := (derivationOperator_apply Polynomial.derivative' Polynomial.X).symm.trans h'
  rw [Polynomial.derivative'_apply, derivative_X] at h1
  exact one_ne_zero (α := k[X]) (by
    simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of k[X])).hom.hom h1)

end FurtherNotions.KFlatTuples

end
