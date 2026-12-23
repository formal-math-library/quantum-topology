import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.ClassicalLanglands.Differential.ConstantMorphism
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GenericPoint

/-!
# Germs of differentials at the generic point

A differential of an open of an integral scheme has a germ in the differentials of the function
field, compatibly with restriction. For a curve it is regular at the places of the open, and the
germ of the pullback of an invariant form is its pullback to the generic point.

## Main definitions

* `ClassicalLanglands.germDifferential`: the germ.
* `AlgebraicGeometry.curveGenericPoint`: the generic point.

## Main results

* `ClassicalLanglands.germDifferential_cotangentPullback`: germs of pulled back invariant forms.
* `ClassicalLanglands.germDifferential_mem_regularForms`: regularity.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace TensorProduct
open CartesianMonoidalCategory MonObj CurveField

namespace AlgebraicGeometry

open ClassicalLanglands Scheme AlgebraicSet

/-- The generic point of the curve. -/
def curveGenericPoint {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    [IsIntegral X.left] :
    letI := functionFieldAlgebra X.hom
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k X.left.functionField)) ⟶ X :=
  Over.homMk (X.left.fromSpecStalk (genericPoint X.left))
    (fromSpecStalk_genericPoint_comp X.hom)

end AlgebraicGeometry

open AlgebraicGeometry DerivedGeometry
open AlgebraicSet (functionFieldAlgebra)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

variable [IsIntegral X.left] (W : X.left.Opens) [Nonempty W]

/-- The germ of a function at the generic point, as a map of algebras. -/
def germAlgHom :
    letI := functionFieldAlgebra X.hom
    Γ(X.left, W) →ₐ[k] X.left.functionField :=
  letI := functionFieldAlgebra X.hom
  { (X.left.germToFunctionField W).hom with
    commutes' := fun c => by
      rw [← CurveBridge.germToFunctionField_constants X.hom W c]
      rfl }

/-- The germ of a differential at the generic point. -/
def germDifferential :
    letI := functionFieldAlgebra X.hom
    Ω[Γ(X.left, W)⁄k] →+ Ω[X.left.functionField⁄k] :=
  letI := functionFieldAlgebra X.hom
  letI := (germAlgHom W).toRingHom.toAlgebra
  haveI : IsScalarTower k Γ(X.left, W) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom W).comp_algebraMap.symm
  (KaehlerDifferential.map k k Γ(X.left, W) X.left.functionField).toAddMonoidHom

omit [CharZero k] in
/-- The germ of an exact differential. -/
theorem germDifferential_D (a : Γ(X.left, W)) :
    letI := functionFieldAlgebra X.hom
    germDifferential W (KaehlerDifferential.D k _ a) =
      KaehlerDifferential.D k X.left.functionField (germAlgHom W a) := by
  let := functionFieldAlgebra X.hom
  let := (germAlgHom W).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, W) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom W).comp_algebraMap.symm
  exact KaehlerDifferential.map_D k k _ _ a

omit [CharZero k] in
/-- The germ is semilinear. -/
theorem germDifferential_smul (a : Γ(X.left, W)) (w : Ω[Γ(X.left, W)⁄k]) :
    letI := functionFieldAlgebra X.hom
    germDifferential W (a • w) = germAlgHom W a • germDifferential W w := by
  let := functionFieldAlgebra X.hom
  let := (germAlgHom W).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, W) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom W).comp_algebraMap.symm
  change KaehlerDifferential.map k k Γ(X.left, W) X.left.functionField (a • w) = _
  rw [map_smul, ← algebraMap_smul X.left.functionField]
  rfl

omit [CharZero k] in
/-- The germ commutes with restriction. -/
theorem germDifferential_map {W' : X.left.Opens} [Nonempty W'] (h : W' ≤ W)
    [Algebra Γ(X.left, W) Γ(X.left, W')] [IsScalarTower k Γ(X.left, W) Γ(X.left, W')]
    (halg : ∀ a, algebraMap Γ(X.left, W) Γ(X.left, W') a = restrictSections X h a)
    (w : Ω[Γ(X.left, W)⁄k]) :
    germDifferential W' (KaehlerDifferential.map k k Γ(X.left, W) Γ(X.left, W') w) =
      germDifferential W w := by
  let := functionFieldAlgebra X.hom
  have hg : ∀ a, germAlgHom W' (restrictSections X h a) = germAlgHom W a := fun a =>
    TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE h) _ _ a
  have hw : w ∈ Submodule.span Γ(X.left, W) (Set.range (KaehlerDifferential.D k Γ(X.left, W))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [KaehlerDifferential.map_D, germDifferential_D, germDifferential_D, halg, hg]
  | zero => simp
  | add w w' _ _ hw hw' => simp only [map_add, hw, hw']
  | smul a w _ hw =>
    rw [map_smul, ← algebraMap_smul Γ(X.left, W') a, germDifferential_smul,
      germDifferential_smul, hw, halg, hg]

/-- If the differentials are free, a differential is determined by its germ. -/
theorem germDifferential_injective
    [Module.Free Γ(X.left, W) Ω[Γ(X.left, W)⁄k]] :
    Function.Injective (germDifferential W) := by
  let := functionFieldAlgebra X.hom
  let := (germAlgHom W).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, W) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom W).comp_algebraMap.symm
  exact (injective_iff_map_eq_zero _).2 fun w hw => eq_zero_of_map_eq_zero k Γ(X.left, W)
    X.left.functionField (AlgebraicGeometry.germ_injective_of_isIntegral X.left _ _) hw

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G)

omit [CharZero k] in
/-- The germ of the pullback of an invariant form is its pullback to the generic point. -/
theorem germDifferential_cotangentPullback (hW : IsAffineOpen W) (v : k ⊗[B₀] Ω[B₀⁄k]) :
    letI := functionFieldAlgebra X.hom
    germDifferential W (cotangentPullback (R := Γ(X.left, W)) j₀ h₀ (affineChart hW ≫ f) v) =
      cotangentPullback j₀ h₀ (curveGenericPoint X ≫ f) v := by
  let := functionFieldAlgebra X.hom
  let := (germAlgHom W).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, W) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom W).comp_algebraMap.symm
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, W))) ⟶ X := affineChart hW
  let φ := IsScalarTower.toAlgHom k Γ(X.left, W) X.left.functionField
  have hgW : genericPoint X.left ∈ W :=
    (genericPoint_spec X.left).mem_open_set_iff W.2 |>.2
      (by simpa using Set.nonempty_coe_sort.1 ‹Nonempty W›)
  have hl : (specMap φ).left = Spec.map (X.left.presheaf.germ W (genericPoint X.left) hgW) := rfl
  have e₀ : specMap φ ≫ j = curveGenericPoint X := Over.OverMorphism.ext <|
    (congrArg (· ≫ hW.fromSpec) hl).trans (hW.fromSpecStalk_eq_fromSpecStalk hgW)
  have e : specMap φ ≫ (j ≫ f) = curveGenericPoint X ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) e₀)
  have h := cotangentPullback_comp j₀ h₀ (R' := X.left.functionField) (j ≫ f)
  rw [e] at h
  rw [h]
  rfl

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- The germ is regular at the places of the open. -/
theorem germDifferential_mem_regularForms (w : Ω[Γ(X.left, W)⁄k]) {x : _root_.closedPoints X.left}
    (hx : x.1 ∈ W) :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    germDifferential W w ∈ regularForms (CurveBridge.toPlace X.hom x) := by
  let := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  have hmem : ∀ a, germAlgHom W a ∈ (CurveBridge.toPlace X.hom x).ring := fun a =>
    (CurveBridge.mem_toPlace_ring_iff X.hom x _).2 ⟨X.left.presheaf.germ W x.1 hx a,
      Scheme.algebraMap_germ_eq_germToFunctionField X.left hx a⟩
  have hw : w ∈ Submodule.span Γ(X.left, W) (Set.range (KaehlerDifferential.D k Γ(X.left, W))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [germDifferential_D]
    exact D_mem_regularForms (hmem a)
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' _ _ hw hw' => rw [map_add]; exact add_mem hw hw'
  | smul a w _ hw =>
    rw [germDifferential_smul]
    exact smul_mem_regularForms (hmem a) hw

end ClassicalLanglands

end
