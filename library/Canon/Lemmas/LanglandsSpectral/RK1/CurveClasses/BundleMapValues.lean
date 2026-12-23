import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Symmetry
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleMap
import Canon.Lemmas.LanglandsSpectral.RK1.TensorValues

/-!
# The bundles of an Abel–Jacobi map evaluated at a point

An Abel–Jacobi map sends a point `ξ` to the inverse of the ideal of its graph.  The diagonal is
symmetric, so the value at a rational point `x` has the class of the inverse image along `ξ` of
`O(x)`, and the composite is joined over the identity to any family of bundles with these classes.

See more: Milne, *Jacobian varieties*, Section 2.

## Main results

* `LanglandsSpectral.CurveClasses.along_sectionAlong_graphIdealClass`.
* `LanglandsSpectral.CurveClasses.exists_vertical_of_mk_eq`,
  `LanglandsSpectral.CurveClasses.exists_vertical_bundleMap`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.LineClass
open DerivedGeometry ClassicalLanglands
open LanglandsSpectral.RK1 (classifyingGm classifyingGmPoints evaluationAt exists_vertical_of_iso)

namespace LanglandsSpectral.CurveClasses

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- **The value at a point of the ideal class of a graph.** -/
theorem along_sectionAlong_graphIdealClass {S : Over (Spec (CommRingCat.of k))} (ξ : S ⟶ X) :
    along (sectionAlong x S) (Autoduality.graphIdealClass ξ) =
      along ξ (Autoduality.pointIdealClass x) := by
  rw [← Autoduality.along_diagonal_right x, ← Category.comp_id ξ,
    ← Autoduality.along_graphIdealClass ξ (𝟙 X), along_along, along_along]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [sectionAlong]

/-- A bundle inverse to the ideal of a graph is joined at `x` to a bundle of the class of
`O(x)`. -/
theorem exists_vertical_of_graphIdeal {R : CommAlgCat.{u} k}
    (ξ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X) (b : (picardPrestack X).obj)
    (hb : (picardPrestack X).p.obj b = R)
    (e : Scheme.Modules.tensorObj (bundleAt b) (Scheme.Modules.idealModule (lift
        (show (algSpec (CommRingCat.of k)).obj (op ((picardPrestack X).p.obj b)) ⟶ X from
          ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (eqToHom hb.symm) ξ) (𝟙 _)).left) ≅
      SheafOfModules.unit _)
    (N : (classifyingGmPoints (CommRingCat.of k)).obj ⟨R⟩)
    (hN : Scheme.LineClass.mk N.of.obj N.of.property =
      along ξ (Autoduality.pointIdealClass x)⁻¹) :
    ∃ (h : (classifyingGm (CommRingCat.of k)).p.obj ((evaluationAt x).obj b) = R)
      (θ : (evaluationAt x).obj b ⟶
        ((⟨R, N⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints (CommRingCat.of k))) :
          (classifyingGm (CommRingCat.of k)).obj)),
      (classifyingGm (CommRingCat.of k)).p.map θ = eqToHom h := by
  obtain ⟨T, M⟩ := b
  change T = R at hb
  subst hb
  let c : ((X ⊗ (algSpec (CommRingCat.of k)).obj (op T)).left).LineClass :=
    Scheme.LineClass.mk M.of.obj M.of.property
  have hξ : (show (algSpec (CommRingCat.of k)).obj (op T) ⟶ X from
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (𝟙 T) ξ) = ξ :=
    ConcreteCategory.congr_hom (((Scheme.schemePoints (CommRingCat.of k)).obj X).map_id T) ξ
  let ξ' : (algSpec (CommRingCat.of k)).obj (op T) ⟶ X :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (𝟙 T) ξ
  have hc : c * Autoduality.graphIdealClass ξ' = 1 := Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  replace hc : c * Autoduality.graphIdealClass ξ = 1 :=
    (congrArg (fun q => c * Autoduality.graphIdealClass q) hξ).symm.trans hc
  have hclass : along (sectionAlong x ((algSpec (CommRingCat.of k)).obj (op T))) c =
      Scheme.LineClass.mk N.of.obj N.of.property := by
    rw [hN, eq_inv_of_mul_eq_one_left hc,]
    simp only [along, map_inv]
    exact congrArg Inv.inv (along_sectionAlong_graphIdealClass x ξ)
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 hclass
  obtain ⟨θ, hθ⟩ := RK1.exists_vertical_of_modules
    ((evaluationAt x).obj (⟨T, M⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber N i rfl rfl
  exact ⟨rfl, θ, hθ⟩

/-- **Bundles of the class of `O(x)` are joined to the evaluated Abel–Jacobi map.** -/
theorem exists_vertical_of_mk_eq
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a) (z : (schemePrestack X).obj)
    (N : (classifyingGmPoints (CommRingCat.of k)).obj ⟨z.1⟩)
    (hN : Scheme.LineClass.mk N.of.obj N.of.property =
      along (show (algSpec (CommRingCat.of k)).obj (op z.1) ⟶ X from z.2)
        (Autoduality.pointIdealClass x)⁻¹) :
    ∃ θ : (a.comp (evaluationAt x)).obj z ⟶
        ((⟨z.1, N⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints (CommRingCat.of k))) :
          (classifyingGm (CommRingCat.of k)).obj),
      (classifyingGm (CommRingCat.of k)).p.map θ = eqToHom ((a.comp (evaluationAt x)).w_obj z) := by
  obtain ⟨e⟩ := ha z
  obtain ⟨_, θ, hθ⟩ := exists_vertical_of_graphIdeal x z.2 (a.obj z) (a.w_obj z) e N hN
  exact ⟨θ, hθ⟩

/-- **The map of a bundle of class `O(x)` has the values of the evaluated Abel–Jacobi map.** -/
theorem exists_vertical_bundleMap
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a) {N : X.left.Modules} (hN : N.IsInvertible)
    (hc : Scheme.LineClass.mk N hN = (Autoduality.pointIdealClass x)⁻¹)
    (z : (schemePrestack X).obj) :
    ∃ θ : (a.comp (evaluationAt x)).obj z ⟶ (bundleMap hN).obj z,
      (classifyingGm (CommRingCat.of k)).p.map θ =
        eqToHom (((a.comp (evaluationAt x)).w_obj z).trans ((bundleMap hN).w_obj z).symm) :=
  exists_vertical_of_mk_eq x ha z ((bundleMap hN).obj z :
      Pseudofunctor.Grothendieck (classifyingGmPoints (CommRingCat.of k))).fiber
    ((Scheme.LineClass.pullback_mk _ hN).symm.trans (congrArg _ hc))

end LanglandsSpectral.CurveClasses
