import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.KeptLifts

/-!
# Objects at the corner of a square over one algebra

In a category cofibred in groupoids over operations and algebras an object over another algebra
with compatible morphisms to the two sides of a square gives one over the algebra of the square,
and an object at the end of a map along which objects correspond is one of a morphism over it.

## Main results

* `LanglandsTheory.Hecke.exists_corner_of_algebraHom`: change of the algebra of a corner.
* `LanglandsTheory.Hecke.exists_source_of_essSurj`: objects over a map along which they correspond.
-/

universe u v

open CategoryTheory LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

include hlift hfac in
/-- **An object with compatible morphisms to the sides of a square gives one over the algebra of
the square**, along the map of algebras. -/
theorem exists_corner_of_algebraHom {x y u' v' : B} {e : x ⟶ y} {f : x ⟶ u'} {e' : u' ⟶ v'}
    {f' : y ⟶ v'} (hsq : f ≫ e' = e ≫ f') {R R' : CommAlgCat.{u} k} (φ : R' ⟶ R)
    {A₀ U Y V : C} (u₀ : A₀ ⟶ U) (y₀ : A₀ ⟶ Y) (ψu : U ⟶ V) (ψy : Y ⟶ V)
    (hu₀ : p.IsHomLift (Prod.mkHom f φ : (x, R') ⟶ (u', R)) u₀)
    (hy₀ : p.IsHomLift (Prod.mkHom e φ : (x, R') ⟶ (y, R)) y₀)
    (hu : p.IsHomLift (Prod.mkHom e' (𝟙 R) : (u', R) ⟶ (v', R)) ψu)
    (hy : p.IsHomLift (Prod.mkHom f' (𝟙 R) : (y, R) ⟶ (v', R)) ψy)
    (w : u₀ ≫ ψu = y₀ ≫ ψy) :
    ∃ (A : C) (φu : A ⟶ U) (φy : A ⟶ Y),
      p.IsHomLift (Prod.mkHom f (𝟙 R) : (x, R) ⟶ (u', R)) φu ∧
      p.IsHomLift (Prod.mkHom e (𝟙 R) : (x, R) ⟶ (y, R)) φy ∧ φu ≫ ψu = φy ≫ ψy := by
  let ι₀ : (x, R') ⟶ (x, R) := Prod.mkHom (𝟙 x) φ
  have hι : ∀ {σ : B} (o : x ⟶ σ),
      ι₀ ≫ (Prod.mkHom o (𝟙 R) : (x, R) ⟶ (σ, R)) = Prod.mkHom o φ :=
    fun o => Prod.ext (Category.id_comp o) (Category.comp_id φ)
  obtain ⟨A, ι, hι'⟩ := exists_lift_of_obj_eq hlift
    (IsHomLift.domain_eq p (Prod.mkHom f φ : (x, R') ⟶ (u', R)) u₀) ι₀
  obtain ⟨φu, ⟨hφu, hφu'⟩, -⟩ := existsUnique_factor_isHomLift hfac
    (g := (Prod.mkHom f (𝟙 R) : (x, R) ⟶ (u', R))) ι u₀ hι' (by rw [hι]; exact hu₀)
  obtain ⟨φy, ⟨hφy, hφy'⟩, -⟩ := existsUnique_factor_isHomLift hfac
    (g := (Prod.mkHom e (𝟙 R) : (x, R) ⟶ (y, R))) ι y₀ hι' (by rw [hι]; exact hy₀)
  refine ⟨A, φu, φy, hφu, hφy, ?_⟩
  refine (existsUnique_factor_isHomLift hfac
    (g := (Prod.mkHom (f ≫ e') (𝟙 R) : (x, R) ⟶ (v', R))) ι (u₀ ≫ ψu) hι' ?_).unique
      ⟨?_, by rw [← Category.assoc, hφu']⟩ ⟨?_, by rw [← Category.assoc, hφy', w]⟩
  · rw [← mkHom_comp_mkHom, ← Category.assoc, hι]
    infer_instance
  · rw [← mkHom_comp_mkHom]
    infer_instance
  · rw [hsq, ← mkHom_comp_mkHom]
    infer_instance

include hlift hfac in
/-- **An object at the end of a map along which objects correspond is the target of a morphism
over it.** -/
theorem exists_source_of_essSurj {σ τ : B} (q : σ ⟶ τ) {R : CommAlgCat.{u} k}
    [(Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p hlift hfac q) R)).EssSurj]
    {E : C} (hE : p.obj E = (τ, R)) :
    ∃ (Q : C) (qE : Q ⟶ E), p.IsHomLift (Prod.mkHom q (𝟙 R) : (σ, R) ⟶ (τ, R)) qE := by
  let G := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (operationTransport p hlift hfac q) R)
  let e : FibreObjects hlift hfac τ R := ⟨⟨E, congrArg Prod.fst hE⟩, congrArg Prod.snd hE⟩
  let a := G.objPreimage e
  refine ⟨a.1.1, transportHom p hlift q a.1 ≫ (G.objObjPreimageIso e).hom.1.1, ?_⟩
  have := isHomLift_transportHom hlift q a.1 (R := R) a.2
  have := isHomLift_fibre hlift hfac (G.objObjPreimageIso e).hom
  rw [← Category.comp_id (Prod.mkHom q (𝟙 R) : (σ, R) ⟶ (τ, R))]
  exact @CategoryTheory.IsHomLift.comp _ _ _ _ p _ _ _ _ _ _
    (Prod.mkHom q (𝟙 R) : (σ, R) ⟶ (τ, R)) (𝟙 (τ, R)) (transportHom p hlift q a.1)
    (G.objObjPreimageIso e).hom.1.1 _ _

end LanglandsTheory.Hecke

end
