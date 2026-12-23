import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleSections

/-!
# Families with connections with poles are the sections of torsors along the whole diagram

The diagram of connections with poles is the full part of itself on all its vertices, so what
holds of families with connections along such parts holds of those with connections with poles.

## Main definitions

* `LanglandsSpectral.PoleChart.allVertices`: the diagram as the full part of itself.
* `LanglandsSpectral.PoleChart.toAllVertices`, `ofAllVertices`: families with connections with
  poles as those along the full part.

## Main results

* `LanglandsSpectral.PoleChart.isEquivalence_curried_poleTorsors`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open LanglandsStatement (eqToHom_tensor_right)

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

/-- All the vertices, as the full part of the diagram. -/
def allVertices : PoleVertex.{u} ⥤ (⊤ : ObjectProperty PoleVertex.{u}).FullSubcategory :=
  ObjectProperty.lift _ (𝟭 _) fun _ ↦ trivial

/-- Families with connections with poles as families along all the vertices. -/
def toAllVertices :
    PoleFamily H P ⥤ ConnectionFamily H P (⊤ : ObjectProperty PoleVertex.{u}).ι :=
  ConnectionFamily.restrict H P (𝟭 PoleVertex.{u}) (⊤ : ObjectProperty PoleVertex.{u}).ι

/-- Families along all the vertices as families with connections with poles. -/
def ofAllVertices :
    ConnectionFamily H P (⊤ : ObjectProperty PoleVertex.{u}).ι ⥤ PoleFamily H P :=
  ConnectionFamily.restrict H P _ allVertices

/-- Maps of families with connections with poles are determined by their torsors. -/
theorem ext_of_poleTorsors {x y : PoleFamily H P} {f g : x ⟶ y} (hb : f.map.base = g.map.base)
    (h : (Functor.curry.obj (poleTorsors H P)).map f =
      (Functor.curry.obj (poleTorsors H P)).map g) :
    f = g := by
  have := ext_of_connectionTorsors (W := ⊤) le_top (f := toAllVertices.map f)
    (g := toAllVertices.map g) hb (NatTrans.ext (funext fun v ↦ congr_app h v.obj))
  exact ConnectionFamily.hom_ext (congrArg ConnectionFamily.Map.map this :)

/-- Maps of torsors along the diagram come from maps of families with connections with poles. -/
theorem exists_map_poleTorsors {x y : PoleFamily H P} (χ : x.family.base ⟶ y.family.base)
    (θ : connectionDiagram x ⟶ connectionDiagram y)
    (hθ : ∀ v, (θ.app v).base = (tensor (CommAlgCat.{u} k)).map
      ((χ, 𝟙 ((P.poleDiagram ⋙ ReductionPoint.forget X).obj v)) :
        (x.family.base, _) ⟶ (y.family.base, _))) :
    ∃ f : x ⟶ y, f.map.base = χ ∧ (Functor.curry.obj (poleTorsors H P)).map f = θ := by
  obtain ⟨f, hf, hfθ⟩ := exists_map_connectionTorsors_of_le (W := ⊤) le_top isCovered_top
    (x := toAllVertices.obj x) (y := toAllVertices.obj y) χ
    (restrictDiagramMap (⊤ : ObjectProperty PoleVertex.{u}).ι θ) fun v ↦ hθ v.obj
  refine ⟨ofAllVertices.map f, hf, NatTrans.ext (funext fun v ↦ ?_)⟩
  exact congr_app hfθ (allVertices.obj v)

/-- A diagram of torsors over the tensor products is that of a family with a connection with
poles. -/
theorem exists_poleTorsors_iso (R : CommAlgCat.{u} k)
    (S : PoleVertex.{u} ⥤ LocallyTrivialTorsor k H)
    (hS : S ⋙ LocallyTrivialTorsor.forget k H =
      valuesAt (P.poleDiagram ⋙ ReductionPoint.forget X) R) :
    ∃ (x : PoleFamily H P) (_ : x.family.base = R) (η : connectionDiagram x ≅ S),
      ∀ j, ∃ h, (η.hom.app j).base = eqToHom h := by
  obtain ⟨x, hx, η, hη⟩ := exists_connectionTorsors_iso_of_le (P := P) (W := ⊤) le_top
    isCovered_top R ((⊤ : ObjectProperty PoleVertex.{u}).ι ⋙ S)
    (congrArg ((⊤ : ObjectProperty PoleVertex.{u}).ι ⋙ ·) hS)
  exact ⟨ofAllVertices.obj x, hx, Functor.isoWhiskerLeft allVertices η,
    fun v ↦ hη (allVertices.obj v)⟩


variable (P) in
open TorsorValues in
/-- **Families with connections with poles are the sections of torsors along the diagram.** -/
theorem isEquivalence_curried_poleTorsors (R : CommAlgCat.{u} k) :
    (curried (torsorsAt_forget
      (ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙ ChartFamily.algebra H P.C)
      (P.poleDiagram ⋙ ReductionPoint.forget X) (poleTorsors_forget H P) R
      (Functor.Fiber.fiberInclusion
        (p := ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙ ChartFamily.algebra H P.C)
        (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h ↦ ?_) (fun {c c'} θ hθ ↦ ?_)
    fun S hS ↦ ?_
  · refine Functor.Fiber.hom_ext (ext_of_poleTorsors ?_ (NatTrans.ext (funext fun v ↦ h v)))
    have e : ∀ g : c ⟶ c', (g.1).map.base = eqToHom (c.2.trans c'.2.symm) := fun g ↦ by
      have := g.2
      exact (IsHomLift.fac' (ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙
        ChartFamily.algebra H P.C) (𝟙 R) g.1).trans (by simp)
    exact (e g).trans (e g').symm
  · let θ' : connectionDiagram c.1 ⟶ connectionDiagram c'.1 :=
      { app := θ.app
        naturality := fun v w f ↦ θ.naturality f }
    obtain ⟨f, hf, hfθ⟩ := exists_map_poleTorsors
      (eqToHom (c.2.trans c'.2.symm)) θ'
      fun v ↦ ((hθ v).trans (eqToHom_tensor_right (c.2.trans c'.2.symm) _ _)).trans rfl
    have hlift : Functor.IsHomLift
        (ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙ ChartFamily.algebra H P.C)
        (𝟙 R) f := by
      refine IsHomLift.of_fac' _ _ _ c.2 c'.2 ?_
      exact hf.trans (by simp; rfl)
    exact ⟨⟨f, hlift⟩, NatTrans.ext (funext fun v ↦ congr_app hfθ v)⟩
  · obtain ⟨x, hx, η, hη⟩ := exists_poleTorsors_iso R S hS
    refine ⟨Functor.Fiber.mk
      (p := ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙ ChartFamily.algebra H P.C)
      (a := x) hx, NatIso.ofComponents (fun v ↦ η.app v) (fun f ↦ η.hom.naturality f),
      fun v ↦ (hη v).choose_spec⟩

end LanglandsSpectral.PoleChart

end
