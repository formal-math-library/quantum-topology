import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PointFamilies
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.ChartLines

/-!
# Line bundles on a curve are the sections of lines along its charts

A line bundle on `X_R` has a line over `R ⊗ A` for each of two charts and their overlap, and these
lines form a section of the lines along the diagram of algebras.  Every section comes from exactly
one line bundle, up to a unique isomorphism.

## Main results

* `LanglandsStatement.isEquivalence_curried_lines`: families of lines over tensor products.
* `LanglandsStatement.isEquivalence_curried_chartLines`: line bundles on a curve.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
open DerivedGeometry.ClassicalPrestack DerivedGeometry.DiagramValues
open ClassicalLanglands.Picard (TwoChartCover)

noncomputable section

namespace LanglandsStatement

section Lines

variable {k : Type u} [Field k] {E J : Type (u + 1)} [Category.{u} E] [Category.{u} J]
  {p : E ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k} {Φ : E × J ⥤ LinePoint k}
  (hΦ : Φ ⋙ LinePoint.forget k = p.prod q ⋙ tensor (CommAlgCat.{u} k)) (R : CommAlgCat.{u} k)

/-- **Families of lines over tensor products** are the sections of the lines over `R ⊗ q`, if maps
of lines over a map of algebras come from one map of the family and all sections occur. -/
theorem isEquivalence_curried_lines
    (hfaith : ∀ {c c' : E} {φ ψ : c ⟶ c'}, p.map φ = p.map ψ →
      (∀ v, Φ.map ((φ, 𝟙 v) : (c, v) ⟶ (c', v)) = Φ.map ((ψ, 𝟙 v) : (c, v) ⟶ (c', v))) → φ = ψ)
    (hfull : ∀ {c c' : E} (χ : p.obj c ⟶ p.obj c') (θ : ∀ v, Φ.obj (c, v) ⟶ Φ.obj (c', v)),
      (∀ {v w : J} (f : v ⟶ w), Φ.map ((𝟙 c, f) : (c, v) ⟶ (c, w)) ≫ θ w =
        θ v ≫ Φ.map ((𝟙 c', f) : (c', v) ⟶ (c', w))) →
      (∀ v, (LinePoint.forget k).map (θ v) = eqToHom (Functor.congr_obj hΦ (c, v)) ≫
        (tensor (CommAlgCat.{u} k)).map ((χ, 𝟙 (q.obj v)) : (p.obj c, q.obj v) ⟶ (_, _)) ≫
          eqToHom (Functor.congr_obj hΦ (c', v)).symm) →
      ∃ φ : c ⟶ c', p.map φ = χ ∧ ∀ v, Φ.map ((φ, 𝟙 v) : (c, v) ⟶ (c', v)) = θ v)
    (hess : ∀ S : J ⥤ LinePoint k, S ⋙ LinePoint.forget k = valuesAt q R →
      ∃ (c : E) (_ : p.obj c = R) (η : (Functor.curry.obj Φ).obj c ≅ S),
        ∀ v, ∃ h, (LinePoint.forget k).map (η.hom.app v) = eqToHom h) :
    (curried (pointsAt_forget (T := linePrestack k) p q hΦ R Functor.Fiber.fiberInclusion
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  have e : ∀ {c c' : p.Fiber R} (g : c ⟶ c'), p.map g.1 = eqToHom (c.2.trans c'.2.symm) :=
    fun g ↦ by
      have := g.2
      exact (IsHomLift.fac' p (𝟙 R) g.1).trans (by simp)
  refine isEquivalence_curried _ (fun {c c'} g g' h ↦ ?_) (fun {c c'} θ hθ ↦ ?_) fun S hS ↦ ?_
  · exact Functor.Fiber.hom_ext (hfaith ((e g).trans (e g').symm) h)
  · obtain ⟨f, hf, hfθ⟩ := hfull (eqToHom (c.2.trans c'.2.symm)) θ.app (fun f ↦ θ.naturality f)
      fun v ↦ (hθ v).trans (by simp [eqToHom_whiskerRight]; rfl)
    have hlift : Functor.IsHomLift p (𝟙 R) f :=
      IsHomLift.of_fac' _ _ _ c.2 c'.2 (hf.trans (by simp))
    exact ⟨⟨f, hlift⟩, NatTrans.ext (funext hfθ)⟩
  · obtain ⟨c, hc, η, hη⟩ := hess S hS
    exact ⟨⟨c, hc⟩, NatIso.ofComponents (fun v ↦ η.app v) (fun f ↦ η.hom.naturality f), fun v ↦
      (hη v).2⟩

end Lines

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The lines at the charts lie over the tensor products. -/
theorem chartLines_comp : chartLines C ⋙ (linePrestack k).p =
    (picardPrestack X).p.prod (coverPoints C ⋙ (schemePrestack X).p) ⋙
      tensor (CommAlgCat.{u} k) :=
  (congrArg (pushedPairs (coverPoints C) ⋙ ·) (fibreLine X).toLines.w).trans
    (pushedBundles_comp (coverPoints C))

/-- **Line bundles on a curve are the sections of lines along its charts.** -/
theorem isEquivalence_curried_chartLines (R : CommAlgCat.{u} k) :
    (curried (pointsAt_forget (picardPrestack X).p (coverPoints C ⋙ (schemePrestack X).p)
      (chartLines_comp C) R
      (Functor.Fiber.fiberInclusion (p := (picardPrestack X).p) (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  refine isEquivalence_curried_lines (chartLines_comp C) R (eq_of_chartLines C)
    (fun χ θ hθ h ↦ exists_map_chartLines C χ θ hθ fun v ↦ (h v).trans
      ((Category.id_comp _).trans (Category.comp_id _))) fun S hS ↦ ?_
  obtain ⟨E, η, hη⟩ := exists_chartLines_iso C R S hS
  exact ⟨⟨R, E⟩, rfl, η, fun v ↦ ⟨_, hη v⟩⟩

end LanglandsStatement

end
