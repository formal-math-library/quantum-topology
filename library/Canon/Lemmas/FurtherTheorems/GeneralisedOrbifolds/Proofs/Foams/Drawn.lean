/-
The foams of a bordism with a graph.
-/
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam

/-!
# The foams of a bordism with a graph

The foamifications of a bordism with a ribbon graph are the foams of the graphs along the dual of a
triangulation that are equal to its own by graphical calculus.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsDrawnFoam`: the foam of a graph that is drawn on it.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isFoamification_iff`: foamifications are such foams.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [MonoidalCategory D.CrossingObject] [RightRigidCategory D.CrossingObject]

/-- The graph `Γ` is a ribbonisation of the foam of the graph `R`, which lies along the dual of the
triangulation `t`. -/
def IsDrawnFoam (L : (CrossingObject.forget D).LaxMonoidal)
    {S S' : DecoratedSurface D.CrossingObject} {G : Skeleton S} {G' : Skeleton S'}
    {W : BordismB S.surface S'.surface}
    (t : BordismTriangulation W G.triangulation G'.triangulation)
    (R : CobordismGraph (S := S) (S' := S') W)
    (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) W) : Prop :=
  ∃ (line : Fin R.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
    (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (x : t.toTriangulation.Simplex 2 → Option D.CrossingObject)
    (f : t.toTriangulation.Simplex 3 → Arrow D.CrossingObject)
    (a : t.toTriangulation.Simplex 3 → Arrow C),
    IsAlongDual t R line point ∧
    (∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ)) ∧ (∀ F ∉ Set.range line, x F = none) ∧
    (∀ c, f (point c) = Arrow.mk (R.diagram.colouring.coupon c)) ∧
    (∀ s, IsPointLabel L (t.sign s) (fun i => x (s.face i)) (f s) (a s)) ∧
    D.IsRibbonisation t (fun F => lineLabel (x F)) (D.discLabel t) a Γ

/-- **The foamifications of a bordism** are the foams of the graphs that are equal to its own by
graphical calculus. -/
theorem isFoamification_iff [BraidedCategory D.CrossingObject]
    {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject} {L : (CrossingObject.forget D).LaxMonoidal}
    {S S' : DecoratedSurface D.CrossingObject} {G : Skeleton S} {G' : Skeleton S'}
    {M : DecoratedCobordism S S'}
    {t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation}
    {Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB} :
    IsFoamification θ' L M t Γ ↔ D.IsCanonicalStructure θ' L ∧
      ∃ R : CobordismGraph (S := S) (S' := S') M.toBordismB,
        IsEqualInCalculus k θ' M ⟨M.toBordismB, R, M.weight⟩ ∧ IsDrawnFoam L t R Γ := by
  constructor
  · rintro ⟨m, γ, a, ⟨hL, R, line, point, x, hM, hR, hx, hx', hm, hγ, ha⟩, hΓ⟩
    obtain rfl : m = fun F => lineLabel (x F) := funext hm
    obtain rfl : γ = D.discLabel t := funext hγ
    let f (c : Fin R.diagram.graph.coupons) := Arrow.mk (R.diagram.colouring.coupon c)
    have hf (c) : (f ∘ point.symm) (point c) = f c := congrArg f (point.symm_apply_apply c)
    refine ⟨hL, R, hM, line, point, x, f ∘ point.symm, a, hR, hx, hx', hf, fun s => ?_, hΓ⟩
    obtain ⟨c, rfl⟩ := point.surjective s
    exact (hf c).symm ▸ ha c
  · rintro ⟨hL, R, hM, line, point, x, f, a, hR, hx, hx', hf, ha, hΓ⟩
    exact ⟨_, _, a, ⟨hL, R, line, point, x, hM, hR, hx, hx', fun _ => rfl, fun _ => rfl,
      fun c => hf c ▸ ha (point c)⟩, hΓ⟩

end FurtherTheorems.GeneralisedOrbifolds

end
