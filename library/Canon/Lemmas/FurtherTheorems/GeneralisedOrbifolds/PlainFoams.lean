/-
Foams without strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyFoams
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PointLabel
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam

/-!
# Foams without strands

On surfaces without punctures the skeleta are the triangulations, and the foams without strands are
those of the special orbifold datum.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.eq_plainSkeleton`: the skeleta without punctures.
* `FurtherTheorems.GeneralisedOrbifolds.isRibbonDiagram_plain`: the ribbon diagrams without strands.
* `FurtherTheorems.GeneralisedOrbifolds.isRibbonDiagram_of_isEmpty`: bordisms without points have them.
* `FurtherTheorems.GeneralisedOrbifolds.isFoamification_plain`: the foams without strands.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

variable (D) in
/-- The skeleton on a triangulation of a surface without punctures. -/
def plainSkeleton {S : DecoratedSurface D.CrossingObject} (hS : S.marks = ∅)
    (τ : OrderedTriangulation S.surface) : Skeleton S where
  triangulation := τ
  puncture _ := none
  marks_eq := hS.trans (Set.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨_, _, h, -⟩ := hp
    cases h).symm

/-- A surface without punctures has only these skeleta. -/
theorem eq_plainSkeleton {S : DecoratedSurface D.CrossingObject} (hS : S.marks = ∅)
    (G : Skeleton S) : G = plainSkeleton D hS G.triangulation := by
  obtain ⟨τ, x, h⟩ := G
  obtain rfl : x = fun _ => none := funext fun F => Option.eq_none_iff_forall_ne_some.2 fun X hX =>
    (Set.ext_iff.1 (hS.symm.trans h) _).2 ⟨F, X, hX, rfl⟩
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- The labels of a ribbon diagram **without strands** are those of the datum. -/
theorem isRibbonDiagram_plain (hL : D.IsCanonicalStructure θ' L)
    {S S' : DecoratedSurface D.CrossingObject} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {M : DecoratedCobordism S S'}
    {t : BordismTriangulation M.toBordismB τ τ'}
    {R : CobordismGraph (S := S) (S' := S') M.toBordismB}
    {line : Fin R.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2}
    {point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (hM : IsEqualInCalculus k θ' M ⟨M.toBordismB, R, M.weight⟩) (hR : IsAlongDual t R line point)
    (h₀ : IsEmpty (Fin R.diagram.graph.ribbons))
    (h₁ : ∀ c, Arrow.mk (R.diagram.colouring.coupon c) = Arrow.mk (𝟙 (𝟙_ D.CrossingObject))) :
    IsRibbonDiagram θ' L M t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) :=
  ⟨hL, R, line, point, fun _ => none, hM, hR, fun ρ => h₀.elim ρ, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl, fun c => (h₁ c).symm ▸ (isPointLabel_none hL _ _).2 (apply_ite _ _ _ _).symm⟩

/-- A bordism without points has a ribbon diagram without strands. -/
theorem isRibbonDiagram_of_isEmpty (hL : D.IsCanonicalStructure θ' L)
    {S S' : DecoratedSurface D.CrossingObject} (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    {W : BordismB S.surface S'.surface} [IsEmpty W.carrier] (n : ℤ)
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    (t : BordismTriangulation W τ τ') :
    IsRibbonDiagram θ' L (DecoratedCobordism.plain hS hS' W n) t (fun _ => ⟨D.T, D.bimodule⟩)
      (D.discLabel t) (D.pointLabel t) := by
  have hv : IsEmpty (Fin t.toTriangulation.numVertices) :=
    isEmpty_vertices t.toTriangulation
  have he : ∀ d, IsEmpty (t.toTriangulation.Simplex d) := fun d =>
    ⟨fun s => isEmptyElim (t.toTriangulation.nonempty_of_mem s.1 s.2.1).choose⟩
  have := he 2
  have := he 3
  refine isRibbonDiagram_plain hL (R := CobordismGraph.withoutRibbons hS hS' W)
    (line := ⟨fun ρ => ρ.elim0, fun ρ => ρ.elim0⟩)
    (point := ⟨fun c => c.elim0, isEmptyElim, fun c => c.elim0, isEmptyElim⟩)
    (isEqualInCalculus_equivalence.refl _) ⟨t.toTriangulation.toHomeomorph, 1 / 8, ?_,
      fun F => isEmptyElim F, by norm_num, fun c => c.elim0, fun _ c => c.elim0,
      fun _ ρ => ρ.elim0⟩ (inferInstanceAs (IsEmpty (Fin 0))) fun c => c.elim0
  exact ⟨le_rfl, fun s hs => isEmptyElim (t.toTriangulation.nonempty_of_mem s hs).choose⟩

/-- If a bordism has a ribbon diagram without strands on a triangulation, then the foam of the datum
is one of its foams. -/
theorem isFoamification_plain {S S' : DecoratedSurface D.CrossingObject} (hS : S.marks = ∅)
    (hS' : S'.marks = ∅) {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    {M : DecoratedCobordism S S'} {t : BordismTriangulation M.toBordismB τ τ'}
    (h : IsRibbonDiagram θ' L M t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t))
    {Γ : CobordismGraph (S := surfaceWithDualPoints D S.toExtendedSurface τ)
      (S' := surfaceWithDualPoints D S'.toExtendedSurface τ') M.toBordismB}
    (hΓ : D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) Γ) :
    IsFoamification θ' L (G := plainSkeleton D hS τ) (G' := plainSkeleton D hS' τ') M t Γ :=
  ⟨_, _, _, h, hΓ⟩

end FurtherTheorems.GeneralisedOrbifolds

end
