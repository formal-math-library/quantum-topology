import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.Supplements.TheorySpaces.EquivariantInvariance

/-!
# The right square of (8.9)

The homotopy pullback (8.9) of Freed–Hopkins, for any span: a theory with reflection structure and a
positive theory come from one point of it exactly when they have the same Hermitian theory, up to
homotopy.

## Main results

* `HigherCat.hoPullback.exists_vertex_iff`: the points over a pair of points.
* `FurtherNotions.TheorySpaces.exists_spanTheories_vertex_iff`: the same for the theories of a span.
* `FurtherNotions.TheorySpaces.spanTheories_obj_reflectionLift`: the span of the first map of (8.1).
-/

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite HigherCat GSpectrum Supplements

noncomputable section

/-- **The points of a homotopy fibre product over a pair of points** exist exactly when the two
images lie in one component. -/
theorem HigherCat.hoPullback.exists_vertex_iff {X Y Z : SSet.{u}} [SSet.KanComplex Z] (f : X ⟶ Z)
    (g : Y ⟶ Z) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (∃ p : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g).app _ p = x ∧
        (hoPullback.snd f g).app _ p = y) ↔
      SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (g.app _ y) := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge (f.app _ ((hoPullback.fst f g).app _ p))
      (g.app _ ((hoPullback.snd f g).app _ p))).1
        ⟨SSet.const p ≫ hoPullback.path f g, by
          rw [Category.assoc, ← hoPullback.condition₀, SSet.const_comp]
          rfl, by
          rw [Category.assoc, ← hoPullback.condition₁, SSet.const_comp]
          rfl⟩
    exact SSet.π₀.sound e
  · intro h
    obtain ⟨c, h₀, h₁⟩ :=
      (pathSpace.exists_hom_iff_nonempty_edge _ _).2 (nonempty_edge_of_π₀_mk_eq Z h)
    let p := hoPullback.mk (SSet.const x) (SSet.const y) c (by rw [SSet.const_comp, h₀])
      (by rw [SSet.const_comp, h₁])
    refine ⟨SSet.yonedaEquiv p, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]

namespace FurtherNotions.TheorySpaces

/-- **The right square of (8.9).**  A theory with reflection structure and a positive theory are the
two parts of a point of the homotopy pullback exactly when they restrict to the same Hermitian
theory, up to homotopy. -/
theorem exists_spanTheories_vertex_iff (A : SequentialSpectrum.{0})
    (D : PositivitySpan signLoopFunctor)
    (r : (equivariantMaps (deltaTwistFunctor.obj D.bulk) (barStarTwist A)) _⦋0⦌)
    (p : (positiveTheories D.positive.loop A) _⦋0⦌) :
    (∃ x : ((spanTheories A).obj (op D)).left _⦋0⦌,
        ((spanTheories A).obj (op D)).hom.app _ x = (r, p)) ↔
      SSet.π₀.mk ((equivariantMaps.map (deltaTwistFunctor.map D.incl) (familyEval A)).app _ r) =
        SSet.π₀.mk ((positiveMaps.toFamily D.positive.loop A ≫ equivariantMaps.map
          (deltaTwistFunctor.map D.proj ≫ deltaEval D.positive) (𝟙 _)).app _ p) :=
  (exists_congr fun _ => Prod.ext_iff).trans (hoPullback.exists_vertex_iff _ _ r p)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

/-- For the first map of (8.1) the homotopy pullback is the space of reflection positive theories,
over the theories with reflection structure. -/
theorem spanTheories_obj_reflectionLift (T : S.Stabilization) :
    ((spanTheories (theoryTarget m andersonDual)).obj (op (T.reflectionLift.span 0))).hom ≫
      fst _ _ = reflectionPositiveTheories.toReflection T :=
  lift_fst _ _

end FurtherNotions.TheorySpaces
