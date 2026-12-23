/-
Balls with strands move glued systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Stage
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Copies
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Pattern

/-!
# Balls with strands move glued systems

In a glued system one side of a pattern can be replaced by the other. When the balls of the pattern
have strands, the pairs stay.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.HasPairs`: glued systems with given pairs and free faces.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasMove_of_isStrandBall`: the move of the pattern.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)
  (G : Set ((Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')))
  (F : Set (stdSimplex ℝ (Fin 3) → V.carrier))

omit [IsAlgClosed k] in
/-- A ball with strands has a picture. -/
theorem IsStrandBall.nonempty_picture {hθ : TensorCat.IsRibbon θ}
    {hθ' : TensorCat.IsRibbon (orbifoldTwist D)} {E P : Finset (Fin 5)} {σ : Bool}
    {Q : PatternBall σ P} (hQ : IsStrandBall hθ hθ' E Q) :
    Nonempty (Q.ball.Picture D.CrossingObject) := by
  obtain ⟨-, -, -, -, ⟨DA, -⟩, -⟩ := hQ P (Or.inl rfl) (fun _ _ => 𝟙_ D.CrossingObject)
    (fun _ => Arrow.mk (𝟙 (𝟙_ D.CrossingObject ⊗ 𝟙_ D.CrossingObject)))
    ⟨fun _ _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  exact ⟨DA⟩

/-- The glued oriented systems with the pairs `G` and the free faces `F`. -/
def HasPairs (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) : Prop :=
  T.IsOriented V.orientation ∧ T.IsGlued ∧ strandPairs Z Z' n T = G ∧ freeFaces T = F

include hr hr' in
/-- **A pattern whose balls have strands moves glued systems** and keeps their pairs. -/
theorem hasMove_of_isStrandBall {P : Finset (Fin 5)} (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card)
    {i₀ : Bool}
    (hball : ∀ σ, ∃ Q : PatternBall σ P, IsStrandBall hθ.1.2 hθ'.1.2 (sideSet P i₀) Q) :
    HasMove (HasPairs (V := V) Z Z' n G F) P := by
  rintro T old hpat ⟨hor, hglue, hG, hF⟩
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨σ, hσ⟩ := hpat.exists_sign hne
  obtain ⟨Q, hQ⟩ := hball σ
  obtain ⟨DA⟩ := hQ.nonempty_picture
  obtain ⟨T', new, outside, _, m, R, hR, hrep, -, hor', hglue', hF'⟩ :=
    exists_copies DA hne (Finset.card_pos.1 (by omega)) hpat hor hglue hσ
  have hR₀ : R.system false = T := hR false
  have hR₁ : R.system true = T' := hR true
  have key := strandPairs_copies hθ hr hθ' hr' Z Z' (n := n) hP hPc hQ R
    (fun i => by rw [hR]; cases i; exacts [hor, hor'])
    fun i => by rw [hR]; cases i; exacts [hglue, hglue']
  rw [hR₀, hR₁] at key
  exact ⟨T', new, outside, hrep.exchange, hor', hglue', key.trans hG, hF'.trans hF⟩

end FurtherTheorems.GeneralisedOrbifolds

end
