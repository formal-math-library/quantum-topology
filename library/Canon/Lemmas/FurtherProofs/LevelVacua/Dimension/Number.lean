/-
The number of vacua of a simple Lie algebra on a closed surface.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Vacua
import Canon.Lemmas.FurtherProofs.LevelVacua.ModularMatrix
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionLabel

/-!
# The number of vacua

Let the spaces of a modular functor be the covariantly constant vacua of level `K`, and let a
matrix diagonalise its fusion matrices, with the duality of labels for its square, which satisfies
with the twists the relation of the modular group.  Then the vacua of a compact Riemann surface with
one point of weight zero are as many as the Verlinde number says.

## Main results

* `LevelVacua.finrank_conformalBlocks_eq_number`: the number of vacua.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {C : CartanDatum D.index} [Fintype D.Label] [DecidableEq D.Label]
  {V : BordismB.ModularFunctor D.Label}

/-- **The number of vacua** of a compact Riemann surface with one point of weight zero, from a
matrix that diagonalises the fusion matrices and twists. -/
theorem finrank_conformalBlocks_eq_number (hC : C.IsSimple)
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark)
    (e : SectionIdentification V) {T : Matrix D.Label D.Label ℂ} (hdet : IsUnit T.det)
    {l : D.Label → D.Label → ℂ}
    (hT : ∀ a, (fusionMatrix V a).map (Nat.cast : ℕ → ℂ) * T = T * Matrix.diagonal (l a))
    (hTT : ∀ x z, z ≠ LabelSet.dual x → (T * T) z x = 0) {θ : D.Label → ℂ} (hθ : ∀ x, ‖θ x‖ = 1)
    {c : ℂ} (hST : ∀ x y, θ x * (T * Matrix.diagonal θ * T) x y * θ y = c * T x y)
    (hG : ‖∑ x, θ x * (Verlinde.projectorTrace C D.level fun i => (x.1 i : ℤ) : ℂ)‖ ^ 2 =
      Verlinde.projectorTrace C D.level 0)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [ConnectedSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0) (P : InsertionData S Unit) :
    (finrank ℂ (conformalBlocks P fun _ => D.rep LabelSet.one) : ℂ) =
      Verlinde.number C D.level g := by
  obtain ⟨E, hE⟩ := LevelData.exists_labelEquiv hC hcm
  have hE' : ∀ x, (E x).1 = fun i => (x.1 i : ℤ) := fun x => funext (hE x)
  rw [(finrank_conformalBlocks_one e hS P).2]
  refine FurtherProofs.LevelVacua.natCast_pow_apply_eq_number hC E LabelSet.dual_dual
    (fusionMatrix_one_apply V) (fusionMatrix_apply_one V) (fun A hA' => ?_) hdet hT hTT hθ hST ?_ g
  · obtain ⟨a, ha⟩ := LevelData.exists_finrank_fusionForms_eq hC hA hcm hA'
    exact ⟨a, fun x y => by rw [fusionMatrix_eq_finrank_fusionForms e, ha x y _ _ (hE x) (hE y)]⟩
  · simp only [hE']
    exact hG

end LevelVacua
