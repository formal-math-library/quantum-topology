/-
Sobolev's inequality for framed four-manifolds that have a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductShift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Ends

/-!
# Sobolev's inequality in the presence of a product end

On a product end one can translate in the time direction. Using these translations, we see that
Sobolev's inequality holds on the manifold as a whole.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_isSobolevPiece_univ`: the entire manifold is a
  piece on which Sobolev's inequality holds, with some constant.
-/

open scoped NNReal ContDiff Manifold
open Set Manifold Module

noncomputable section

namespace FurtherProofs
namespace PropertyP

-- the model space of the four-manifold
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {B : Type*} [TopologicalSpace B] {K : ModelWithCorners ℝ V B}

-- the four-manifold
variable {X : Type*} [TopologicalSpace X] [ChartedSpace B X] [IsManifold K ∞ X]
variable [MeasurableSpace X] [BorelSpace X] [BoundarylessManifold K X]
variable [T2Space X] [SigmaCompactSpace X]

-- the cross-section of the end
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {D : Type*} [TopologicalSpace D] {L : ModelWithCorners ℝ W D}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y]

-- the group, the frames, the height function and the chart of the end
variable {Q : Type*} [Group Q] [MulAction Q Y] [MulAction Q X]
variable {b : Fin 3 → (y : Y) → TangentSpace L y}
variable {a : Fin 4 → (x : X) → TangentSpace K x}
variable {t : X → ℝ} {A : Y → Matrix (Fin 4) (Fin 4) ℝ}
variable {φ : OpenPartialHomeomorph (ℝ × Y) X}

/-- **Sobolev's inequality for a manifold with a product end**: it holds on the whole manifold,
with some constant `c`. -/
theorem IsProductEnd.exists_isSobolevPiece_univ
    (hend : IsProductEnd Q b a t A φ) (hexh : IsExhaustion a t)
    (hframe : IsLocalFrameOn K V ∞ a univ) : ∃ c : ℝ≥0, IsSobolevPiece K a univ c := by
  obtain hX | ⟨⟨o⟩⟩ := isEmpty_or_nonempty X
  · -- an empty manifold carries no nonzero integrals
    refine ⟨0, fun w _ _ _ => ?_⟩
    simp
  -- counting the frame at `o` gives the dimension
  have hfour : finrank ℝ V = 4 := by
    have hcount := finrank_eq_card_basis (hframe.toBasisAt (mem_univ o))
    exact hcount.trans (Fintype.card_fin 4)
  -- move the end back by one unit of time
  obtain ⟨ψ, hψ, hdom, hact⟩ := hend.exists_translation (-1)
  refine hexh.exists_isSobolevPiece_univ hfour hframe hψ fun x hx => ?_
  have ht : 0 < t x := by linarith
  obtain ⟨y, hy⟩ := hend.exists_eq ht
  have himage : ψ x = φ (t x + -1, y) := by
    calc
      ψ x = ψ (φ (t x, y)) := by rw [hy]
      _ = φ (t x + -1, y) := hact (t x, y) (by linarith) (by linarith)
  constructor
  · exact (hdom x).2 ⟨by linarith, by linarith⟩
  · rw [himage, hend.height _ (by linarith)]
    rfl

end PropertyP
end FurtherProofs
