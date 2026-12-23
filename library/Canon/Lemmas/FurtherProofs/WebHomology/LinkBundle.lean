/-
The orbifold and the bundle of a link with a Hopf link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Twisted
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBifold
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# The bundle of a link with a Hopf link

Let two complex functions have as zeros a link `L` and a Hopf link in a ball off `L`.  They have an
orbifold, and over it a bundle with a flat connection.  The bundle is twisted along `L`, and on the
ball it is that of the Hopf link.

## Main results

* `FurtherProofs.WebHomology.isMarked_of_isHopfBy`: on the ball the bundle is that of the Hopf
  link.
* `FurtherProofs.WebHomology.IsHopfBall.exists_isFlatBy`: the orbifold and the bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonWeb (hopfLink)

/-- On the ball the bundle is that of the Hopf link, if the functions are near those of this
link. -/
theorem isMarked_of_isHopfBy {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [OrbifoldSpace (𝓡 3) N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
    {φ : OpenPartialHomeomorph N Space} (hφ : closedBall 0 1 ⊆ φ.target) {ψ : N → ℂ × ℂ}
    (hψ : IsHopfMap (𝓡 3) ψ) {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : F.IsHopfBy ψ U)
    (hn : IsNearHopf φ fun x => ψ x) : IsMarked F φ := by
  have h0 : (0 : Space) ∈ φ.target := hφ (mem_closedBall_self zero_le_one)
  have : Nonempty (unitPart φ) := ⟨⟨φ.symm 0, φ.map_target h0, by
    rw [mem_preimage, φ.right_inv h0]
    exact mem_ball_self one_pos⟩⟩
  exact ⟨fun x => ψ x, hψ.comp (Manifold.isLocalDiffeomorph_subtype_val _), hn, _,
    hF.comp (j := (unitPart φ).openPartialHomeomorphSubtypeCoe this) (V := fun _ => .refl ℝ _)
      (fun _ _ _ => rfl) (F.toMetricBundle.isIdentification_onPart fun _ _ => rfl).isCovered rfl⟩

/-- **The bundle of a link** with a Hopf link in a ball. -/
theorem IsHopfBall.exists_isFlatBy {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {L : Set N}
    {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o L φ) {ψ : N → ℂ × ℂ}
    (hψ : IsHopfMap (𝓡 3) ψ) (hn : IsNearHopf φ fun x => ψ x)
    (h1 : ∀ x, (ψ x).1 = 0 ↔ x ∈ L ∪ φ.symm '' {v | (hopfFunctions v).1 = 0})
    (h2 : ∀ x, (ψ x).2 = 0 ↔ x ∈ φ.symm '' {v | (hopfFunctions v).2 = 0}) :
    ∃ _ : OrbifoldSpace (𝓡 3) N, IsHopfSpace (𝓡 3) ψ ∧ IsLocallyDouble (𝓡 3) N ∧
      IsInvolutive (𝓡 3) N ∧ IsBifold (L ∪ φ.symm '' hopfLink 1) ∅ ∧
      ∃ (T : MetricFrame (𝓡 3) N 3) (F : QuaternionBundle T) (U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
        T.IsOver o ∧ F.IsHopfBy ψ U ∧ F.IsFlatBy ψ U ∧ (∀ x ∈ L, F.toMetricBundle.IsTwistedAt x) ∧
          IsMarked F φ := by
  obtain ⟨_, hX, hX2, hX', T, F, U, hT, hF, hF'⟩ := hψ.exists_isFlatBy o (n := 3) (by simp)
    three_pos
  have h3 : L ∪ φ.symm '' hopfLink 1 = {x | (ψ x).1 = 0 ∨ (ψ x).2 = 0} := by
    rw [show hopfLink 1 = {v | (hopfFunctions v).1 = 0} ∪ {v | (hopfFunctions v).2 = 0} from
      ext fun v => mem_hopfLink_iff, image_union, ← union_assoc]
    exact ext fun x => (or_congr (h1 x) (h2 x)).symm
  exact ⟨_, hX, hX2, (hX' inferInstance).2, h3 ▸ hX.isBifold hψ, T, F, U, hT, hF, hF',
    fun x hx => hF.isTwistedAt hψ hX (.inl ((h1 x).2 (.inl hx))),
    isMarked_of_isHopfBy hφ.closedBall_subset hψ hF hn⟩

end FurtherProofs.WebHomology
