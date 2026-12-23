import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Surface.HomeoDehnTwist

/-!
# The inverse of a Dehn twist is a left-handed twist

* `FurtherProofs.DInvariant.Surface.IsDehnTwist.isLeftDehnTwist`.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- The inverse of a Dehn twist is, as a class of homeomorphisms, a left-handed twist. -/
theorem IsDehnTwist.isLeftDehnTwist {o : Manifold.Orientation (𝓡 2) S} {c : Set S}
    {τ : Surface.Mod o (∅ : Set S)} (h : IsDehnTwist o ∅ c τ) :
    IsLeftDehnTwist o c (toHomeoMod o τ⁻¹) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective τ
  refine ⟨1, ⟨_, diffeoGroup_le_homeoGroup ∅ (f⁻¹).2⟩, f⁻¹, c, rfl, ?_, image_id c, ?_⟩
  · rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv]
  · rw [← QuotientGroup.mk_inv, toHomeoMod_mk, one_mul, inv_one, mul_one]

end FurtherProofs.DInvariant.Surface
