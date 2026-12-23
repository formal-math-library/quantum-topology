/-
Data on a foam whose bifolds agree near the ends.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamPunctured
import Canon.Lemmas.FurtherProofs.FoamMaps.Carried
import Canon.Lemmas.FurtherProofs.FoamMaps.FoamCobordism

/-!
# Data with the same bifold near the ends

The bifold of a foam is unique off the tetrahedral points.  So data whose bifolds agree near the two
ends of the foam may be changed, with the same map of chains, such that the bifolds agree off the
tetrahedral points.

## Main result

* `FurtherProofs.FoamMaps.exists_isIsoAt`
-/

open scoped Manifold ContDiff
open Set Filter InstantonWeb FoamBifolds

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}

/-- **Data with isomorphic bifolds near the ends** have isomorphic bifolds off the tetrahedral
points, up to a change which keeps the map of chains. -/
theorem exists_isIsoAt (hρ : IsBallPath F a.radius b.radius ρ) {X Y : FoamCobordism F a b ρ}
    (hX : X.IsGood) (hY : Y.IsGood) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p : CylinderSpace, p.1 < δ ∨ 1 - δ < p.1 → X.atlas.IsIsoAt Y.atlas id p) :
    ∃ Z : FoamCobordism F a b ρ, Z.IsGood ∧ Z.chainMap = X.chainMap ∧
      ∀ p ∉ toCylinder '' F.tetrahedralPoints, Z.atlas.IsIsoAt Y.atlas id p := by
  obtain ⟨Θ, h1, h2⟩ := exists_isFoamMap_punctured hρ hX.isFoamMetric.1 hY.isFoamMetric.1 hδ h
  have h3 (q) (hq : q ∈ F.tetrahedralPoints) := (h2 (toCylinder q)).1 (mem_image_of_mem _ hq)
  obtain ⟨Z, i1, i2, i3, i4⟩ := exists_carried X h1.fixed h1.smooth h1.mem_iff h1.mem_tube_iff
    h1.mem_band_iff
  have h4 (p) (hp : p ∉ toCylinder '' F.tetrahedralPoints) : Z.atlas.IsIsoAt Y.atlas id p := by
    obtain ⟨p, rfl⟩ := Θ.surjective p
    have h5 := ((i2 p).symm (k := Θ.symm) (.of_forall Θ.symm_apply_apply)).isIsoAt.trans (g := Θ)
      (by rw [Θ.symm_apply_apply]; exact (h2 p).2 fun h => hp (((h2 p).1 h).symm ▸ h))
    exact h5.congr (.of_forall fun q => (Θ.apply_symm_apply q).symm)
  have hid p := (Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace ∞).isLocalDiffeomorph p
  refine ⟨Z, ⟨i1 hX.convex, ⟨fun p hp hp' => ?_, fun q hq => ?_⟩, i3 1 hX.isGoodUpTo⟩, i4, h4⟩
  · exact ((h4 p hp').symm (g := id) (.of_forall fun _ => rfl)).isConicalAt (hid p) hp
      (hY.isFoamMetric.1 p hp hp')
  · obtain ⟨ψ, h5, h6⟩ := hX.isFoamMetric.2 q hq
    exact ⟨Θ ∘ ψ, by rw [Function.comp_apply, h5, h3 q hq], h6.trans (h5 ▸ i2 _)⟩

end FurtherProofs.FoamMaps
