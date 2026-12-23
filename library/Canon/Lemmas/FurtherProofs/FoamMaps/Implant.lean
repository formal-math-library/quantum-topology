/-
Diffeomorphisms of the line times the 3-sphere given in one system of coordinates.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Diffeomorphisms in coordinates of the cylinder

The 3-sphere has coordinates of space and coordinates at infinity.  A diffeomorphism of space-time
with compact support acts in each of them on the line times the 3-sphere.

## Main result

* `FurtherProofs.FoamMaps.exists_diffeomorph_coordMap`
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.SphereModel Manifold
open GaugeAnalysis.WebAtlas (coordMap isLocalDiffeomorphAt_coordMap)

noncomputable section

namespace FurtherProofs.FoamMaps

attribute [local instance] fact_four

/-- **A diffeomorphism with compact support** acts on the line times the 3-sphere. -/
theorem exists_diffeomorph_coordMap (b : Bool) {O : Set SpaceTime} {Φ : ℝ → SpaceTime → SpaceTime}
    (hΦ : IsSupportedFamily O Φ) :
    ∃ Θ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace,
      (∀ q : SpaceTime, Θ (q.1, coordMap b q.2) = ((Φ 1 q).1, coordMap b (Φ 1 q).2)) ∧
        ∀ p : CylinderSpace, p.2 ∉ range (coordMap b) → Θ p = p := by
  let ψ (q : SpaceTime) : CylinderSpace := (q.1, coordMap b q.2)
  let g (p : CylinderSpace) : SpaceTime := (p.1, coords (standardSigns b) p.2)
  have hψ : ContMDiff 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ :=
    contDiff_fst.contMDiff.prodMk ((contMDiff_signedPoint _).comp contDiff_snd.contMDiff)
  have hr : range ψ = univ ×ˢ range (coordMap b) := ext fun p =>
    ⟨fun ⟨q, hq⟩ => ⟨trivial, q.2, congrArg Prod.snd hq⟩,
      fun ⟨_, x, hx⟩ => ⟨(p.1, x), Prod.ext rfl hx⟩⟩
  have hg (q) : g (ψ q) = q := Prod.ext rfl (coords_signedPoint _ _)
  have ho : IsOpen (range ψ) := hr ▸ isOpen_univ.prod
    (IsLocalDiffeomorph.isOpen_range (isLocalDiffeomorphAt_coordMap b))
  have hgs : ∀ x ∈ range ψ, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpaceTime) ∞ g x := by
    rintro _ ⟨q, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℝ, Four) 𝓘(ℝ, Space) ∞ (coords (standardSigns b)) (coordMap b q.2) :=
      ((contDiffOn_coords _).contDiffAt ((isOpen_half _).mem_nhds
        (signedPoint_mem_half _ q.2))).contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Four) ∞
        (fun p : CylinderSpace => (p.2 : Four)) (ψ q) :=
      (contMDiff_coe_sphere (n := 3)).contMDiffAt.comp (ψ q) contMDiffAt_snd
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Space) ∞
        (fun p : CylinderSpace => coords (standardSigns b) p.2) (ψ q) :=
      ContMDiffAt.comp (g := coords (standardSigns b)) (ψ q) h1 h2
    exact contMDiffAt_fst.prodMk_space h3
  obtain ⟨h1, -, ⟨Φ', h2, h3⟩, C, hC, -, h4⟩ := hΦ
  obtain ⟨Θ, -, h5⟩ := exists_diffeomorph_implant hψ ho hg hgs hC (h := fun p => Φ p.1 p.2) h1 h4
    fun s => ⟨Φ' s, h2.comp (contDiff_const.prodMk contDiff_id), fun q => (h3 s q).1,
      fun q => (h3 s q).2⟩
  refine ⟨Θ 1, fun q => (h5 1 (ψ q)).trans (implant_apply hg _ q), fun p hp =>
    (h5 1 p).trans (implant_of_notMem _ fun h => hp ?_)⟩
  rw [hr] at h
  exact h.2

end FurtherProofs.FoamMaps
