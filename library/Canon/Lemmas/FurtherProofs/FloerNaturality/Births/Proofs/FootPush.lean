/-
Pushes of a new point of a capped surface.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandPush
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface

/-!
# Pushing a new point of a capped surface

The second new point of a capped surface is pushed round a loop off the base point and off the first
new point. The arc of a dual circle that ends there is dragged along the loop.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.offFoot`: the surface without the points at rest;
* `FurtherProofs.FloerNaturality.Cut.IsFootPush`: a diffeomorphism pushes the second new point
  along a loop.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_isFootPush`: the twist along one side of a band and
  back along the other pushes a point of the core once round the core.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Canon
open scoped Manifold ContDiff unitInterval
open Homeomorph (fixing)
open Surface.DehnLickorish (isAnnularBand_parallel exists_isotopy_core)

namespace FurtherProofs.FloerNaturality

/-- A twist is the identity near the points off the middle strip of its band. -/
theorem eventually_twist_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    (n : ℤ) {x : M} (hx : x ∉ b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :
    ∀ᶠ y in 𝓝 x, Band.twist b n y = y := by
  filter_upwards [(Band.isClosed_image_strip hb).isOpen_compl.mem_nhds hx] with y hy
  by_cases hyr : y ∈ range b
  · obtain ⟨q, rfl⟩ := hyr
    exact Band.twist_apply_of_notMem_Icc hb n fun hq => hy ⟨q, ⟨trivial, hq⟩, rfl⟩
  · exact Band.twist_of_notMem hyr n

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The capped surface without the basepoint and the first new point. -/
def Cut.offFoot (K : Cut F) : Opens K.base :=
  ⟨{y | y ≠ K.base.point ∧ y ≠ K.cap.disc₁ 0}, isOpen_ne.inter isOpen_ne⟩

/-- **A push of the second new point.** The map is the identity near the two new points, and some
isotopy to it from the identity moves the second new point along the loop, up to homotopy off the
basepoint and the first new point, which are at rest. -/
structure Cut.IsFootPush (K : Cut F) (γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0))
    (h : Diffeo K.base K.base) : Prop where
  /-- The map is the identity near the new points. -/
  eventually_eq : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y
  /-- The isotopy moves the second new point along the loop. -/
  exists_isotopy : ∃ (G : I → K.base ≃ₜ K.base)
    (τ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)) (H : τ.Homotopy γ),
      (Continuous fun p : I × K.base => G p.1 p.2) ∧
        (∀ t, G t ∈ fixing (K.offFoot : Set K.base)ᶜ) ∧ G 0 = 1 ∧ (∀ y, G 1 y = h y) ∧
          (∀ t, τ t = G t (K.cap.disc₂ 0)) ∧ ∀ z, H z ∈ K.offFoot

/-- **Pushing a new point round the core of a band.** The inverse twist along the upper half of the
band followed by the twist along the lower half pushes the second new point once round the core. -/
theorem Cut.exists_isFootPush {b : ℝ × ℝ → K.base} (hb : IsAnnularBand (𝓡 2) b)
    {γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)} (hγ : ∀ t : I, γ t = b (t, 0))
    (hbU : range b ⊆ K.offFoot) :
    ∃ h : Diffeo K.base K.base, K.IsFootPush γ h ∧ ∀ y,
      h y = Band.twist (fun q => b (q.1, q.2 - 1)) 1
        (Band.twist (fun q => b (q.1, q.2 + 1)) (-1) y) := by
  have hw : K.base.point ∉ range b := fun h => (hbU h).1 rfl
  have h₁ : K.cap.disc₁ 0 ∉ range b := fun h => (hbU h).2 rfl
  obtain ⟨G, hG, hG0, hGb, hGc, hG1⟩ := exists_isotopy_core hb
  have hr : ∀ c : ℝ, range (b ∘ Prod.map id fun s => s + c) ⊆ range b :=
    fun c => range_comp_subset_range _ _
  have hstrip : ∀ {c : ℝ}, c = 1 ∨ c = -1 →
      b (0, 0) ∉ (b ∘ Prod.map id fun s => s + c) '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    rintro c hc ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩
    have h2 : s + c = 0 := (hb.injective_mod _ _ hus).1
    rcases hc with rfl | rfl
    · linarith [hs.1]
    · linarith [hs.2]
  let T : ∀ c : ℝ, ℤ → K.base ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.base := fun c n =>
    ⟨(Band.twistHomeomorph (isAnnularBand_parallel hb c) n).toEquiv,
      Band.contMDiff_twist (isAnnularBand_parallel hb c) n,
      Band.contMDiff_twist (isAnnularBand_parallel hb c) (-n)⟩
  have hT : ∀ (c : ℝ) n x, x ∉ range b → T c n x = x := fun c n x hx =>
    Band.twist_of_notMem (fun h => hx (hr c h)) n
  let t : ∀ c : ℝ, ℤ → Diffeo K.base K.base := fun c n =>
    ⟨T c n, Band.isOrientationPreserving_twist _ (isAnnularBand_parallel hb c) n, hT c n _ hw⟩
  have hG1' : ∀ y, G 1 y = (t 1 (-1)).trans (t (-1) 1) y := fun y =>
    congrArg (fun f : K.base ≃ₜ K.base => f y) hG1
  have hγ0 : b (0, 0) = K.cap.disc₂ 0 := (hγ 0).symm.trans γ.source
  refine ⟨(t 1 (-1)).trans (t (-1) 1), ⟨?_, G, γ, .refl γ, hG, ?_, hG0, hG1', fun s => ?_, ?_⟩,
    fun y => ?_⟩
  · have key : ∀ z, (∀ c : ℝ, c = 1 ∨ c = -1 →
        z ∉ (b ∘ Prod.map id fun s => s + c) '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) →
          ∀ᶠ y in 𝓝 z, (t 1 (-1)).trans (t (-1) 1) y = y := fun z hz => by
      filter_upwards [eventually_twist_eq (isAnnularBand_parallel hb 1) (-1) (hz 1 (.inl rfl)),
        eventually_twist_eq (isAnnularBand_parallel hb (-1)) 1 (hz (-1) (.inr rfl))] with y h2 h3
      exact (congrArg (t (-1) 1) h2).trans h3
    rintro z (rfl | rfl)
    · exact key _ fun c _ hz => h₁ (hr c (image_subset_range _ _ hz))
    · exact key _ fun c hc => hγ0 ▸ hstrip hc
  · exact fun s z hz => hGb s z fun h => hz (hbU h)
  · rw [hγ, ← hγ0, hGc, zero_add]
  · exact fun z => hbU ⟨_, (hγ z.2).symm⟩
  · rfl

end FurtherProofs.FloerNaturality

end
