/-
Discs of pairs on trajectories at the transverse zeros of a function.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Discs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Transverse

/-!
# Discs at transverse zeros

At a transverse zero of a function with complex values, in a moduli space of dimension at most two,
the pairs on trajectories form a disc, up to gauge, on which the zero is simple.  The derivative of
another function on the disc determines its derivative on all decaying solutions.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsZeroDisc`: the properties of the disc.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTransverse.exists_isZeroDisc`: the disc.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The family `Z` is a disc of pairs on trajectories around the pair of `z` at time zero, where the
function `s` has a simple zero.  It contains the nearby pairs, up to gauge, and derivatives on it
determine those on all decaying solutions. -/
structure IsZeroDisc (D : SliceDatum) (s : MonopoleFloer.Field D.Slice → ℂ)
    (x y : MonopoleFloer.Field D.Slice) (z : ℝ → MonopoleFloer.Field D.Slice)
    (Z : (Fin 2 → ℝ) → MonopoleFloer.Field D.Slice) : Prop where
  isSmoothFamily : IsSmoothFamily Z
  spinor_ne_zero v : (Z v).2 ≠ 0
  apply_zero : Z 0 = z 0
  injective_fderiv : Function.Injective (fderiv ℝ (fun v => s (Z v)) 0)
  exists_fderiv_ne_zero v : v ≠ 0 → ∃ F, D.IsEquivariantFunction (fun _ => 1) F ∧
    fderiv ℝ (fun v => F (Z v)) 0 v ≠ 0
  deriv_eq {n : MonopoleFloer.Field D.Slice → ℂ} :
    (∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
      ContDiff ℝ ∞ fun t => n (z t)) →
    (∀ g ∈ gaugeGroup D.Slice, n (gaugeField D.isLocalFrameOn D.field g (z 0)) = 0) →
    fderiv ℝ (fun v => n (Z v)) 0 = fderiv ℝ (fun v => s (Z v)) 0 →
    ∀ h, DecaysBetween D.isLocalFrameOn D.field x y h →
      pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 →
        deriv (fun r : ℝ => n (z 0 + r • h 0)) 0 = deriv (fun r : ℝ => s (z 0 + r • h 0)) 0
  eventually_eq {c : ℕ → MonopoleFloer.Field D.Slice} : (∀ n, D.IsOnTrajectory 2 (c n)) →
    (∀ F, D.IsEquivariantFunction (fun _ => 1) F →
      Tendsto (fun n => F (c n)) atTop (𝓝 (F (z 0)))) →
    ∀ U ∈ 𝓝 0, ∀ᶠ n in atTop, ∃ v ∈ U, ∃ g ∈ gaugeGroup D.Slice,
      gaugeField D.isLocalFrameOn D.field g (c n) = Z v

/-- **The disc at a transverse zero.** -/
theorem IsTransverse.exists_isZeroDisc {D : SliceDatum} (hD : D.IsRegular)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hm : D.flow x y ≤ 2)
    {s : MonopoleFloer.Field D.Slice → ℂ}
    (hs : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
      (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => s (z t))
    (h0 : ∀ g ∈ gaugeGroup D.Slice, s (gaugeField D.isLocalFrameOn D.field g (z 0)) = 0)
    (ht : D.IsTransverse s x y z) : ∃ Z, D.IsZeroDisc s x y z Z := by
  have hx0 := isSmoothField_slice hz.smooth 0
  have hs0 := hz.spinor_ne_zero D.contMDiff_field D.field_ne_zero D.isTame hx.spinor_ne_zero 0
  have h2 := ht.finrank_le hD hx hy hz hs h0
  rw [Complex.finrank_real_complex] at h2
  have h3 : D.flow x y = 2 := le_antisymm hm h2
  obtain ⟨k, Z, hk, hZ, hZ0, hZz, hZd, hZs⟩ := hD.exists_disc hx hy hz
  rw [h3] at hk hZs
  obtain rfl : k = 2 := by exact_mod_cast hk
  have hfd {n : MonopoleFloer.Field D.Slice → ℂ}
      (hn : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
        (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => n (z t)) (v : Fin 2 → ℝ) :
      fderiv ℝ (fun v => n (Z v)) 0 v =
        deriv (fun r : ℝ => n (z 0 + r • timeDeriv 1 (fun r : ℝ => Z (r • v)) 0)) 0 :=
    (fderiv_comp_of_ne_zero hn hx0 hs0 hZ hZz).2 v
  have hinj : Function.Injective (fderiv ℝ (fun v => s (Z v)) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => ?_
    obtain ⟨h, hh, hh0, h1, h4⟩ := hZd v hv0
    rw [hfd hs, ← h1] at hv
    obtain ⟨φ, hφ, h5⟩ := ht.eq_orbitDirection hD hx hy hz hs h0 (by simp [h3]) hh hh0 hv
    obtain ⟨t, ht'⟩ := h4 φ hφ
    exact ht' (h5 t)
  refine ⟨Z, hZ, hZ0, hZz, hinj, fun v hv => ?_, fun {n} hn hn0 hd h hh hh0 => ?_, @hZs⟩
  · obtain ⟨h, hh, hh0, h1, h4⟩ := hZd v hv
    have h5 := exists_deriv_ne_zero hx0 (isSmoothField_slice hh.1 0) hs0 fun φ hφ h5 => hv <|
      hinj <| by
        rw [hfd hs, ← h1, h5, deriv_orbitDirection_of_forall hs hx0 hs0 h0 hφ, map_zero]
    obtain ⟨F, hF, h6⟩ := h5
    refine ⟨F, hF, ?_⟩
    rwa [hfd fun hz _ => hF.contDiff hz, ← h1]
  · -- the derivatives of the two functions together
    have h4 := hD.exists_linearMap_deriv hx hy hz (f := fun c => (n c, s c))
      (fun hz hz0 => (hn hz).prodMk (hs hz hz0)) fun g hg => Prod.ext (hn0 g hg) (h0 g hg)
    obtain ⟨k, hk, L, hL⟩ := h4
    obtain rfl : k = 2 := by exact_mod_cast hk.trans h3
    have hL' {h} (hh : DecaysBetween D.isLocalFrameOn D.field x y h)
        (hh0 : pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0) :
        ∃ a, deriv (fun r : ℝ => n (z 0 + r • h 0)) 0 = (L a).1 ∧
          deriv (fun r : ℝ => s (z 0 + r • h 0)) 0 = (L a).2 := by
      obtain ⟨a, ha, -⟩ := hL h hh hh0
      have hh' := isSmoothField_slice hh.1 0
      have h5 := (differentiableAt_of_ne_zero (fun hz _ => hn hz) hx0 hs0 hh').hasDerivAt.prodMk
        (differentiableAt_of_ne_zero hs hx0 hs0 hh').hasDerivAt
      rw [h5.deriv] at ha
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    have hr : finrank ℝ (Fin 2 → ℝ) = finrank ℝ ℂ := by simp
    have h5 : Function.Injective fun a => (L a).2 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
        (f := LinearMap.snd ℝ ℂ ℂ ∘ₗ L.toLinearMap)).2 fun c => by
          obtain ⟨h, hh, hh0, rfl⟩ := ht c
          obtain ⟨a, -, ha⟩ := hL' hh hh0
          exact ⟨a, ha.symm⟩
    have h6 (a) : (L a).1 = (L a).2 := by
      obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
        (f := (fderiv ℝ (fun v => s (Z v)) 0).toLinearMap)).1 hinj (L a).2
      rcases eq_or_ne v 0 with rfl | hv0
      · have h6 : a = 0 := h5 (by simpa using hv.symm)
        simp [h6]
      · obtain ⟨h, hh, hh0, h1, -⟩ := hZd v hv0
        obtain ⟨b, hb, hb'⟩ := hL' hh hh0
        have h6 := congrArg (· v) hd
        simp only [hfd fun hz _ => hn hz, hfd hs, ← h1] at h6
        have h7 : deriv (fun r : ℝ => s (z 0 + r • h 0)) 0 = (L a).2 := by
          rw [← hv, h1]
          exact (hfd hs v).symm
        obtain rfl : b = a := h5 (hb'.symm.trans h7)
        exact hb.symm.trans (h6.trans hb')
    obtain ⟨a, ha, ha'⟩ := hL' hh hh0
    exact ha.trans ((h6 a).trans ha'.symm)

end FurtherProofs.MonopoleKnot.SliceDatum
