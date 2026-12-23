/-
The signed count of an irreducible trajectory on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Dimension
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.PathSign
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Phases
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.OrbitMembers
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Orientations
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.PhaseSigns

/-!
# The count of an irreducible trajectory

One rigid trajectory leads from each unstable class of `radialCube (offset θ) (coupling θ)` with the
spinor `p`, `i p i = -p`, to the irreducible class above it.  So its signed count is a sign.

## Main results

* `RadialCube.isUnit_integralRigid`: **the count** is a sign for all orientations.
* `RadialCube.exists_isUnit_integralRigid`: the classes, the orientations and the trajectory exist.
-/

open scoped Manifold Quaternion
open MonopoleFloer Manifold Manifold.FlatTorus SeibergWitten Filter
open AdditionalLemmas (hasFewestUnknowns_of_m_eq_zero)
open Supplements (OrientsTrajectory)
open FurtherProofs.MonopoleKnot (const_mem_gaugeGroup)
open FurtherTheory.TorusCube hiding exists_phase_of_isRepresentedBy isFraming_gaugePath

noncomputable section

namespace FurtherTheory.RadialCube

variable {θ : ℝ} {m : Fin 3 → ℝ} {p q : ℍ[ℝ]} {z : ℂ} {γ : ℝ → BlownUp (FlatTorus 3)}
  {g : FlatTorus 3 → ℂ}

/-- The translates of the path are the members of its class with the given ends. -/
private theorem mem_unparametrisedOrbit_radialPath_iff (hθ : 0 < θ) (hz : ‖z‖ = 1) (hp : p ≠ 0)
    (hpq : p = q * phase z) :
    (γ ∈ unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (radialPath θ m p) ∧ g ∈ gaugeGroup (FlatTorus 3) ∧
      TendsToPoint (torusFrame (d := 3)) atBot γ (cubePoint m 0 p) ∧
      TendsToPoint (torusFrame (d := 3)) atTop γ ((cubePoint m (finalRadius θ) q).gauge
        (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g)) ↔
      (∃ τ, γ = fun t => radialPath θ m p (t + τ)) ∧ g = fun _ => z := by
  have hq : q ≠ 0 := fun h => hp (by rw [hpq, h, zero_mul])
  constructor
  · rintro ⟨⟨τ, g₀, -, rfl⟩, -, h0, h1⟩
    obtain ⟨z₀, rfl, hz₀⟩ := exists_phase_of_tendsToPoint (p := fun _ => p) tendsto_const_nhds hp h0
    have h2 : (fun t => (radialPath θ m p (t + τ)).gauge (e := torusFrame (d := 3))
        isLocalFrameOn_torus (torusFrame 0) fun _ => z₀) = fun t => radialPath θ m p (t + τ) :=
      funext fun t => (gauge_cubePoint _ _ _ _).trans (by rw [← hz₀]; rfl)
    rw [h2] at h1
    obtain ⟨z₁, rfl, hz₁⟩ :=
      exists_phase_of_tendsToPoint_gauge (p := fun _ => p) tendsto_const_nhds hq h1
    exact ⟨⟨τ, h2⟩, funext fun _ => phase_injective (mul_left_cancel₀ hq (hz₁.symm.trans hpq))⟩
  · rintro ⟨⟨τ, rfl⟩, rfl⟩
    obtain ⟨h0, h1⟩ := tendsto_radius hθ
    refine ⟨⟨τ, fun _ => 1, const_mem_gaugeGroup norm_one, funext fun t => ?_⟩,
      const_mem_gaugeGroup hz, tendsToPoint_cubePoint tendsto_const_nhds
        (h0.comp (tendsto_atBot_add_const_right _ τ tendsto_id)) tendsto_const_nhds, ?_⟩
    · refine .trans ?_ (gauge_cubePoint _ _ _ _).symm
      simp [radialPath, phase]
    · rw [gauge_cubePoint, ← hpq]
      exact tendsToPoint_cubePoint tendsto_const_nhds
        (h1.comp (tendsto_atTop_add_const_right _ τ tendsto_id)) tendsto_const_nhds

/-- Phases do not change the class. -/
theorem isRepresentedBy_mul_phase {β κ r : ℝ}
    {a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)} (hz : ‖z‖ = 1)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m r p)) :
    a.IsRepresentedBy _ _ _ (cubePoint m r (p * phase z)) := by
  obtain ⟨hc, rfl⟩ := ha
  obtain ⟨m', r', s, p', hm, hr, hp, hs, h0, h⟩ := isCriticalPoint_radialCube_iff.1 hc
  obtain rfl : m = m' := congrFun (congrArg BlownUp.form h) 0
  obtain rfl : r = r' := congrArg BlownUp.radius h
  obtain rfl : p = p' := congrFun (congrArg BlownUp.spinor h) 0
  have hc' := isCriticalPoint_radialCube_iff.2 ⟨m, r, s, p * phase z, hm, hr, by
    rw [norm_mul, hp, norm_phase, hz, one_mul], by rw [unitI_mul_mul_phase, hs, smul_mul_assoc], h0,
      rfl⟩
  exact ⟨hc', (Quot.sound ⟨_, const_mem_gaugeGroup hz, (gauge_cubePoint m r p z).symm⟩).symm⟩

variable (hθ : 0 < θ) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = -p)
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))}
  (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
include hθ hp hs ha

/-- **The count of the irreducible trajectory** is a sign. -/
theorem isUnit_integralRigid (h1 : θ ≤ 1 / 64) (hm : ∀ k, m k ^ 2 = 1)
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m (finalRadius θ) p))
    (d : OrientationData isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ))) : IsUnit (integralRigid d a b) := by
  obtain ⟨ra, fa⟩ := d.isOrientation a
  obtain ⟨rb, fb⟩ := d.isOrientation b
  obtain ⟨m₀, r₀, _, p₀, -, -, hp₀, -, -, e₀⟩ := isCriticalPoint_radialCube_iff.1 ra.choose
  obtain ⟨m₁, r₁, _, p₁, -, -, hp₁, -, -, e₁⟩ := isCriticalPoint_radialCube_iff.1 rb.choose
  rw [e₀] at ra fa
  rw [e₁] at rb fb
  obtain ⟨rfl, rfl, z, hz, rfl⟩ := exists_phase_of_isRepresentedBy hp ha ra
  obtain ⟨rfl, rfl, w, hw, rfl⟩ := exists_phase_of_isRepresentedBy hp hb rb
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
  have hzw : ‖w⁻¹ * z‖ = 1 := by rw [norm_mul, norm_inv, hw, hz, inv_one, one_mul]
  have hpq : p * phase z = p * phase w * phase (w⁻¹ * z) := by
    rw [mul_assoc, phase_mul_phase, mul_inv_cancel_left₀ hw0]
  have hs' (z : ℂ) : unitI * (p * phase z) * unitI = -(p * phase z) := by
    rw [unitI_mul_mul_phase, hs, neg_mul]
  have fb' := isFraming_gaugePath (finalRadius_pos hθ).le hp₁
    ((hs' w).trans (neg_one_smul ℝ _).symm) hzw fb
  rw [← hpq] at fb'
  obtain ⟨ε, hε⟩ := exists_forall_isGluingSign hθ h1 hm hp₀ (hs' z) fa fb'
  have hb0 := isRigidBorder_radialPath hθ hp₀ (hs' z) h1 hm
  have h0 := hε 0 (b := cubeBorder ![] (fun _ => p * phase z) ![(0, p * phase z)])
  simp only [add_zero] at h0
  replace h0 := h0 hb0 rfl
  have hp0 : p * phase z ≠ 0 := norm_ne_zero_iff.1 (hp₀ ▸ one_ne_zero)
  have h2 := (mem_unstableClasses_and_notMem_stableClasses hθ hp hs ha).2
  rw [integralRigid, if_neg fun h => h2 h.1,
    rigidTrajectories_eq hθ hm hp₀ (hs' z) (by linarith) ra (isRepresentedBy_mul_phase hz hb),
    signedCount_singleton (ε := ε) fun σ => ⟨?_, fun hσ => ?_⟩]
  · exact ((h0 ε).2 rfl).1
  · rintro ⟨γ, hγ, g, hg, h3, h4, b', ⟨hb', h5⟩, h6⟩
    rw [e₀] at h3
    rw [e₁] at h4
    obtain ⟨⟨τ, rfl⟩, rfl⟩ :=
      (mem_unparametrisedOrbit_radialPath_iff hθ hzw hp0 hpq).1 ⟨hγ, hg, h3, h4⟩
    exact (hε τ hb' h5 σ).1
      ((h6.1.isTrajectorySign_iff (hasFewestUnknowns_of_m_eq_zero hb'.1 h5)).1 h6)
  · obtain ⟨h3, h4, h5, h6⟩ := (mem_unparametrisedOrbit_radialPath_iff (m := m₁)
      (γ := radialPath θ m₁ (p * phase z)) hθ hzw hp0 hpq).2 ⟨⟨0, by simp⟩, rfl⟩
    have h7 := h6
    rw [gauge_cubePoint, ← hpq] at h7
    rw [← e₀] at h5
    rw [← e₁] at h6
    have rb' := isRepresentedBy_mul_phase hz hb
    exact ⟨_, h3, _, h4, h5, h6, _, ⟨hb0, rfl⟩,
      (OrientsTrajectory.isTrajectorySign_iff ⟨contMDiff_torusFrame 0, torusFrame_ne_zero 0,
        ⟨a, b, isTrajectory_radialPath hθ hp₀ (hs' z) hm ra rb'⟩, hb0.1,
        ⟨_, (d.isRepresentedBy a).choose, h5, (d.isOrientation a).2⟩, _, rb'.choose, h7, fb'⟩
      (hasFewestUnknowns_of_m_eq_zero hb0.1 rfl)).2 ((h0 σ).2 hσ)⟩

omit hp hs ha in
/-- **An irreducible trajectory that counts**: there are orientations, and for all of them the count
from some unstable class to some irreducible one is a sign. -/
theorem exists_isUnit_integralRigid (h1 : θ ≤ 1 / 64) :
    Nonempty (OrientationData isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ))) ∧
    ∃ a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)),
    ∃ b ∈ irreducibleClasses isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)),
      ∀ d : OrientationData isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)), IsUnit (integralRigid d a b) := by
  have hs : unitI * 1 * unitI = -(1 : ℍ[ℝ]) := by rw [mul_one, unitI_mul_unitI]
  have hs' := hs.trans (neg_one_smul ℝ (1 : ℍ[ℝ])).symm
  have hc (r : ℝ) (hr : 0 ≤ r) (h : (-1 + offset θ + coupling θ * r ^ 2) * r = 0) :=
    isCriticalPoint_radialCube_iff.2
      ⟨1, r, -1, 1, fun _ => one_pow 2, hr, norm_one, hs', h, rfl⟩
  have h0 := hc 0 le_rfl (mul_zero _)
  have h2 := hc (finalRadius θ) (finalRadius_pos hθ).le (by
    rw [coupling_mul_finalRadius_sq hθ, offset]
    ring)
  obtain ⟨c, f, h⟩ := exists_isRepresentedBy_and_isFraming hθ h1
  exact ⟨⟨contMDiff_torusFrame 0, torusFrame_ne_zero 0, c, fun a => (h a).1,
      fun a => .ofFraming (h a).2⟩, Quot.mk _ ⟨_, h0⟩,
    (mem_unstableClasses_and_notMem_stableClasses hθ norm_one hs ⟨h0, rfl⟩).1, Quot.mk _ ⟨_, h2⟩,
    (mem_irreducibleClasses_and_notMem_unstableClasses hθ norm_one ⟨h2, rfl⟩).1,
    isUnit_integralRigid hθ norm_one hs ⟨h0, rfl⟩ h1 (fun _ => one_pow 2) ⟨h2, rfl⟩⟩

end FurtherTheory.RadialCube
