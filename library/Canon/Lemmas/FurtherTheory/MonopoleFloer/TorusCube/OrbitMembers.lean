/-
Members of classes of trajectories of constant data on the flat three-torus with given ends.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Crossing
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Turning
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge

/-!
# Members of classes of trajectories

The members of a class of trajectories of constant data that start at a given point are translates
in time, and the gauge transformation that carries a second point to their end is constant.

## Main results

* `TorusCube.mem_unparametrisedOrbit_crossPath_iff`: the trajectories along an edge of the cube.
* `TorusCube.mem_gaugeOrbit_turnPath_iff`: the trajectories between the eigenspaces.
-/

open scoped Manifold Quaternion Topology
open MonopoleFloer Manifold Manifold.FlatTorus SeibergWitten Filter
open FurtherProofs.MonopoleKnot

noncomputable section

namespace FurtherTheory.TorusCube

section Limits

variable {l : Filter ℝ} [l.NeBot] {m : ℝ → Fin 3 → ℝ} {r : ℝ → ℝ} {p : ℝ → ℍ[ℝ]} {m' : Fin 3 → ℝ}
  {r' : ℝ} {p₀ q : ℍ[ℝ]} {g : FlatTorus 3 → ℂ} (hp : Tendsto p l (𝓝 p₀))
include hp

/-- A gauge transformation of a path of constant data is constant if its limit consists of constant
data. -/
theorem exists_phase_of_tendsToPoint (h0 : p₀ ≠ 0)
    (h : TendsToPoint (torusFrame (d := 3)) l (fun t => (cubePoint (m t) (r t) (p t)).gauge
      (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g) (cubePoint m' r' q)) :
    ∃ z, g = (fun _ => z) ∧ q = p₀ * phase z := by
  have h1 (y : FlatTorus 3) : q = p₀ * phase (g y) := by
    refine tendsto_nhds_unique (h.2.2.tendsto y) ((hp.mul_const (phase (g y))).congr fun t => ?_)
    simp [BlownUp.gauge, gaugeField, spinorSMul, direction_torus, phase, unitI, cubePoint]
  exact ⟨g 0, funext fun y => phase_injective (mul_left_cancel₀ h0 ((h1 y).symm.trans (h1 0))),
    h1 0⟩

/-- A gauge transformation of constant data is constant if a path of constant data tends to the
image. -/
theorem exists_phase_of_tendsToPoint_gauge (h0 : q ≠ 0)
    (h : TendsToPoint (torusFrame (d := 3)) l (fun t => cubePoint (m t) (r t) (p t))
      ((cubePoint m' r' q).gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        g)) :
    ∃ z, g = (fun _ => z) ∧ p₀ = q * phase z := by
  have h1 (y : FlatTorus 3) : p₀ = q * phase (g y) := by
    refine (tendsto_nhds_unique hp (h.2.2.tendsto y)).trans ?_
    simp [BlownUp.gauge, gaugeField, spinorSMul, direction_torus, phase, unitI, cubePoint]
  exact ⟨g 0, funext fun y => phase_injective (mul_left_cancel₀ h0 ((h1 y).symm.trans (h1 0))),
    h1 0⟩

end Limits

variable {m : Fin 3 → ℝ} {k : Fin 3} {p q x y : ℍ[ℝ]} {z : ℂ} (hz : ‖z‖ = 1)
  {γ : ℝ → BlownUp (FlatTorus 3)} {g : FlatTorus 3 → ℂ}
include hz

/-- **The translates of the path along an edge** are the members of its class with the given
ends. -/
theorem mem_unparametrisedOrbit_crossPath_iff (hp : p ≠ 0) (hpq : p = q * phase z) :
    (γ ∈ unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (crossPath m k p) ∧ g ∈ gaugeGroup (FlatTorus 3) ∧
      TendsToPoint (torusFrame (d := 3)) atBot γ (cubePoint (Function.update m k (-1)) 0 p) ∧
      TendsToPoint (torusFrame (d := 3)) atTop γ ((cubePoint (Function.update m k 1) 0 q).gauge
        (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g)) ↔
      (∃ τ, γ = fun t => crossPath m k p (t + τ)) ∧ g = fun _ => z := by
  have hq : q ≠ 0 := fun h => hp (by rw [hpq, h, zero_mul])
  constructor
  · rintro ⟨⟨τ, g₀, -, rfl⟩, -, h0, h1⟩
    obtain ⟨z₀, rfl, hz₀⟩ := exists_phase_of_tendsToPoint (p := fun _ => p) tendsto_const_nhds hp h0
    have h2 : (fun t => (crossPath m k p (t + τ)).gauge (e := torusFrame (d := 3))
        isLocalFrameOn_torus (torusFrame 0) fun _ => z₀) = fun t => crossPath m k p (t + τ) :=
      funext fun t => (gauge_cubePoint _ _ _ _).trans (by rw [← hz₀]; rfl)
    rw [h2] at h1
    obtain ⟨z₁, rfl, hz₁⟩ :=
      exists_phase_of_tendsToPoint_gauge (p := fun _ => p) tendsto_const_nhds hq h1
    exact ⟨⟨τ, h2⟩, funext fun _ => phase_injective (mul_left_cancel₀ hq (hz₁.symm.trans hpq))⟩
  · rintro ⟨⟨τ, rfl⟩, rfl⟩
    have h1 := tendsto_crossForm.1.comp (tendsto_atBot_add_const_right _ τ tendsto_id)
    have h2 := tendsto_crossForm.2.comp (tendsto_atTop_add_const_right _ τ tendsto_id)
    refine ⟨⟨τ, fun _ => 1, const_mem_gaugeGroup norm_one, funext fun t => ?_⟩,
      const_mem_gaugeGroup hz,
      tendsToPoint_cubePoint (tendsto_update m k h1) tendsto_const_nhds tendsto_const_nhds, ?_⟩
    · refine .trans ?_ (gauge_cubePoint _ _ _ _).symm
      simp [crossPath, phase]
    · rw [gauge_cubePoint, ← hpq]
      exact tendsToPoint_cubePoint (tendsto_update m k h2) tendsto_const_nhds tendsto_const_nhds

/-- **The path between the eigenspaces** is the only member of its class with the given ends. -/
theorem mem_gaugeOrbit_turnPath_iff (hx : x ≠ 0) (hy : y ≠ 0) (hyq : y = q * phase z) :
    (γ ∈ gaugeOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (turnPath m x y) ∧ g ∈ gaugeGroup (FlatTorus 3) ∧
      TendsToPoint (torusFrame (d := 3)) atBot γ (cubePoint m 0 x) ∧
      TendsToPoint (torusFrame (d := 3)) atTop γ ((cubePoint m 0 q).gauge
        (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g)) ↔
      γ = turnPath m x y ∧ g = fun _ => z := by
  have hq : q ≠ 0 := fun h => hy (by rw [hyq, h, zero_mul])
  have h3 := tendsto_turnSpinor (x := x) (y := y) (τ := 0) 0
  simp only [add_zero] at h3
  constructor
  · rintro ⟨⟨g₀, -, rfl⟩, -, h0, h1⟩
    obtain ⟨z₀, rfl, hz₀⟩ := exists_phase_of_tendsToPoint h3.1.1 hx h0
    have hz0 : phase z₀ = 1 := mul_left_cancel₀ hx (by rw [← hz₀, mul_one])
    have h2 : (fun t => (turnPath m x y t).gauge (e := torusFrame (d := 3))
        isLocalFrameOn_torus (torusFrame 0) fun _ => z₀) = turnPath m x y :=
      funext fun t => (gauge_cubePoint _ _ _ _).trans (by rw [hz0, mul_one]; rfl)
    rw [h2] at h1
    obtain ⟨z₁, rfl, hz₁⟩ := exists_phase_of_tendsToPoint_gauge h3.2.1 hq h1
    exact ⟨h2, funext fun _ => phase_injective (mul_left_cancel₀ hq (hz₁.symm.trans hyq))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨fun _ => 1, const_mem_gaugeGroup norm_one, funext fun t => ?_⟩,
      const_mem_gaugeGroup hz,
      tendsToPoint_cubePoint tendsto_const_nhds tendsto_const_nhds h3.1.1, ?_⟩
    · refine .trans ?_ (gauge_cubePoint _ _ _ _).symm
      simp [turnPath, phase]
    · rw [gauge_cubePoint, ← hyq]
      exact tendsToPoint_cubePoint tendsto_const_nhds tendsto_const_nhds h3.2.1

end FurtherTheory.TorusCube
