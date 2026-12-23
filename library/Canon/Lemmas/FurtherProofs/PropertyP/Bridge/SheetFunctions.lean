/-
Functions of two sheets of holes which are joined or cross.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PassHole

/-!
# Functions of two sheets

Two sheets of holes along the fibres of two maps to the circle are joined, or they cross at
different times.  Their functions depend smoothly on the time, on the maps and on the parameter of
the change.  Away from the crossing they are products.

## Main results

* `FurtherProofs.PropertyP.contMDiff_joinHole`, `FurtherProofs.PropertyP.contMDiff_passHole`
* `FurtherProofs.PropertyP.eq_mul_of_pairBump_eq_zero`: the functions away from the crossing.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {θ s η : ℝ} {z w : ℂ}

theorem contDiff_fibreHole : ContDiff ℝ ∞ fun p : ℂ × ℂ => fibreHole p.1 p.2 := by
  unfold fibreHole
  fun_prop

theorem fibreHole_conj : fibreHole s (conj z) = conj (fibreHole s z) := by simp [fibreHole]

theorem pairBump_conj : pairBump s (conj z) w = pairBump s z w := by simp [pairBump, tanSq]

theorem pairBump_le_one : pairBump s z w ≤ 1 := by
  unfold pairBump
  split_ifs
  exacts [Real.smoothTransition.le_one _, zero_le_one]

theorem joinHole_neg_one : joinHole θ s (-1) w = 2 * fibreHole s w := by
  rw [joinHole, fibreHole]
  ring

/-- Sheets which are joined everywhere are the hole of the product. -/
theorem joinHole_one : joinHole 1 s z w = 2 * fibreHole s (-(z * w)) := by
  rw [joinHole, fibreHole, fibreHole, fibreHole]
  push_cast
  ring

theorem passHole_neg_one : passHole η θ s (-1) w = 2 * fibreHole s w := by
  have h : pairBump s (-1) w = 0 := by simp [pairBump]
  simp only [passHole, h, fibreHole]
  push_cast
  ring

/-- **Away from the crossing** the sheets are not changed. -/
theorem eq_mul_of_pairBump_eq_zero (h : pairBump s z w = 0) :
    passHole η 0 s z w = fibreHole s z * fibreHole s w ∧
      joinHole 0 s z w = fibreHole s z * fibreHole s w ∧
      joinHole 0 s (conj z) w = conj (fibreHole s z) * fibreHole s w := by
  simp [passHole, joinHole, pairBump_conj, h, ← fibreHole_conj]

/-- Sheets which cross at different times are not far from their time. -/
theorem abs_le_of_passHole_eq_zero (hη : η = 1 ∨ η = -1) (hθ : θ ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ = 1)
    (hw : ‖w‖ = 1) (h : passHole η θ s z w = 0) : |s| ≤ 1 / 10 := by
  have h0 := pairBump_nonneg s z w
  have h1 : pairBump s z w ≤ 1 := pairBump_le_one
  have h2 : 0 ≤ (1 - θ) * pairBump s z w := mul_nonneg (sub_nonneg.2 hθ.2) h0
  have h3 : (1 - θ) * pairBump s z w ≤ 1 - θ := mul_le_of_le_one_right (sub_nonneg.2 hθ.2) h1
  rw [abs_le]
  rcases mul_eq_zero.1 h with h | h
  · have h4 := ((fibreHole_eq_zero_iff hz).1 h).1
    rcases hη with rfl | rfl <;> constructor <;> linarith [hθ.1, hθ.2]
  · have h4 := ((fibreHole_eq_zero_iff hw).1 h).1
    rcases hη with rfl | rfl <;> constructor <;> linarith [hθ.1, hθ.2]

section Smooth

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E B : N → ℂ}

/-- A function of a parameter, of the time and of two maps to the circle. -/
private theorem contMDiff_of_contDiffAt {Φ : ℝ → ℝ → ℂ → ℂ → ℂ}
    (hΦ : ∀ {θ s z w}, ‖z‖ = 1 → ‖w‖ = 1 →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => Φ p.1 p.2.1 p.2.2.1 p.2.2.2) (θ, s, z, w))
    (hE : IsCircleMap E) (hB : IsCircleMap B) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × N) =>
      Φ q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2) := fun q => by
  have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ × ℝ × ℂ × ℂ) ∞
      (fun q : ℝ × (ℝ × N) => (q.1, q.2.1 - 1 / 2, E q.2.2, B q.2.2)) q :=
    contMDiffAt_fst.prodMk_space (((contMDiff_fst.comp contMDiff_snd).sub
      contMDiff_const).contMDiffAt.prodMk_space ((hE.contMDiff.comp (contMDiff_snd.comp
        contMDiff_snd)).contMDiffAt.prodMk_space (hB.contMDiff.comp (contMDiff_snd.comp
          contMDiff_snd)).contMDiffAt))
  exact (hΦ (hE.norm_eq_one _) (hB.norm_eq_one _)).contMDiffAt.comp q h1

theorem contMDiff_joinHole (hE : IsCircleMap E) (hB : IsCircleMap B) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × N) =>
      joinHole q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2) := by
  refine contMDiff_of_contDiffAt (Φ := joinHole) (fun {θ s z w} hz hw => ?_) hE hB
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => pairBump p.2.1 p.2.2.1 p.2.2.2)
      (θ, s, z, w) := (contDiffAt_pairBump hz hw).comp (θ, s, z, w) contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => (1 - p.1) * (pairBump p.2.1 p.2.2.1 p.2.2.2 /
      200) + p.1 * (1 - p.2.1 ^ 2)) (θ, s, z, w) := by fun_prop
  have h3 := Complex.ofRealCLM.contDiff.contDiffAt.comp (θ, s, z, w) h2
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => (p.2.1 : ℂ)) (θ, s, z, w) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (θ, s, z, w) (by fun_prop)
  exact ((contDiff_fibreHole.contDiffAt.comp (θ, s, z, w) (h4.prodMk (by fun_prop))).mul
    (contDiff_fibreHole.contDiffAt.comp (θ, s, z, w) (h4.prodMk (by fun_prop)))).add
      (h3.mul (by fun_prop))

theorem contMDiff_passHole (hE : IsCircleMap E) (hB : IsCircleMap B) (η : ℝ) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × N) =>
      passHole η q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2) := by
  refine contMDiff_of_contDiffAt (Φ := passHole η) (fun {θ s z w} hz hw => ?_) hE hB
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => pairBump p.2.1 p.2.2.1 p.2.2.2)
      (θ, s, z, w) := (contDiffAt_pairBump hz hw).comp (θ, s, z, w) contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => p.2.1 + η * ((1 - p.1) *
      pairBump p.2.1 p.2.2.1 p.2.2.2 + p.1) / 10) (θ, s, z, w) := by fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℂ => p.2.1 - η * ((1 - p.1) *
      pairBump p.2.1 p.2.2.1 p.2.2.2) / 10) (θ, s, z, w) := by fun_prop
  have h4 := Complex.ofRealCLM.contDiff.contDiffAt.comp (θ, s, z, w) h2
  have h5 := Complex.ofRealCLM.contDiff.contDiffAt.comp (θ, s, z, w) h3
  exact (contDiff_fibreHole.contDiffAt.comp (θ, s, z, w) (h4.prodMk (by fun_prop))).mul
    (contDiff_fibreHole.contDiffAt.comp (θ, s, z, w) (h5.prodMk (by fun_prop)))

end Smooth

end FurtherProofs.PropertyP
