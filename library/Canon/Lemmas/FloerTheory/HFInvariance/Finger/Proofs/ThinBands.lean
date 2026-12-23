/-
Bands at a tangency thinned off finitely many further points.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Arc
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.SURG.BandScale

/-!
# Thinned bands

Bands are thinned by scaling their height, so that they avoid finitely many further points off
their cores.  A tangency in the bands is one in the thinned bands, and the graphs of the small
waves of either are those of the other, by scaling the height of the waves.

## Main results

* `FloerTheory.Finger.exists_thin_bands`: the thinned bands at a tangency.
-/

open Set Function Filter Topology Manifold FloerAnalysis FloerAnalysis.Isotopy
open FarFloer.Signs (IsTangencyAt)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Finger

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}
  [Finite n] {K : Set S} {G : n → ℝ × ℝ → S} {A : ℝ} {α : m → ℝ → S} {i₀ : n} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

/-- **Thinned bands.**  Bands with a tangency can be thinned by a factor `τ` so that they avoid
also a closed set off the cores, keep the tangency, and have the waves of height `v` as those of
height `τ v` of the old ones. -/
theorem exists_thin_bands (hG : IsBandFamily K G)
    (W : IsTangencyAt G (fun _ u => A * Real.sin u) α i₀ u₀ q ρ) {P : Set S} (hP : IsClosed P)
    (hcore : ∀ i u, G i (u, 0) ∉ P) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ (G' : n → ℝ × ℝ → S) (q' : ℝ → ℝ),
      IsBandFamily (K ∪ P) G' ∧ IsTangencyAt G' (fun _ u => A * Real.sin u) α i₀ u₀ q' ρ ∧
      (∀ i u y, G' i (u, y) = G i (u, τ * y)) ∧
      ∀ v : ℝ × ℝ, bandCurve G' v = bandCurve G (τ • v) := by
  choose σ hσ hσP using fun i => HS.exists_pos_forall_notMem (hG.isBand i) hP (hcore i)
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ i, τ ≤ σ i :=
    ((show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and
      (eventually_all.2 fun i => nhdsWithin_le_nhds (eventually_le_nhds (hσ i)))).exists
  set G' : n → ℝ × ℝ → S := fun i p => G i (p.1, τ * p.2) with hG'
  have hlt : ∀ {y : ℝ}, |y| < 1 → |τ * y| < τ := fun {y} hy => by
    rw [abs_mul, abs_of_pos hτ.1]
    exact mul_lt_of_lt_one_right hτ.1 hy
  have hlt1 : ∀ {y : ℝ}, |y| < 1 → |τ * y| < 1 := fun hy => (hlt hy).trans_le hτ.2
  have hρ : 0 < ρ := W.radius_pos
  refine ⟨τ, hτ, G', fun u => q u / τ,
    ⟨fun i => Surgery.isBand_scale (hG.isBand i) hτ.1 hτ.2,
      fun i j p p' hp hp' h => hG.eq_of_apply_eq i j _ _ (hlt1 hp) (hlt1 hp') h,
      fun i p hp h => h.elim (hG.notMem i _ (hlt1 hp))
        (hσP i _ _ ((hlt hp).trans_le (hτσ i)))⟩,
    ⟨W.twoCrossing, fun i j s u hu => by simpa [hG'] using W.ne_of_eq_zero i j s u hu,
      fun i j s u he hne => ?_, hρ, W.radius_lt, ?_, ?_, ?_, ?_, ?_⟩,
    fun i u y => rfl, fun v => funext fun i => ?_⟩
  · have := W.transverse i j s u (by simpa [hG'] using he) (by simpa [hG'] using hne)
    simpa [hG'] using this
  · exact W.contDiffOn.div_const τ
  · simp [W.apply_eq_zero]
  · simp [W.deriv_eq_zero]
  · have : deriv (fun u => deriv (fun v => q v / τ) u) u₀ = deriv (deriv q) u₀ / τ := by
      simp
    rw [show deriv (deriv fun u => q u / τ) = deriv (fun u => deriv (fun v => q v / τ) u) from rfl,
      this, div_mul_eq_mul_div]
    exact div_pos W.birth hτ.1
  · intro u y hu hy
    rw [show G' i₀ (u, y) = G i₀ (u, τ * y) from rfl,
      W.square u (τ * y) hu ?_, eq_div_iff hτ.1.ne', mul_comm y τ]
    rw [abs_mul, abs_of_pos hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg y) hτ.2).trans hy
  · refine congrArg Manifold.circleDescent (funext fun u => ?_)
    show G i (u, τ * wave v u) = G i (u, wave (τ • v) u)
    refine congrArg (fun y => G i (u, y)) ?_
    simp [wave]
    ring

end FloerTheory.Finger

end
