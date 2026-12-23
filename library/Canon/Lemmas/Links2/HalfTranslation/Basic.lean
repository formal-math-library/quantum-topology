/-
Natural charts and cone points of half-translation structures.
-/
import Canon.Published2.HalfTranslation.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Natural charts and cone points

## Main results

* `Published2.Links.HalfTranslation.disjoint_singular`: natural charts avoid the cone points.
-/

open Filter Set Complex
open Published2.HalfTranslation
open scoped Topology

namespace Published2.Links.HalfTranslation

variable {X : Type*} [TopologicalSpace X]

/-- Natural charts avoid the points with three or more prongs: near such a point the square of a
chart would take one value at three points. -/
theorem notMem_source_of_hasProngs {A : Set (OpenPartialHomeomorph X ℂ)} {q : X} {p : ℕ}
    (hp : 3 ≤ p) (hq : HasProngs A id q p) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ A) :
    q ∉ e.source := by
  intro hqe
  obtain ⟨h, hs, h0, hpr⟩ := hq
  obtain ⟨a, ha⟩ := hpr e he q hqe hs
  have hp0 : p ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp p hp0
  set ζ := Complex.exp (2 * Real.pi * I / p)
  have hg0 : h.symm 0 = q := by rw [← h0, h.left_inv hs]
  have ht : (0 : ℂ) ∈ h.target := h0 ▸ h.map_source hs
  have hev : ∀ᶠ v in 𝓝 (0 : ℂ), (e (h.symm v) - a) ^ 2 = v ^ p ∧ h.symm v ∈ e.source ∧
      v ∈ h.target := by
    have hc : Tendsto h.symm (𝓝 0) (𝓝 q) := by
      have := (h.continuousAt_symm ht).tendsto
      rwa [hg0] at this
    filter_upwards [hc.eventually ha, hc.eventually (e.open_source.mem_nhds hqe),
      h.open_target.mem_nhds ht] with v hv hve hvt
    exact ⟨by simpa [h.right_inv hvt] using hv, hve, hvt⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hr : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by simp [hε.ne']
  have hmem : ∀ k : ℕ, dist (ζ ^ k * ((ε / 2 : ℝ) : ℂ)) 0 < ε := fun k => by
    rw [dist_zero_right, norm_mul, norm_pow, hζ.norm'_eq_one hp0, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hval : ∀ k, (e (h.symm (ζ ^ k * ((ε / 2 : ℝ) : ℂ))) - a) ^ 2 = ((ε / 2 : ℝ) : ℂ) ^ p :=
    fun k => by
      rw [(hball (hmem k)).1, mul_pow, ← pow_mul, mul_comm k p, pow_mul, hζ.pow_eq_one, one_pow,
        one_mul]
  have hinj : ∀ i j, i < p → j < p → e (h.symm (ζ ^ i * ((ε / 2 : ℝ) : ℂ))) =
      e (h.symm (ζ ^ j * ((ε / 2 : ℝ) : ℂ))) → i = j := fun i j hi hj hij => by
    have h1 := e.injOn (hball (hmem i)).2.1 (hball (hmem j)).2.1 hij
    have h2 := h.symm.injOn (hball (hmem i)).2.2 (hball (hmem j)).2.2 h1
    exact hζ.pow_inj hi hj (mul_right_cancel₀ hr h2)
  have h01 := sq_eq_sq_iff_eq_or_eq_neg.1 ((hval 0).trans (hval 1).symm)
  have h02 := sq_eq_sq_iff_eq_or_eq_neg.1 ((hval 0).trans (hval 2).symm)
  rcases h01 with h01 | h01
  · exact absurd (hinj 0 1 (by omega) (by omega) (sub_left_inj.1 h01)) (by norm_num)
  rcases h02 with h02 | h02
  · exact absurd (hinj 0 2 (by omega) (by omega) (sub_left_inj.1 h02)) (by norm_num)
  exact absurd (hinj 1 2 (by omega) (by omega)
    (sub_left_inj.1 (neg_injective (h01.symm.trans h02)))) (by norm_num)

/-- Natural charts avoid the cone points. -/
theorem disjoint_singular (F : FlatStructure X) (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ F.charts) : Disjoint e.source F.singular :=
  disjoint_left.2 fun q hqe hq => by
    obtain ⟨p, hp, hpr⟩ := F.prongs q hq
    exact notMem_source_of_hasProngs hp hpr he hqe

end Published2.Links.HalfTranslation
