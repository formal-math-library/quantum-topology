/-
Curves in exponential variables with several ramification points.
-/
import Canon.Lemmas.FurtherTheory.SpectralCurve.SquareCoordinate

/-!
# Coordinates at all ramification points

## Main results

* `FurtherTheory.SpectralCurve.exists_coordinates`: coordinates exist when the critical points of
  `m` are simple.
* `FurtherTheory.SpectralCurve.critical_exp_cubic`: the curve `u = s³ - 3 s` has two of them.
-/

noncomputable section

namespace FurtherTheory.SpectralCurve

open Filter TopologicalRecursion
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A function that is a coordinate at a point tells conjugate points apart. -/
theorem eventually_ne_neg {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hd : deriv g 0 ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ g (-z) := by
  obtain ⟨φ, -, -, -, hl, -⟩ := exists_localInverse hg hd
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  filter_upwards [nhdsWithin_le_nhds hl, nhdsWithin_le_nhds (hneg.eventually hl),
    self_mem_nhdsWithin] with z h1 h2 (hz : z ≠ 0) h3
  rw [← h3, h1] at h2
  exact hz (by linear_combination h2 / 2)

/-- **Coordinates at all ramification points** exist if the critical points of `m` are simple; a
function `ℓ` that is not critical at them differs at conjugate points. -/
theorem exists_coordinates {m ℓ : X → ℂ} (R : Finset X)
    (hR : ∀ p ∈ R, AnalyticAt ℂ (m ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧ m p ≠ 0 ∧
      deriv (m ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = 0 ∧
        deriv (deriv (m ∘ (chartAt ℂ p).symm)) (chartAt ℂ p p) ≠ 0)
    (hℓ : ∀ p ∈ R, AnalyticAt ℂ (ℓ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧
      deriv (ℓ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0) {k : ℂ} (hk : k ≠ 0) :
    ∃ ψ : R → ℂ → X, (∀ p, ψ p 0 = p) ∧ ∀ p, ContinuousAt (ψ p) 0 ∧
      AnalyticAt ℂ (chartAt ℂ p.1 ∘ ψ p) 0 ∧ deriv (chartAt ℂ p.1 ∘ ψ p) 0 ≠ 0 ∧
        (∀ᶠ z in 𝓝 0, m (ψ p z) = m p * Complex.exp (k * z ^ 2)) ∧ AnalyticAt ℂ (ℓ ∘ ψ p) 0 ∧
          ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℓ (ψ p z) ≠ ℓ (ψ p (-z)) := by
  have h : ∀ p : R, ∃ ψ : ℂ → X, ψ 0 = p ∧ ContinuousAt ψ 0 ∧ AnalyticAt ℂ (chartAt ℂ p.1 ∘ ψ) 0 ∧
      deriv (chartAt ℂ p.1 ∘ ψ) 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, m (ψ z) = m p * Complex.exp (k * z ^ 2) :=
    fun p => have hp := hR p p.2
      exists_squareCoordinate hk hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  choose ψ h0 hc ha hd hsq using h
  refine ⟨ψ, h0, fun p => ⟨hc p, ha p, hd p, hsq p, ?_⟩⟩
  obtain ⟨l1, l2⟩ := hℓ p p.2
  have hsrc : ∀ᶠ z in 𝓝 0, (ℓ ∘ ψ p) z =
      ((ℓ ∘ (chartAt ℂ p.1).symm) ∘ (chartAt ℂ p.1 ∘ ψ p)) z := by
    have : ∀ᶠ z in 𝓝 0, ψ p z ∈ (chartAt ℂ p.1).source :=
      (hc p).eventually_mem ((chartAt ℂ p.1).open_source.mem_nhds (by
        rw [h0]; exact mem_chart_source ℂ p.1))
    filter_upwards [this] with z hz
    simp only [Function.comp_apply]
    rw [(chartAt ℂ p.1).left_inv hz]
  have hb : (chartAt ℂ p.1 ∘ ψ p) 0 = chartAt ℂ p.1 p := by simp [h0]
  have hcomp : AnalyticAt ℂ ((ℓ ∘ (chartAt ℂ p.1).symm) ∘ (chartAt ℂ p.1 ∘ ψ p)) 0 :=
    AnalyticAt.comp (by rwa [hb]) (ha p)
  have han : AnalyticAt ℂ (ℓ ∘ ψ p) 0 := hcomp.congr (hsrc.mono fun _ h => h.symm)
  refine ⟨han, eventually_ne_neg (g := ℓ ∘ ψ p) han ?_⟩
  rw [Filter.EventuallyEq.deriv_eq hsrc, deriv_comp _ (by
    rw [hb]; exact l1.differentiableAt) (ha p).differentiableAt, hb]
  exact mul_ne_zero l2 (hd p)

/-- **Two ramification points**: for `m = exp (s³ - 3 s)` on the plane they are `1` and `-1`, both
simple. -/
theorem critical_exp_cubic (p : ℂ) :
    (p ∈ ({1, -1} : Finset ℂ) ↔ deriv (fun s : ℂ => Complex.exp (s ^ 3 - 3 * s)) p = 0) ∧
      (p ∈ ({1, -1} : Finset ℂ) →
        deriv (deriv fun s : ℂ => Complex.exp (s ^ 3 - 3 * s)) p ≠ 0) := by
  have hm : ∀ s : ℂ, HasDerivAt (fun s : ℂ => Complex.exp (s ^ 3 - 3 * s))
      (Complex.exp (s ^ 3 - 3 * s) * (3 * s ^ 2 - 3)) s := fun s => by
    simpa using ((hasDerivAt_pow 3 s).fun_sub ((hasDerivAt_id' s).const_mul 3)).cexp
  have hmem : p ∈ ({1, -1} : Finset ℂ) ↔ p ^ 2 = 1 := by simp [sq_eq_one_iff]
  rw [show deriv (fun s : ℂ => Complex.exp (s ^ 3 - 3 * s)) =
    fun s => Complex.exp (s ^ 3 - 3 * s) * (3 * s ^ 2 - 3) from funext fun s => (hm s).deriv, hmem]
  refine ⟨⟨fun h => by simp [h], fun h => ?_⟩, fun hp => ?_⟩
  · have := (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
    linear_combination this / 3
  · have h2 : HasDerivAt (fun s : ℂ => Complex.exp (s ^ 3 - 3 * s) * (3 * s ^ 2 - 3)) _ p :=
      (hm p).fun_mul ((((hasDerivAt_id' p).fun_pow 2).const_mul 3).sub_const 3)
    rw [h2.deriv, hp]
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    simp [Complex.exp_ne_zero, hp0]

end FurtherTheory.SpectralCurve
