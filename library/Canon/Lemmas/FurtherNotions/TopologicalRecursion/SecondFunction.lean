/-
The second function of a spectral curve of genus zero.
-/
import Canon.Lemmas.FurtherNotions.RecursionCoordinate
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Meromorphic

/-!
# The second function of a spectral curve

The recursion contains only the difference of `log Y` at two conjugate points.  A multiple of `log X`
may thus be added to it.

## Main results

* `FurtherNotions.TopologicalRecursion.GenusZeroCurve.form_eq_of_dy_eq`: the differentials of the curve
  with `log Y' = log Y + β log X`.
* `FurtherNotions.TopologicalRecursion.GenusZeroCurve.exists_inv`: the curve with the inverse of `Y`.
-/

noncomputable section

namespace FurtherNotions.TopologicalRecursion

open Filter _root_.TopologicalRecursion
open scoped Topology

variable {dx dy dy' : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- The recursion sees `dy` only near the ramification points. -/
theorem isGenusZeroInvariants_congr (h : IsGenusZeroInvariants dx dy R σ ω)
    (hdy : ∀ a ∈ R, dy' =ᶠ[𝓝 a] dy) : IsGenusZeroInvariants dx dy' R σ ω := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  refine ⟨⟨h1, fun a ha => ⟨(h2 a ha).1.congr (hdy a ha).symm, ?_⟩, h3⟩, h4, h5,
    fun g n hgn p hp => ?_⟩
  · rw [(hdy a ha).self_of_nhds]
    exact (h2 a ha).2
  obtain ⟨v, hv, hval⟩ := h6 g n hgn p hp
  refine ⟨v, fun a ha => (hv a ha).congr ?_, hval⟩
  have h7 := Recursion.eventually_valueDiff_comp (f := dy) (f' := dy') (b := a)
    (analyticAt_id (𝕜 := ℂ)) (h2 a ha).1 ((hdy a ha).mono fun z hz => by simp [hz])
  have h8 : Tendsto (fun z => (z, σ a z)) (𝓝 a) (𝓝 (a, a)) := by
    have := (h4 a ha).2.1.continuousAt.tendsto
    rw [(h4 a ha).1] at this
    exact tendsto_id.prodMk_nhds this
  filter_upwards [(h8.eventually h7).filter_mono nhdsWithin_le_nhds] with z hz
  simp only [kernel, id] at hz ⊢
  rw [hz]

/-- **The second function matters only up to powers of the first**: a curve with the same `X` and
`log Y' = log Y + β log X` has the same ramification points and the same stable differentials. -/
theorem GenusZeroCurve.form_eq_of_dy_eq {S S' : GenusZeroCurve} (hX : S'.X = S.X) (β : ℂ)
    (h : ∀ a, ∀ᶠ s in 𝓝[≠] a, S'.dy s = S.dy s + β * S.dx s) :
    S'.ramification = S.ramification ∧ ∀ g n, 2 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ,
      (∀ i, p i ∉ S.ramification) → S'.form g (n + 1) p = S.form g (n + 1) p := by
  have hdx : S'.dx = S.dx := by rw [S'.dx_eq, S.dx_eq, hX]
  have h1 := S'.isGenusZeroInvariants
  have h2 := S.isGenusZeroInvariants
  rw [hdx] at h1
  have hR : S'.ramification = S.ramification :=
    Finset.ext fun a => (h1.1.1 a).trans (h2.1.1 a).symm
  refine ⟨hR, fun g n hn p hp => ?_⟩
  rw [hR] at h1
  have h3 := h2.rescale one_ne_zero one_ne_zero β
  have hR' : S.ramification.map (Equiv.divRight₀ (1 : ℂ) one_ne_zero).toEmbedding =
      S.ramification := by
    ext a
    simp
  simp only [one_mul, one_pow, one_zpow, div_one, hR'] at h3
  have h4 : ∀ a ∈ S.ramification, S'.dy =ᶠ[𝓝 a] fun s => S.dy s + β * S.dx s := fun a ha => by
    have h5 := (h1.1.2.1 a ha).1
    have h6 : AnalyticAt ℂ (fun s => S.dy s + β * S.dx s) a := (h3.1.2.1 a ha).1
    exact (h5.frequently_eq_iff_eventually_eq h6).1 (h a).frequently
  exact h1.apply_eq (isGenusZeroInvariants_congr h3 h4)
    (fun a ha => (h1.2.1 a ha).eventually_eq (h2.2.1 a ha)) g n (by omega) p hp
    fun e => absurd e (by omega)

/-- The logarithmic derivative of the inverse of a function, at every point. -/
theorem logDeriv_inv_eq_neg (f : ℂ → ℂ) : logDeriv (fun s => (f s)⁻¹) = -logDeriv f := by
  funext s
  rw [Pi.neg_apply]
  by_cases hd : DifferentiableAt ℂ f s
  · simpa using logDeriv_fun_zpow hd (-1)
  · rw [logDeriv_eq_zero_of_not_differentiableAt f s hd, neg_zero]
    by_cases h0 : f s = 0
    · simp [logDeriv_apply, h0]
    · refine logDeriv_eq_zero_of_not_differentiableAt _ s fun h => hd ?_
      simpa using h.fun_inv (inv_ne_zero h0)

/-- **The curve with the inverse of `Y`**: the differentials in `n` points change by `(-1)^n`. -/
theorem GenusZeroCurve.exists_inv (S : GenusZeroCurve) :
    ∃ S' : GenusZeroCurve, S'.X = S.X ∧ S'.Y = (fun s => (S.Y s)⁻¹) ∧
      ∀ g n p, S'.form g n p = (-1) ^ n * S.form g n p := by
  have hR : S.ramification.map (Equiv.divRight₀ (1 : ℂ) one_ne_zero).toEmbedding =
      S.ramification := by
    ext a
    simp
  have hs (g m : ℕ) : (-1 : ℂ) ^ (2 - 2 * (g : ℤ) - m) = (-1) ^ m := by
    rw [zpow_sub₀ (by norm_num), Even.neg_one_zpow ⟨1 - g, by ring⟩, zpow_natCast, one_div,
      ← inv_pow, inv_neg, inv_one]
  have h := S.isGenusZeroInvariants.rescale one_ne_zero (neg_ne_zero.2 one_ne_zero) 0
  simp only [one_mul, one_pow, div_one, hR, zero_mul, add_zero, neg_mul, hs] at h
  have h1 := isMeromorphic_iff.1 S.isMeromorphic_Y
  exact ⟨⟨S.X, fun s => (S.Y s)⁻¹, S.dx, _, S.ramification, S.conj, _, S.isMeromorphic_X,
    isMeromorphic_iff.2 ⟨fun a => (h1.1 a).inv, h1.2.inv⟩, S.dx_eq,
    by rw [logDeriv_inv_eq_neg, ← S.dy_eq]; rfl, h⟩, rfl, rfl, fun g n p => rfl⟩

end FurtherNotions.TopologicalRecursion
