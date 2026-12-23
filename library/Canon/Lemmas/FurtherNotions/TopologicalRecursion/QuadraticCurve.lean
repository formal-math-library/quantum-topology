/-
The spectral curve `X = s (2 - s)`, `Y = s`.
-/
import Canon.Lemmas.FurtherTheory.SpectralCurve.GenusOne
import Canon.Lemmas.FurtherNotions.RecursionAiry
import Canon.Lemmas.FurtherNotions.RecursionConjugate
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Infinity

/-!
# The curve `X = s (2 - s)`, `Y = s`

For `x = log X` and `y = log Y` the only ramification point is `s = 1`, and `s` and `2 - s` are
conjugate.

## Main results

* `FurtherNotions.QuadraticCurve.exists_invariants`: the invariants exist.
* `FurtherNotions.QuadraticCurve.apply_one_one`, `FurtherNotions.QuadraticCurve.apply_zero_three`,
  `FurtherNotions.QuadraticCurve.apply_one_two`: the invariants `ω₁,₁`, `ω₀,₃` and `ω₁,₂`.
-/

noncomputable section

namespace FurtherNotions.QuadraticCurve

open Filter TopologicalRecursion FurtherTheory.SpectralCurve
open scoped Topology

/-- The differential of `log X`. -/
theorem logDeriv_X :
    logDeriv (fun s : ℂ => s * (2 - s)) = fun s => (2 - 2 * s) / (s * (2 - s)) := by
  funext s
  have h : HasDerivAt (fun s : ℂ => s * (2 - s)) (1 * (2 - s) + s * -1) s :=
    (hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 2)
  rw [logDeriv_apply, h.deriv]
  congr 1
  ring

/-- The ramification point. -/
theorem mem_iff (a : ℂ) : a ∈ ({1} : Finset ℂ) ↔
    AnalyticAt ℂ (logDeriv fun s : ℂ => s * (2 - s)) a ∧
      logDeriv (fun s : ℂ => s * (2 - s)) a = 0 := by
  rw [logDeriv_X, Finset.mem_singleton]
  refine ⟨by rintro rfl; exact ⟨by fun_prop (disch := norm_num), by norm_num⟩, fun ⟨h, h0⟩ => ?_⟩
  by_cases ha : a * (2 - a) = 0
  · have h1 : Tendsto (fun s => (2 - 2 * s) / (s * (2 - s)) * (s * (2 - s))) (𝓝[≠] a) (𝓝 0) := by
      have := h.continuousAt.tendsto.mul
        ((by fun_prop : Continuous fun s : ℂ => s * (2 - s)).tendsto a)
      rw [ha, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℂ => 2 - 2 * s) (𝓝[≠] a) (𝓝 (2 - 2 * a)) :=
      ((by fun_prop : Continuous fun s : ℂ => 2 - 2 * s).tendsto a).mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in 𝓝[≠] a, s * (2 - s) ≠ 0 := by
      have : HasDerivAt (fun s : ℂ => s * (2 - s)) (1 * (2 - a) + a * -1) a :=
        (hasDerivAt_id' a).mul ((hasDerivAt_id' a).const_sub 2)
      refine this.eventually_ne fun e => ?_
      have e1 : a = 1 := by linear_combination -e / 2
      norm_num [e1] at ha
    have h4 := tendsto_nhds_unique (h1.congr' (h3.mono fun s hs => div_mul_cancel₀ _ hs)) h2
    linear_combination h4 / 2
  · have := (div_eq_zero_iff.1 h0).resolve_right ha
    linear_combination -this / 2

/-- The conjugation. -/
theorem isDeckInvolution :
    IsDeckInvolution (logDeriv fun s : ℂ => s * (2 - s)) 1 fun s => 2 - s := by
  have h : ∀ s : ℂ, HasDerivAt (fun s : ℂ => s * (2 - s)) (2 - 2 * s) s := fun s =>
    ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 2)).congr_deriv (by ring)
  have h' : deriv (fun s : ℂ => s * (2 - s)) = fun s => 2 - 2 * s := funext fun s => (h s).deriv
  refine (Recursion.isDeckInvolution_logDeriv_iff (by fun_prop) (by norm_num) (by norm_num [h'])
    (by rw [h']; simp)).2 ⟨by norm_num, by fun_prop, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
  exact ⟨fun e => hs (by linear_combination -e / 2), by ring⟩

/-- **Existence** of the invariants. -/
theorem exists_invariants : ∃ ω, IsGenusZeroInvariants (logDeriv fun s : ℂ => s * (2 - s))
    (logDeriv id) {1} (fun _ s => 2 - s) ω := by
  have hy : logDeriv (id : ℂ → ℂ) = fun s => 1 / s := funext fun s => by simp [logDeriv_apply]
  refine ⟨_, isGenusZeroInvariants_pointInvariant (fun a ha => ((mem_iff a).1 ha).1)
    (fun a ha => ?_) (fun a ha => ?_) mem_iff (fun a ha => ?_) ?_⟩
  · rw [hy, Finset.mem_singleton.1 ha]
    fun_prop (disch := norm_num)
  · rw [Finset.mem_singleton.1 ha]
    exact isDeckInvolution
  · rw [hy, Finset.mem_singleton.1 ha]
    norm_num
  · rw [logDeriv_X]
    refine not_tendsto_cobounded_zero 3 fun s hs => ?_
    have hs0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
    have hs2 : 2 - s ≠ 0 := fun e => by
      rw [← sub_eq_zero.1 e, Complex.norm_two] at hs
      norm_num at hs
    have h1 := norm_sub_norm_le (2 * s) 2
    have h2 := norm_sub_le (2 : ℂ) s
    rw [norm_mul, Complex.norm_two] at h1
    rw [Complex.norm_two] at h2
    rw [show s ^ 2 * ((2 - 2 * s) / (s * (2 - s))) = s * (2 - 2 * s) / (2 - s) by field_simp,
      norm_div, norm_mul, one_le_div (norm_pos_iff.2 hs2), norm_sub_rev 2 (2 * s)]
    nlinarith

/-- **The invariant `ω₁,₁`** at the point `1 + u`. -/
theorem apply_one_one {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (logDeriv fun s : ℂ => s * (2 - s)) (logDeriv id) R σ ω) {u : ℂ}
    (hu : u ≠ 0) : ω 1 1 (fun _ => 1 + u) = (4 / (3 * u ^ 2) - 1 / u ^ 4) / 16 := by
  obtain rfl : R = {1} := Finset.ext fun a => (h.1.1 a).trans (mem_iff a).symm
  have hn : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 0 ∧ 2 - s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).and
      ((by fun_prop : ContinuousAt (fun s : ℂ => 2 - s) 1).eventually_ne (by norm_num))
  rw [FurtherTheory.SpectralCurve.apply_one_one h (H := fun _ s => -2 / (s * (2 - s)))
    (h₀ := fun _ => -2) (h₁ := fun _ => 0) (h₂ := fun _ => -2) (y₀ := fun _ => 1)
    (y₁ := fun _ => -1) (y₂ := fun _ => 1) ?_ ?_ ?_ (by simpa using hu), Finset.sum_singleton,
    add_sub_cancel_left]
  · field_simp
    ring
  · intro a ha
    rw [Finset.mem_singleton.1 ha, logDeriv_X]
    exact Eventually.of_forall fun s => by ring
  · intro a ha
    rw [Finset.mem_singleton.1 ha]
    refine ⟨fun s => -2 * (s - 1) / (s * (2 - s)), by fun_prop (disch := norm_num), ?_⟩
    filter_upwards [hn] with s ⟨h1, h2⟩
    field_simp
    ring
  · intro a ha
    rw [Finset.mem_singleton.1 ha]
    refine ⟨fun s => -1 / s, by fun_prop (disch := norm_num), ?_⟩
    filter_upwards [hn] with s ⟨h1, h2⟩
    rw [logDeriv_apply, deriv_id, id]
    field_simp
    ring

/-- The bracket in genus zero with two points. -/
theorem bracket_zero_two (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (p : Fin 2 → ℂ) (z w : ℂ) :
    bracket ω 0 p z w = ω 0 2 ![z, p 0] * ω 0 2 ![w, p 1] + ω 0 2 ![z, p 1] * ω 0 2 ![w, p 0] := by
  classical
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  have e : ∀ (u : ℂ) (J : Finset (Fin 2)) (i : Fin 2), J = {i} →
      ω 0 (J.card + 1) (Fin.cons u (subTuple p J)) = ω 0 2 ![u, p i] := by
    rintro u J i rfl
    refine congrArg _ (funext fun j => ?_)
    fin_cases j
    · rfl
    · exact congrArg p (Finset.mem_singleton.1
        (Finset.orderEmbOfFin_mem {i} rfl ⟨0, Finset.card_pos.2 ⟨i, Finset.mem_singleton_self i⟩⟩))
  rw [bracket, if_pos rfl, Finset.sum_range_one, hu, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), if_pos (Or.inl ⟨rfl, rfl⟩),
    if_neg (by decide), if_neg (by decide), if_pos (Or.inr ⟨rfl, rfl⟩), e z _ 0 rfl,
    e w _ 1 (by decide), e z _ 1 rfl, e w _ 0 (by decide)]
  ring

/-- The difference of `log Y` at the conjugate points `s` and `2 - s`. -/
theorem exists_valueDiff_eq : ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ),
    valueDiff (logDeriv id) s (2 - s) =
      2 * (s - 1) * (1 + (s - 1) ^ 2 / 3 + (s - 1) ^ 4 / 5 + (s - 1) ^ 6 * r s) := by
  have hy : logDeriv (id : ℂ → ℂ) = fun s => 1 / s := funext fun s => by simp [logDeriv_apply]
  obtain ⟨G, hG, hG', hGe⟩ := exists_valueDiff_eq_sub (dy := logDeriv id) (a := 1)
    (by rw [hy]; fun_prop (disch := norm_num))
  have hc : Tendsto (fun s : ℂ => 2 - s) (𝓝 1) (𝓝 1) := by
    have : ContinuousAt (fun s : ℂ => 2 - s) 1 := by fun_prop
    simpa [ContinuousAt, show (2 : ℂ) - 1 = 1 by norm_num] using this
  have hG2 : AnalyticAt ℂ (fun s => G (2 - s)) 1 :=
    AnalyticAt.fun_comp (by rwa [show (2 : ℂ) - 1 = 1 by norm_num]) (by fun_prop)
  set h : ℂ → ℂ := fun s => G s - G (2 - s) -
    2 * ((s - 1) + (s - 1) ^ 3 / 3 + (s - 1) ^ 5 / 5) with hh
  have han : AnalyticAt ℂ h 1 := (hG.fun_sub hG2).fun_sub (by fun_prop)
  have hd : deriv h =ᶠ[𝓝 1] fun s => (s - 1) ^ 6 * (2 / (s * (2 - s))) := by
    have hn : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 0 ∧ 2 - s ≠ 0 :=
      (eventually_ne_nhds one_ne_zero).and
        ((by fun_prop : ContinuousAt (fun s : ℂ => 2 - s) 1).eventually_ne (by norm_num))
    filter_upwards [hG', hc.eventually hG', hG.eventually_analyticAt,
      hc.eventually hG.eventually_analyticAt, hn] with s e1 e2 a1 a2 ⟨n1, n2⟩
    have d1 := a1.differentiableAt.hasDerivAt
    have d2 := a2.differentiableAt.hasDerivAt.scomp s ((hasDerivAt_id' s).const_sub 2)
    have d3 : HasDerivAt (fun s : ℂ => 2 * ((s - 1) + (s - 1) ^ 3 / 3 + (s - 1) ^ 5 / 5))
        (2 * (1 + (s - 1) ^ 2 + (s - 1) ^ 4)) s := by
      have t := (hasDerivAt_id' s).sub_const 1
      refine (((t.fun_add ((t.fun_pow 3).div_const 3)).fun_add
        ((t.fun_pow 5).div_const 5)).const_mul 2).congr_deriv ?_
      push_cast
      ring
    have d4 := (d1.fun_sub d2).fun_sub d3
    have := d4.deriv
    rw [show deriv h s = _ from this, e1, e2, hy]
    simp only [smul_eq_mul]
    field_simp
    ring
  have h1 : h 1 = 0 := by simp [hh, show (2 : ℂ) - 1 = 1 by norm_num]
  have ho : ((7 : ℕ) : ℕ∞) ≤ analyticOrderAt h 1 := by
    have h6 : ((6 : ℕ) : ℕ∞) ≤ analyticOrderAt (deriv h) 1 :=
      (natCast_le_analyticOrderAt han.deriv).2
        ⟨fun s => 2 / (s * (2 - s)), by fun_prop (disch := norm_num), hd⟩
    have := han.analyticOrderAt_deriv_add_one
    rw [h1] at this
    simp only [sub_zero] at this
    rw [← this]
    exact add_le_add_left h6 1
  obtain ⟨r, hr, he⟩ := (natCast_le_analyticOrderAt han).1 ho
  refine ⟨fun s => r s / 2, by fun_prop, ?_⟩
  filter_upwards [he, (tendsto_id.prodMk_nhds hc).eventually hGe] with s e1 e2
  rw [show valueDiff (logDeriv id) s (2 - s) = G s - G (2 - s) from e2]
  simp only [hh, smul_eq_mul] at e1
  linear_combination e1

variable {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- The residue of the recursion for the curve. -/
theorem exists_kernel_eq (h : IsGenusZeroInvariants (logDeriv fun s : ℂ => s * (2 - s))
    (logDeriv id) R σ ω) {u : ℂ} (hu : u ≠ 0) :
    R = {1} ∧ (∀ᶠ s in 𝓝 (1 : ℂ), σ 1 s = 2 - s) ∧ ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ), kernel (logDeriv fun s : ℂ => s * (2 - s)) (logDeriv id) (1 + u) s
        (σ 1 s) * deriv (σ 1) s = -(1 - (s - 1) ^ 2) * (1 - (s - 1) ^ 2 / 3 - 4 * (s - 1) ^ 4 / 45 +
          (s - 1) ^ 6 * r s) / (4 * (s - 1) * (u ^ 2 - (s - 1) ^ 2)) := by
  obtain rfl : R = {1} := Finset.ext fun a => (h.1.1 a).trans (mem_iff a).symm
  have hσ := isDeckInvolution.eventually_eq (h.2.1 1 (by simp))
  obtain ⟨ρ, hρ, hv⟩ := exists_valueDiff_eq
  set A : ℂ → ℂ := fun s => 1 + (s - 1) ^ 2 / 3 + (s - 1) ^ 4 / 5 + (s - 1) ^ 6 * ρ s with hA
  have hA1 : A 1 ≠ 0 := by simp [hA]
  have hAa : AnalyticAt ℂ A 1 := by fun_prop
  refine ⟨rfl, hσ, fun s => -(-13 / 135 - 4 * (s - 1) ^ 2 / 225 +
    ρ s * (1 - (s - 1) ^ 2 / 3 - 4 * (s - 1) ^ 4 / 45)) * (A s)⁻¹,
    AnalyticAt.fun_mul (by fun_prop) (hAa.fun_inv hA1), ?_⟩
  have hA0 := hAa.continuousAt.eventually_ne hA1
  have hn : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 0 ∧ 2 - s ≠ 0 ∧ 1 + u - s ≠ 0 ∧ 1 + u - (2 - s) ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).and
      (((by fun_prop : ContinuousAt (fun s : ℂ => 2 - s) 1).eventually_ne (by norm_num)).and
        (((by fun_prop : ContinuousAt (fun s : ℂ => 1 + u - s) 1).eventually_ne (by simpa)).and
          ((by fun_prop : ContinuousAt (fun s : ℂ => 1 + u - (2 - s)) 1).eventually_ne (by
            rwa [show 1 + u - (2 - 1) = u by ring]))))
  have hall := (hσ.eventually_nhds.and (hv.and (hA0.and hn)))
  filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with s
    ⟨e1, e2, e3, n1, n2, n3, n4⟩ (hs : s ≠ 1)
  have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
  have hd : deriv (σ 1) s = -1 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun s => 2 - s) e1]
    simp
  have e4 : u ^ 2 - (s - 1) ^ 2 = (1 + u - s) * (1 + u - (2 - s)) := by ring
  have e5 : ρ s = (A s - 1 - (s - 1) ^ 2 / 3 - (s - 1) ^ 4 / 5) / (s - 1) ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 hs')]
    simp only [hA]
    ring
  rw [hd, e1.self_of_nhds, kernel, e2, logDeriv_X, e4]
  change _ / (2 * (2 * (s - 1) * A s * _)) * _ = _
  rw [e5]
  generalize A s = B at e3
  have n5 : 2 - 2 * s ≠ 0 := fun e => hs (by linear_combination -e / 2)
  field_simp
  ring

/-- **The invariant `ω₀,₃`** at the points `1 + u`, `1 + v`, `1 + w`. -/
theorem apply_zero_three (h : IsGenusZeroInvariants (logDeriv fun s : ℂ => s * (2 - s))
    (logDeriv id) R σ ω) {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ω 0 3 ![1 + u, 1 + v, 1 + w] = -1 / (2 * u ^ 2 * v ^ 2 * w ^ 2) := by
  obtain ⟨rfl, hσ, r, hr, hK⟩ := exists_kernel_eq h hu
  obtain ⟨c, hc, hval⟩ := h.2.2.2 0 2 le_rfl ![1 + u, 1 + v, 1 + w]
    (by simp [Fin.forall_fin_succ, hu, hv, hw])
  rw [hval, Finset.sum_singleton]
  have han : AnalyticAt ℂ (fun s : ℂ => -(1 - (s - 1) ^ 2) * (1 - (s - 1) ^ 2 / 3 -
      4 * (s - 1) ^ 4 / 45 + (s - 1) ^ 6 * r s) / (4 * (u ^ 2 - (s - 1) ^ 2)) *
      (1 / (s - (1 + v)) ^ 2 * (1 / (2 - s - (1 + w)) ^ 2) +
        1 / (s - (1 + w)) ^ 2 * (1 / (2 - s - (1 + v)) ^ 2))) 1 := by
    have e (x : ℂ) (hx : x ≠ 0) : 2 - 1 - (1 + x) ≠ 0 := by
      rwa [show 2 - 1 - (1 + x) = -x by ring, neg_ne_zero]
    fun_prop (disch := first | simpa using hu | simpa using hv | simpa using hw |
      exact pow_ne_zero 2 (e _ hv) | exact pow_ne_zero 2 (e _ hw))
  have hn : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 1 + v ∧ s ≠ 1 + w ∧ 2 - s ≠ 1 + v ∧ 2 - s ≠ 1 + w := by
    have e (x : ℂ) (hx : x ≠ 0) : ∀ᶠ s : ℂ in 𝓝 1, 2 - s ≠ 1 + x :=
      (by fun_prop : ContinuousAt (fun s : ℂ => 2 - s) 1).eventually_ne (fun e => hx (by
        linear_combination -e))
    exact (eventually_ne_nhds (by simpa using hv)).and
      ((eventually_ne_nhds (by simpa using hw)).and ((e v hv).and (e w hw)))
  refine ((hc 1 (Finset.mem_singleton_self 1)).unique
    (hasCircleResidue_simplePole han ?_).hasResidue).trans ?_
  · filter_upwards [hK, nhdsWithin_le_nhds (hσ.and hn), self_mem_nhdsWithin] with s e1
      ⟨e2, n1, n2, n3, n4⟩ (hs : s ≠ 1)
    have hB (p q : ℂ) (hpq : p ≠ q) : ω 0 2 ![p, q] = 1 / (p - q) ^ 2 := h.2.2.1 ![p, q] hpq
    rw [bracket_zero_two]
    change kernel _ _ (1 + u) s (σ 1 s) * _ * (ω 0 2 ![s, 1 + v] * ω 0 2 ![σ 1 s, 1 + w] +
      ω 0 2 ![s, 1 + w] * ω 0 2 ![σ 1 s, 1 + v]) = _
    rw [e1, e2, hB _ _ n1, hB _ _ n2, hB _ _ n3, hB _ _ n4]
    generalize s - 1 = x
    generalize u ^ 2 - x ^ 2 = y
    ring
  · rw [show (2 : ℂ) - 1 - (1 + w) = -w by ring, show (2 : ℂ) - 1 - (1 + v) = -v by ring,
      show 1 - (1 + v) = -v by ring, show 1 - (1 + w) = -w by ring]
    field_simp
    ring

/-- The residue that gives `ω₁,₂`. -/
theorem hasCircleResidue_one_two {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) {r : ℂ → ℂ}
    (hr : AnalyticAt ℂ r 1) :
    HasCircleResidue (fun s => -(1 - (s - 1) ^ 2) * (1 - (s - 1) ^ 2 / 3 - 4 * (s - 1) ^ 4 / 45 +
        (s - 1) ^ 6 * r s) / (4 * (s - 1) * (u ^ 2 - (s - 1) ^ 2)) *
        (-1 / (2 * (s - 1) ^ 2 * (-(s - 1)) ^ 2 * v ^ 2) +
          (1 / (s - 1 - v) ^ 2 * ((4 / (3 * (s - 1) ^ 2) - 1 / (s - 1) ^ 4) / 16) +
            (4 / (3 * (s - 1) ^ 2) - 1 / (s - 1) ^ 4) / 16 * (1 / (-(s - 1) - v) ^ 2)))) 1
      ((5 / (u ^ 6 * v ^ 2) + 3 / (u ^ 4 * v ^ 4) + 5 / (u ^ 2 * v ^ 6) - 8 / (u ^ 4 * v ^ 2) -
        8 / (u ^ 2 * v ^ 4) + 3 / (u ^ 2 * v ^ 2)) / 32) := by
  set c₅ : ℂ := 5 / (32 * u ^ 2 * v ^ 2) with hc₅
  set c₃ : ℂ := 5 / (32 * u ^ 4 * v ^ 2) + 3 / (32 * u ^ 2 * v ^ 4) - 1 / (4 * u ^ 2 * v ^ 2)
    with hc₃
  set c₁ : ℂ := (5 / (u ^ 6 * v ^ 2) + 3 / (u ^ 4 * v ^ 4) + 5 / (u ^ 2 * v ^ 6) -
    8 / (u ^ 4 * v ^ 2) - 8 / (u ^ 2 * v ^ 4) + 3 / (u ^ 2 * v ^ 2)) / 32 with hc₁
  set q₀ : ℂ := 5 * v ^ 2 / (32 * u ^ 6) + 3 / (32 * u ^ 4) - v ^ 2 / (4 * u ^ 4) +
    5 / (32 * u ^ 2 * v ^ 2) - 1 / (4 * u ^ 2) + 3 * v ^ 2 / (32 * u ^ 2) + 7 / (32 * v ^ 4) -
    5 / (12 * v ^ 2) + 91 / 480 + v ^ 2 / 270 with hq₀
  set q₁ : ℂ := -5 / (16 * u ^ 6) - 3 / (16 * u ^ 4 * v ^ 2) + 1 / (2 * u ^ 4) -
    5 / (16 * u ^ 2 * v ^ 4) + 1 / (2 * u ^ 2 * v ^ 2) - 3 / (16 * u ^ 2) - 5 / (32 * v ^ 6) +
    1 / (4 * v ^ 4) - 91 / (1440 * v ^ 2) - 4 / 135 - v ^ 2 / 270 with hq₁
  set q₂ : ℂ := 5 / (32 * u ^ 6 * v ^ 2) + 3 / (32 * u ^ 4 * v ^ 4) - 1 / (4 * u ^ 4 * v ^ 2) +
    5 / (32 * u ^ 2 * v ^ 6) - 1 / (4 * u ^ 2 * v ^ 4) + 3 / (32 * u ^ 2 * v ^ 2) +
    1 / (90 * v ^ 2) - 1 / 270 with hq₂
  have hn : ∀ᶠ s : ℂ in 𝓝 1, (u ^ 2 - (s - 1) ^ 2) * (v ^ 2 - (s - 1) ^ 2) ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp [hu, hv])
  have han : AnalyticAt ℂ (fun s => (s - 1) * ((q₀ + q₁ * (s - 1) ^ 2 + q₂ * (s - 1) ^ 4) /
      ((u ^ 2 - (s - 1) ^ 2) * (v ^ 2 - (s - 1) ^ 2) ^ 2) -
      (1 - (s - 1) ^ 2) * r s * (-(v ^ 2 - (s - 1) ^ 2) ^ 2 / (2 * v ^ 2) +
        (4 * (s - 1) ^ 2 / 3 - 1) * ((s - 1) ^ 2 + v ^ 2) / 8) /
        (4 * (u ^ 2 - (s - 1) ^ 2) * (v ^ 2 - (s - 1) ^ 2) ^ 2))) 1 := by
    fun_prop (disch := simp [hu, hv])
  have hres := ((((hasCircleResidue_pow_inv 1 5).const_mul c₅).add
    ((hasCircleResidue_pow_inv 1 3).const_mul c₃)).add
      ((hasCircleResidue_pow_inv 1 1).const_mul c₁)).add (hasCircleResidue_analytic han)
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl, mul_zero, mul_zero, zero_add,
    zero_add, mul_one, add_zero] at hres
  refine hres.congr ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with s (hs : s ≠ 1) hs2
  have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
  generalize s - 1 = x at hs' hs2
  generalize r s = ρ
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hs2
  have h3 : x - v ≠ 0 := fun e => h2 (by linear_combination (-x - v) * e)
  have h4 : -x - v ≠ 0 := fun e => h2 (by linear_combination (x - v) * e)
  rw [show (v ^ 2 - x ^ 2) ^ 2 = (x - v) ^ 2 * (-x - v) ^ 2 by ring]
  simp only [hc₅, hc₃, hc₁, hq₀, hq₁, hq₂]
  field_simp
  ring

/-- **The invariant `ω₁,₂`** at the points `1 + u`, `1 + v`. -/
theorem apply_one_two (h : IsGenusZeroInvariants (logDeriv fun s : ℂ => s * (2 - s))
    (logDeriv id) R σ ω) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ω 1 2 ![1 + u, 1 + v] = (5 / (u ^ 6 * v ^ 2) + 3 / (u ^ 4 * v ^ 4) + 5 / (u ^ 2 * v ^ 6) -
      8 / (u ^ 4 * v ^ 2) - 8 / (u ^ 2 * v ^ 4) + 3 / (u ^ 2 * v ^ 2)) / 32 := by
  obtain ⟨rfl, hσ, r, hr, hK⟩ := exists_kernel_eq h hu
  obtain ⟨c, hc, hval⟩ := h.2.2.2 1 1 (by norm_num) ![1 + u, 1 + v]
    (by simp [Fin.forall_fin_succ, hu, hv])
  rw [hval, Finset.sum_singleton]
  have hn : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 1 + v ∧ 2 - s ≠ 1 + v :=
    (eventually_ne_nhds (by simpa using hv)).and
      ((by fun_prop : ContinuousAt (fun s : ℂ => 2 - s) 1).eventually_ne (fun e => hv (by
        linear_combination -e)))
  refine (hc 1 (Finset.mem_singleton_self 1)).unique
    ((hasCircleResidue_one_two hu hv hr).congr ?_).hasResidue
  filter_upwards [hK, nhdsWithin_le_nhds (hσ.and hn), self_mem_nhdsWithin] with s e1
    ⟨e2, n1, n2⟩ (hs : s ≠ 1)
  have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
  have hB (p q : ℂ) (hpq : p ≠ q) : ω 0 2 ![p, q] = 1 / (p - q) ^ 2 := h.2.2.1 ![p, q] hpq
  have h3 := apply_zero_three h hs' (neg_ne_zero.2 hs') hv
  have h1 := apply_one_one h hs'
  have h2 := apply_one_one h (neg_ne_zero.2 hs')
  have c1 (x : ℂ) : (fun _ : Fin 1 => x) = ![x] := funext fun i => by fin_cases i; rfl
  rw [c1] at h1 h2
  rw [FurtherNotions.Recursion.bracket_one_two]
  change kernel _ _ (1 + u) s (σ 1 s) * _ * (ω 0 3 ![s, σ 1 s, 1 + v] +
    (ω 0 2 ![s, 1 + v] * ω 1 1 ![σ 1 s] + ω 1 1 ![s] * ω 0 2 ![σ 1 s, 1 + v])) = _
  rw [e1, e2, hB _ _ n1, hB _ _ n2]
  rw [show 1 + (s - 1) = s by ring, show 1 + -(s - 1) = 2 - s by ring] at h3
  rw [show 1 + (s - 1) = s by ring] at h1
  rw [show 1 + -(s - 1) = 2 - s by ring] at h2
  rw [h1, h2, h3, show s - (1 + v) = s - 1 - v by ring, show 2 - s - (1 + v) = -(s - 1) - v by ring,
    (by decide : Even 2).neg_pow, (by decide : Even 4).neg_pow]

end FurtherNotions.QuadraticCurve
