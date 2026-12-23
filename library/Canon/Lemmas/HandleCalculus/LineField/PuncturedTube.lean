/-
Non-vanishing functions on the product of a convex set and a punctured disc.
-/
import Canon.Lemmas.Topology.LogChange
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology

/-!
# Functions without zeros on punctured tubes

A continuous complex function without zeros on `K × (ball 0 r \ {0})`, for a convex set `K`, is a
power of the second coordinate times the exponential of a continuous function, and the exponent
can be read off any closed curve that winds about the origin.  This is what compares the turning
of normal coordinates in two charts along one sheet.

## Main statements

* `Complex.exists_zpow_mul_exp`: the decomposition.
* `Complex.logChange_zpow_mul_exp`: the change of the logarithm along a curve in the tube.
* `Complex.logChange_conj`, `Complex.logChange_zpow`: conjugates and powers.
-/

open Set
open scoped Real ComplexConjugate

namespace Complex

/-- The change of the logarithm along the conjugate curve is the conjugate change. -/
theorem logChange_conj {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) :
    logChange (fun s => conj (γ s)) = conj (logChange γ) := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hγ h0
  rw [logChange_eq hℓ hexp, logChange_eq (ℓ := fun s => conj (ℓ s)) (continuous_conj.comp hℓ)
    fun s => by rw [exp_conj, hexp], map_sub]

/-- The change of the logarithm along a power of a curve is the multiple of the change. -/
theorem logChange_zpow {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) (m : ℤ) :
    logChange (fun s => γ s ^ m) = m * logChange γ := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hγ h0
  rw [logChange_eq hℓ hexp, logChange_eq (ℓ := fun s => m * ℓ s) (continuous_const.mul hℓ)
    fun s => by rw [exp_int_mul, hexp], mul_sub]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V]

/-- A continuous function without zeros on `K × (ball 0 r \ {0})`, with `K` convex, is an integral
power of the second coordinate times the exponential of a continuous function there. -/
theorem exists_zpow_mul_exp {K : Set V} (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r) {F : V × ℂ → ℂ}
    (hF : ContinuousOn F (K ×ˢ (Metric.ball 0 r \ {0})))
    (h0 : ∀ p ∈ K ×ˢ (Metric.ball (0 : ℂ) r \ {0}), F p ≠ 0) :
    ∃ (m : ℤ) (l : V × ℂ → ℂ), ContinuousOn l (K ×ˢ (Metric.ball 0 r \ {0})) ∧
      ∀ p ∈ K ×ˢ (Metric.ball (0 : ℂ) r \ {0}), F p = p.2 ^ m * exp (l p) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, fun _ => 0, continuousOn_const, fun p hp => (notMem_empty _ hp.1).elim⟩
  let A : Set (V × ℂ) := K ×ˢ {w : ℂ | w.re < Real.log r}
  let q : V × ℂ → V × ℂ := fun p => (p.1, exp p.2)
  have hA : Convex ℝ A := hK.prod ((convex_Iio (Real.log r)).linear_preimage Complex.reLm)
  have hq : Continuous q := continuous_fst.prodMk (continuous_exp.comp continuous_snd)
  have hqA : MapsTo q A (K ×ˢ (Metric.ball 0 r \ {0})) := fun p hp =>
    ⟨hp.1, by
      rw [Metric.mem_ball, dist_zero_right, norm_exp]
      exact (Real.lt_log_iff_exp_lt hr).1 hp.2, exp_ne_zero _⟩
  have ha₀ : (v₀, ((Real.log r - 1 : ℝ) : ℂ)) ∈ A := ⟨hv₀, by simp⟩
  obtain ⟨L, hL, hLexp⟩ := exists_continuousOn_log_of_starConvex (hA.starConvex ha₀) ha₀
    (hF.comp hq.continuousOn hqA) fun a ha => h0 _ (hqA ha)
  let sh : V × ℂ → V × ℂ := fun p => (p.1, p.2 + 2 * π * I)
  have hshA : MapsTo sh A A := fun p hp => ⟨hp.1, by simpa [sh] using hp.2⟩
  have hint : ∀ p : A, ∃ n : ℤ, L (sh p) - L p = n * (2 * π * I) := by
    intro p
    rw [← exp_eq_one_iff, exp_sub, hLexp _ (hshA p.2), hLexp _ p.2]
    have : q (sh p) = q p := by simp [q, sh, exp_add, exp_two_pi_mul_I]
    simp only [Function.comp_apply, this]
    exact div_self (h0 _ (hqA p.2))
  have : PreconnectedSpace A :=
    isPreconnected_iff_preconnectedSpace.1 hA.isPreconnected
  have hconst : ∀ p : A, L (sh p) - L p = L (sh (v₀, ((Real.log r - 1 : ℝ) : ℂ))) -
      L (v₀, ((Real.log r - 1 : ℝ) : ℂ)) := fun p =>
    eq_of_continuous_of_forall_exists_int_mul (g := fun p : A => L (sh p) - L p)
      (((hL.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        hshA).domRestrict).sub hL.domRestrict) hint p ⟨_, ha₀⟩
  obtain ⟨m, hm⟩ := hint ⟨_, ha₀⟩
  let Φ : V × ℂ → ℂ := fun p => L p - m * p.2
  have hstep : ∀ p ∈ A, Φ (sh p) = Φ p := fun p hp => by
    have := (hconst ⟨p, hp⟩).trans hm
    simp only [Φ, sh] at this ⊢
    linear_combination this
  have hper : ∀ (n : ℕ) (v : V) (w : ℂ), (v, w) ∈ A → Φ (v, w + n * (2 * π * I)) = Φ (v, w) := by
    intro n
    induction n with
    | zero => intro v w _; simp
    | succ n ih =>
      intro v w hp
      have hp' : (v, w + n * (2 * π * I)) ∈ A := ⟨hp.1, by simpa using hp.2⟩
      rw [← ih v w hp, ← hstep _ hp']
      congr 1
      simp only [sh, Nat.cast_succ]
      ext <;> simp; ring
  have hperiodic : ∀ (v : V) (w w' : ℂ), (v, w) ∈ A → (v, w') ∈ A → exp w = exp w' →
      Φ (v, w) = Φ (v, w') := by
    intro v w w' hp hp' he
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [hn]; exact_mod_cast hper k v w' hp'
    · have : w' = w + (k : ℕ) * (2 * π * I) := by rw [hn]; push_cast; ring
      rw [this, hper k v w hp]
  have hlogA : ∀ p ∈ K ×ˢ (Metric.ball (0 : ℂ) r \ {0}), (p.1, log p.2) ∈ A := fun p hp =>
    ⟨hp.1, by
      simp only [mem_ofPred_eq, log_re]
      exact Real.log_lt_log (norm_pos_iff.2 hp.2.2) (by simpa using hp.2.1)⟩
  refine ⟨m, fun p => Φ (p.1, log p.2), ?_, fun p hp => ?_⟩
  · intro p₀ hp₀
    let w : ℂ → ℂ := fun z => log (z / p₀.2) + log p₀.2
    have hw : ∀ z : ℂ, z ≠ 0 → exp (w z) = z := fun z hz => by
      simp only [w, exp_add, exp_log (div_ne_zero hz hp₀.2.2), exp_log hp₀.2.2]
      exact div_mul_cancel₀ z hp₀.2.2
    have hwre : ∀ p ∈ K ×ˢ (Metric.ball (0 : ℂ) r \ {0}), (p.1, w p.2) ∈ A := fun p hp => by
      have h := norm_exp (w p.2)
      rw [hw _ hp.2.2] at h
      refine ⟨hp.1, ?_⟩
      simp only [mem_ofPred_eq]
      rw [← Real.exp_lt_exp, Real.exp_log hr, ← h]
      simpa using hp.2.1
    have heq : EqOn (fun p : V × ℂ => Φ (p.1, log p.2)) (fun p => Φ (p.1, w p.2))
        (K ×ˢ (Metric.ball 0 r \ {0})) := fun p hp =>
      hperiodic _ _ _ (hlogA p hp) (hwre p hp) (by rw [hw _ hp.2.2, exp_log hp.2.2])
    refine ContinuousWithinAt.congr ?_ heq (heq hp₀)
    have hΦ : ContinuousOn Φ A := hL.sub (continuousOn_const.mul continuousOn_snd)
    refine ContinuousWithinAt.comp (f := fun p : V × ℂ => (p.1, w p.2)) (hΦ _ (hwre p₀ hp₀)) ?_
      hwre
    refine continuousWithinAt_fst.prodMk (ContinuousAt.continuousWithinAt ?_)
    have h1 : p₀.2 / p₀.2 ∈ slitPlane := by rw [div_self hp₀.2.2]; exact one_mem_slitPlane
    exact ((continuous_snd.div_const _).continuousAt.clog h1).add continuousAt_const
  · have := hLexp _ (hlogA p hp)
    simp only [Function.comp_apply, q, exp_log hp.2.2] at this
    simp only [Φ, exp_sub, this]
    rw [exp_int_mul, exp_log hp.2.2, mul_div_cancel₀]
    exact zpow_ne_zero _ hp.2.2

/-- Along a curve in a punctured tube the logarithm of `p.2 ^ m * exp (l p)` changes by `m` times
the change of the logarithm of the second coordinate and the difference of `l` at the ends. -/
theorem logChange_zpow_mul_exp {X : Type*} [TopologicalSpace X] {S : Set (X × ℂ)}
    (hS : ∀ p ∈ S, p.2 ≠ 0) {F l : X × ℂ → ℂ} (hl : ContinuousOn l S) {m : ℤ}
    (h : ∀ p ∈ S, F p = p.2 ^ m * exp (l p)) {γ : unitInterval → X × ℂ} (hγ : Continuous γ)
    (hmem : ∀ s, γ s ∈ S) :
    logChange (fun s => F (γ s)) =
      m * logChange (fun s => (γ s).2) + (l (γ 1) - l (γ 0)) := by
  have hz : Continuous fun s => (γ s).2 := continuous_snd.comp hγ
  have hlc : Continuous fun s => l (γ s) := hl.comp_continuous hγ hmem
  have h0 : ∀ s, (γ s).2 ≠ 0 := fun s => hS _ (hmem s)
  rw [show (fun s => F (γ s)) = fun s => (γ s).2 ^ m * exp (l (γ s)) from
      funext fun s => h _ (hmem s),
    logChange_mul (hz.zpow₀ m fun s => Or.inl (h0 s)) (fun s => zpow_ne_zero _ (h0 s))
      hlc.cexp (fun s => exp_ne_zero _),
    logChange_zpow hz h0, logChange_exp hlc]

end Complex
