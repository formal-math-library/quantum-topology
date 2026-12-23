/-
Weights of Banach spaces of tame holonomy perturbations.
-/
import Canon.InstantonFloer.Natural.TamePerturbation
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.TubeImmersion

/-!
# Weights of tame perturbations

Over the complement of a link with an arc the data of a cylinder function whose curves agree near
the base disc have sizes of every order.  So every sequence of such functions gives a Banach space
of tame perturbations with all large weights.

## Main results

* `SingularInstanton.IsCylinder.eventually_isCylinderSize`: sizes of the data.
* `SingularInstanton.exists_forall_isTameSpace`: weights.
-/

open scoped Quaternion ContDiff
open Filter Metric

namespace SingularInstanton

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {U V : Set ℍ[ℝ]}
  {G : Gram} {A₀ : Form} {F : ℕ → Form → ℝ}

section Size

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- If a function is smooth at the points of a compact set and every point of a set has the same
derivatives as some point of the compact set, then large numbers bound the derivatives on the
set. -/
theorem _root_.IsCompact.eventually_hasDerivBound {K S : Set E} {f : E → E'} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hS : ∀ k, ∀ x ∈ S, ∃ y ∈ K, iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y) (m : ℕ) :
    ∀ᶠ s in atTop, HasDerivBound S m s f := by
  have h1 (k : ℕ) : ∃ D, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun x hx => ((hf x hx).iteratedFDeriv_right (m := 0)
      (by simpa using mod_cast le_top)).continuousAt.continuousWithinAt
  choose D hD using h1
  filter_upwards [(Finset.eventually_all (Finset.range (m + 1))).2 fun k _ =>
    eventually_ge_atTop (D k)] with s hs k hk x hx
  obtain ⟨y, hy, e⟩ := hS k x hx
  rw [e]
  exact (hD k y hy).trans (hs k (Finset.mem_range_succ_iff.2 hk))

end Size

/-- A function on the solid torus, periodic in the first variable, takes its values at the points
of a compact set. -/
private theorem exists_eq_of_periodic {β : Type*} {g : ℝ × EuclideanSpace ℝ (Fin 2) → β}
    (hg : ∀ p, g (p + (2 * Real.pi, 0)) = g p) {p : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p.2‖ < 1) : ∃ p' ∈ Set.Icc 0 (2 * Real.pi) ×ˢ closedBall 0 1, g p = g p' := by
  have h1 : Function.Periodic (fun τ => g (τ, p.2)) (2 * Real.pi) := fun τ => by
    simpa using hg (τ, p.2)
  obtain ⟨τ, hτ, e⟩ := h1.exists_mem_Ico₀ (by positivity) p.1
  exact ⟨(τ, p.2), ⟨Set.Ico_subset_Icc_self hτ, mem_closedBall_zero_iff.2 hp.le⟩, e⟩

/-- The data of a cylinder function whose curves agree near the base disc have sizes of every
order. -/
theorem IsCylinder.eventually_isCylinderSize {l : ℕ}
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : (Fin l → ℍ[ℝ]) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsCylinder V q h μ) (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) (hG : ∀ a b, SmoothOn (fun x => G x a b) V)
    (hG0 : ∀ x ∈ V, 0 < (G x).det) (hA : ∀ a, SmoothOn (A₀ a) V) {r : ℝ} (hr : 0 < r)
    (hqr : ∀ j j' τ y, |τ| ≤ r → ‖y‖ ≤ 1 → q j τ y = q j' τ y) (m : ℕ) :
    ∀ᶠ s in atTop, IsCylinderSize G A₀ q h μ m s := by
  obtain ⟨hqs, hper, hqV, -, hh, -, hμ, -, ⟨ρ, hρ, hμρ⟩, -⟩ := hq
  have hsph (j τ y) (hy : ‖y‖ ≤ 1) : ‖q j τ y‖ = 1 := by
    have h1 := (hqV j τ y hy).1
    rw [hV] at h1
    exact mem_sphere_zero_iff_norm.1 h1.2
  set K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Set.Icc 0 (2 * Real.pi) ×ˢ closedBall 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK1 {p} (hp : p ∈ K) : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.2
  have hper' (j) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
      q j (p + (2 * Real.pi, 0)).1 (p + (2 * Real.pi, 0)).2 = q j p.1 p.2 := by
    simpa using hper j p.2 p.1
  -- the data along the curves, extended to a neighbourhood of the closed solid torus
  set Φ : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) × (Fin 3 → Fin 3 → ℝ) :=
    fun j p => (q j p.1 p.2, fun a => A₀ a (‖q j p.1 p.2‖⁻¹ • q j p.1 p.2),
      fun a b => G (‖q j p.1 p.2‖⁻¹ • q j p.1 p.2) a b) with hΦ
  have hΦs (j p) (hp : p ∈ K) : ContDiffAt ℝ ∞ (Φ j) p := by
    have h1 := (hqs j).contDiffAt (x := p)
    have h2 := (hqV j p.1 p.2 (hK1 hp)).1
    have h3 (a) : ContDiffAt ℝ ∞ (fun p => A₀ a (‖q j p.1 p.2‖⁻¹ • q j p.1 p.2)) p :=
      ((hA a).contDiffAt_radial hU hV h2).comp (g := fun x => A₀ a (‖x‖⁻¹ • x)) p h1
    have h4 (a b) : ContDiffAt ℝ ∞ (fun p => G (‖q j p.1 p.2‖⁻¹ • q j p.1 p.2) a b) p :=
      ((hG a b).contDiffAt_radial hU hV h2).comp (g := fun x => G (‖x‖⁻¹ • x) a b) p h1
    exact h1.prodMk ((contDiffAt_pi.2 h3).prodMk (contDiffAt_pi.2 fun a => contDiffAt_pi.2 (h4 a)))
  have hΦp (j p) : Φ j (p + (2 * Real.pi, 0)) = Φ j p := by
    simp only [hΦ, hper']
  have hΦG (j p) (hp : ‖p.2‖ ≤ 1) : Matrix.of (Φ j p).2.2 = G (q j p.1 p.2) := by
    ext a b
    simp only [hΦ, hsph j p.1 p.2 hp, inv_one, one_smul, Matrix.of_apply]
  have hμ0 {y : EuclideanSpace ℝ (Fin 2)} (hy : ρ < ‖y‖) (k : ℕ) : iteratedFDeriv ℝ k μ y = 0 := by
    have h1 : μ =ᶠ[nhds y] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with z hz
      exact hμρ z hz.le
    rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  have hfun : ∀ᶠ s in atTop, HasDerivBound (closedBall 0 1) m s h :=
    (isCompact_closedBall _ _).eventually_hasDerivBound (fun w _ => hh.contDiffAt)
      (fun k w hw => ⟨w, hw, rfl⟩) m
  have hden : ∀ᶠ s in atTop, HasDerivBound Set.univ m s μ := by
    refine (isCompact_closedBall 0 1).eventually_hasDerivBound (fun w _ => hμ.contDiffAt)
      (fun k w hw => ?_) m
    by_cases hw1 : ‖w‖ ≤ 1
    · exact ⟨w, mem_closedBall_zero_iff.2 hw1, rfl⟩
    · have hw0 : ‖w‖ ≠ 0 := by linarith
      have h1 : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0]
      exact ⟨‖w‖⁻¹ • w, mem_closedBall_zero_iff.2 h1.le, by
        rw [hμ0 (by linarith), hμ0 (by linarith)]⟩
  have hcur (j) : ∀ᶠ s in atTop, HasDerivBound {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < 1} m s
      fun p => (q j p.1 p.2, fun a => A₀ a (q j p.1 p.2), fun a b => G (q j p.1 p.2) a b) := by
    have h1 : ∀ᶠ s in atTop, HasDerivBound {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < 1} m s
        (Φ j) := hK.eventually_hasDerivBound (hΦs j) (fun k p hp =>
      exists_eq_of_periodic (fun p => by
        rw [← iteratedFDeriv_comp_add_right]
        simp only [hΦp]) hp) m
    filter_upwards [h1] with s hs k hk p hp
    refine le_of_eq_of_le (congrArg norm ?_) (hs k hk p hp)
    refine (EventuallyEq.iteratedFDeriv ℝ ?_ k).eq_of_nhds
    filter_upwards [(continuous_snd.norm.continuousAt (x := p)).eventually_lt_const hp] with p' hp'
    simp only [hΦ, hsph j p'.1 p'.2 hp'.le, inv_one, one_smul]
  have hnor (j) : ∀ᶠ s in atTop, ∀ p v : ℝ × EuclideanSpace ℝ (Fin 2), ‖p.2‖ < 1 → ‖v‖ ≤
      s * ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) p v‖ := by
    filter_upwards [hK.eventually_norm_le ((hqs j).continuous_fderiv (by simp)) fun p hp =>
      (hqV j p.1 p.2 (hK1 hp)).2] with s hs p v hp
    obtain ⟨p', hp', e⟩ := exists_eq_of_periodic
      (g := fderiv ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) (fun p => by
        rw [← fderiv_comp_add_right]
        simp only [hper']) hp
    rw [e]
    exact hs p' hp' v
  have hdet (j) : ∀ᶠ s in atTop, ∀ τ y, ‖y‖ < 1 → 1 ≤ s * (G (q j τ y)).det := by
    obtain ⟨c, hc, hcG⟩ := hK.exists_forall_le' (a := 0) (f := fun p => (Matrix.of (Φ j p).2.2).det)
      (continuous_id.matrix_det.comp_continuousOn fun p hp => (continuousAt_snd.comp
        (continuousAt_snd.comp (hΦs j p hp).continuousAt)).continuousWithinAt) fun p hp => by
      rw [hΦG j p (hK1 hp)]
      exact hG0 _ (hqV j p.1 p.2 (hK1 hp)).1
    filter_upwards [eventually_ge_atTop c⁻¹] with s hs τ y hy
    obtain ⟨p', hp', e⟩ := exists_eq_of_periodic (hΦp j) (p := (τ, y)) hy
    have h1 := hcG p' hp'
    rw [← e, hΦG j (τ, y) hy.le] at h1
    exact (inv_mul_cancel₀ hc.ne').symm.trans_le
      (mul_le_mul hs h1 hc.le ((inv_pos.2 hc).le.trans hs))
  filter_upwards [eventually_ge_atTop (l : ℝ), hfun, hden, eventually_ge_atTop (1 - ρ)⁻¹,
    eventually_ge_atTop r⁻¹, eventually_all.2 hcur, eventually_all.2 hnor, eventually_all.2 hdet]
    with s h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, fun y hy => hμρ y ?_, fun j j' τ y hτ => hqr j j' τ y ?_, h6, h7, h8⟩
  · have := inv_le_of_inv_le₀ (by linarith) h4
    linarith
  · exact hτ.trans (inv_le_of_inv_le₀ hr h5)

/-- If the data of cylinder functions have sizes of every order, then the functions give a Banach
space of tame perturbations with all large weights. -/
theorem exists_forall_isTameSpace_of_eventually {l : ℕ → ℕ}
    {q : ∀ i, Fin (l i) → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : ∀ i, (Fin (l i) → ℍ[ℝ]) → ℝ}
    {μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : ∀ i, IsCylinder V (q i) (h i) (μ i) ∧ F i = cylinderFunctional (q i) (h i) (μ i))
    (hs : ∀ i m, ∀ᶠ s in atTop, IsCylinderSize G A₀ (q i) (h i) (μ i) m s) :
    ∃ C₀ : ℕ → ℝ, ∀ C : ℕ → ℝ, (∀ i, C₀ i ≤ C i) → IsTameSpace V G A₀ F C := by
  have h1 (m i) : ∃ s, 0 ≤ s ∧ ∀ s' ≥ s, IsCylinderSize G A₀ (q i) (h i) (μ i) m s' := by
    obtain ⟨s, hs⟩ := eventually_atTop.1 (hs i m)
    exact ⟨max s 0, le_max_right _ _, fun s' h => hs s' ((le_max_left _ _).trans h)⟩
  choose s hs0 hs using h1
  -- sizes that grow with the order
  set S : ℕ → ℕ → ℝ := fun m i => ∑ k ∈ Finset.range (m + 1), s k i
  have hS0 (m i) : 0 ≤ S m i := Finset.sum_nonneg fun k _ => hs0 k i
  have hSm (i) {m m'} (h : m ≤ m') : S m i ≤ S m' i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hs0 k i
  refine ⟨fun i => (i + S i i) ^ i + 1, fun C hC => ?_⟩
  have hC0 (i : ℕ) : 0 < C i := by
    have := hS0 i i
    exact lt_of_lt_of_le (by positivity) (hC i)
  refine ⟨hC0, l, q, h, μ, hq, fun m => ⟨S m, fun i => hs m i _ ?_, fun n => ?_⟩⟩
  · exact Finset.single_le_sum (f := fun k => s k i) (fun k _ => hs0 k i)
      (Finset.self_mem_range_succ m)
  · obtain ⟨K, hK⟩ := (Asymptotics.isBigO_nat_atTop_iff (f := fun i : ℕ => ((i : ℝ) + S m i) ^ n)
      (g := C) fun i h => absurd h (hC0 i).ne').1 <| by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (max 1 (max m n))] with i hi
      obtain ⟨h1, hm, hn⟩ : 1 ≤ i ∧ m ≤ i ∧ n ≤ i := by simpa using hi
      have h2 : (1 : ℝ) ≤ i + S i i := le_add_of_le_of_nonneg (by exact_mod_cast h1) (hS0 i i)
      have h3 : 0 ≤ (i : ℝ) + S m i := add_nonneg (Nat.cast_nonneg _) (hS0 m i)
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg h3 n), Real.norm_of_nonneg (hC0 i).le]
      calc ((i : ℝ) + S m i) ^ n ≤ (i + S i i) ^ n :=
            pow_le_pow_left₀ h3 (add_le_add_right (hSm i hm) _) n
        _ ≤ (i + S i i) ^ i := pow_le_pow_right₀ h2 hn
        _ ≤ C i := (le_add_of_nonneg_right zero_le_one).trans (hC i)
    refine ⟨K, fun i => (Real.le_norm_self _).trans ((hK i).trans_eq ?_)⟩
    rw [Real.norm_of_nonneg (hC0 i).le]

/-- **Weights.**  Over the complement of a link with an arc every sequence of cylinder functions
whose curves agree near the base disc gives a Banach space of tame perturbations with all large
weights. -/
theorem exists_forall_isTameSpace (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hF : ∀ i, ∃ (l : ℕ) (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder Γ.complement q h μ ∧
      (∃ r > 0, ∀ j j' τ y, |τ| ≤ r → ‖y‖ ≤ 1 → q j τ y = q j' τ y) ∧
      F i = cylinderFunctional q h μ) :
    ∃ C₀ : ℕ → ℝ, ∀ C : ℕ → ℝ, (∀ i, C₀ i ≤ C i) → IsTameSpace Γ.complement G A₀ F C := by
  choose l q h μ hq hr hF using hF
  refine exists_forall_isTameSpace_of_eventually (fun i => ⟨hq i, hF i⟩) fun i m => ?_
  obtain ⟨r, hr, hqr⟩ := hr i
  exact (hq i).eventually_isCylinderSize Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
    (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    (fun x hx => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).det_pos) hA.1 hr hqr m

end SingularInstanton
