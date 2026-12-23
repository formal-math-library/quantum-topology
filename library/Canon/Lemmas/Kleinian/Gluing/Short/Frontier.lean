/-
The limit subdomain fills the limit domain.
-/
import Canon.Lemmas.Kleinian.Gluing.Short.Generators
import Canon.Lemmas.Kleinian.Gluing.Short.PairObstruction
import Canon.Lemmas.Kleinian.Gluing.Short.DegenerateLimit
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The limit subdomain fills the limit domain

Suppose a frontier point `c` of the limit subdomain lies in the limit domain, nearest to an inner
point.  Along the segment to `c` either infinitely many points are thick or all are eventually
thin.  In the first case the packing gives limit transformations that crush an open set onto `c`;
composed with one of the pair they fix points near `c`.  In the second case the thin elements
commute with one of them, and their limits, normalised, converge to a matrix that commutes with
it and fixes `c`; so that one fixes `c`, or the limits come close to `±1`.  All three are
impossible.

## Main results

* `Kleinian.Gluing.ShortLimit.image_domain_subset`: the statement.
-/

open Complex Metric Set Filter Topology Matrix Kleinian.Deformation Kleinian.Univalent
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A normalised limit of maps that carry `z j → z` to points tending to `w` satisfies the linear
equation of carrying `z` to `w`. -/
theorem eq_mul_of_tendsto_normalised {M : ℕ → SL(2, ℂ)} {t : ℕ → ℝ}
    {N : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : ∀ p q, Tendsto (fun j => (t j : ℂ) * M j p q) atTop (𝓝 (N p q)))
    {z : ℕ → ℂ} {z₀ w : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hden : ∀ j, M j 1 0 * z j + M j 1 1 ≠ 0)
    (hw : Tendsto (fun j => moebiusMap (M j) (z j)) atTop (𝓝 w)) :
    N 0 0 * z₀ + N 0 1 = w * (N 1 0 * z₀ + N 1 1) := by
  refine tendsto_nhds_unique (((hN 0 0).mul hz).add (hN 0 1))
    ((hw.mul (((hN 1 0).mul hz).add (hN 1 1))).congr fun j => ?_)
  rw [moebiusMap, div_mul_eq_mul_div, div_eq_iff (hden j)]
  ring

/-- If a matrix `N` commutes with `Y`, has the eigenvector `(c, 1)` and `Y` does not, then `N` is
scalar. -/
theorem eq_smul_one_of_commute {N Y : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : N * Y = Y * N) {c : ℂ}
    (hN : N 0 0 * c + N 0 1 = c * (N 1 0 * c + N 1 1))
    (hY : Y 0 0 * c + Y 0 1 ≠ c * (Y 1 0 * c + Y 1 1)) :
    N = (N 1 0 * c + N 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e := fun i j => congrFun (congrFun hcomm i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  have hne : Y 0 0 * c + Y 0 1 - c * (Y 1 0 * c + Y 1 1) ≠ 0 := sub_ne_zero.2 hY
  have h10 : N 1 0 = 0 := (mul_eq_zero.1 (show N 1 0 *
      (Y 0 0 * c + Y 0 1 - c * (Y 1 0 * c + Y 1 1)) = 0 by
    linear_combination c * e 1 0 + e 1 1 + Y 1 0 * hN)).resolve_right hne
  have h00 : N 0 0 = N 1 1 := sub_eq_zero.1 ((mul_eq_zero.1 (show (N 0 0 - N 1 1) *
      (Y 0 0 * c + Y 0 1 - c * (Y 1 0 * c + Y 1 1)) = 0 by
    linear_combination c * e 0 0 + e 0 1 + (Y 0 0 - (Y 1 0 * c + Y 1 1)) * hN +
      c * (Y 0 0 * c + Y 0 1 - c * (Y 1 0 * c + Y 1 1)) * h10)).resolve_right hne)
  have h01 : N 0 1 = 0 := by linear_combination hN + c ^ 2 * h10 - c * h00
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h00, h01]

/-- The inverse of an injective chart, as a point of the half-plane. -/
theorem exists_continuousOn_preimage {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (ball 0 1))
    (hKi : InjOn K (ball 0 1)) :
    ∃ P : ℂ → ℍ, ContinuousOn P (K '' ball 0 1) ∧
      ∀ z ∈ K '' ball 0 1, K (discCoord UpperHalfPlane.I (P z)) = z := by
  set P : ℂ → ℍ := fun z => UpperHalfPlane.ofComplex
    (discChart UpperHalfPlane.I (Function.invFunOn K (ball 0 1) z)) with hP
  have hmem : ∀ z ∈ K '' ball 0 1, Function.invFunOn K (ball 0 1) z ∈ ball (0 : ℂ) 1 :=
    fun z hz => Function.invFunOn_mem hz
  refine ⟨P, ?_, fun z hz => ?_⟩
  · have hc : ContinuousOn (discChart UpperHalfPlane.I) (ball 0 1) := fun u hu =>
      (hasDerivAt_discChart _ (mem_ball_zero_iff.1 hu)).continuousAt.continuousWithinAt
    refine fun z hz => ContinuousAt.comp_continuousWithinAt ?_
      (hc.comp (Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hK hKi).continuousOn
        (fun z hz => hmem z hz) z hz)
    exact UpperHalfPlane.ofComplex.continuousAt
      (by simpa [UpperHalfPlane.ofComplex] using mapsTo_discChart _ (hmem z hz))
  · obtain ⟨σ, hσ⟩ := exists_discCoord_eq UpperHalfPlane.I (hmem z hz)
    rw [hP]
    simp only
    rw [← hσ, discChart_discCoord, UpperHalfPlane.ofComplex_apply, hσ]
    exact Function.invFunOn_eq hz

/-- Points of bounded distance from points with images tending to a point outside the image have
images tending to it. -/
theorem tendsto_chart_of_dist_le {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (ball 0 1))
    (hKi : InjOn K (ball 0 1)) {τ σ : ℕ → ℍ} {c : ℂ} (hc : c ∉ K '' ball 0 1)
    (hτ : Tendsto (fun j => K (discCoord UpperHalfPlane.I (τ j))) atTop (𝓝 c)) {R : ℝ}
    (hσ : ∀ j, dist (σ j) (τ j) ≤ R) :
    Tendsto (fun j => K (discCoord UpperHalfPlane.I (σ j))) atTop (𝓝 c) := by
  obtain ⟨C, hC, hgrow⟩ := exists_forall_le (Real.tanh_lt_one (R / 2))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hτ).const_mul (C * 320 + 1)))
  obtain ⟨hd, hi, him⟩ := pointChart_spec hK hKi (τ j)
  have hscale : ‖deriv (pointChart K (τ j)) 0‖ ≤
      320 * dist (K (discCoord UpperHalfPlane.I (τ j))) c := by
    by_contra! hlt
    refine hc (him.subset (ball_subset_image hd hi ?_))
    rw [mem_ball, pointChart_zero, dist_comm]
    linarith
  have hu : ‖discCoord (τ j) (σ j)‖ ≤ Real.tanh (R / 2) :=
    norm_discCoord_le (by rw [dist_comm]; exact hσ j)
  have h3 := (hgrow _ hd hi _ (mem_closedBall_zero_iff.2 hu)).2.2
  rw [pointChart_discCoord, pointChart_zero] at h3
  have h4 : C * ‖deriv (pointChart K (τ j)) 0‖ * ‖discCoord (τ j) (σ j)‖ ≤
      C * (320 * dist (K (discCoord UpperHalfPlane.I (τ j))) c) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hscale hC.le) (hu.trans (Real.tanh_lt_one _).le)
      (norm_nonneg _) (by positivity)
  rw [← dist_eq_norm] at h3
  linarith [dist_triangle (K (discCoord UpperHalfPlane.I (σ j)))
    (K (discCoord UpperHalfPlane.I (τ j))) c]

namespace ShortLimit

variable {C : ℝ → ℝ} {η : ℕ → ℝ} {L : ℝ} {Γ G : ℕ → Subgroup SL(2, ℂ)}
  [∀ n, MulAction (G n) ℍ] {k f φ μ : ℕ → ℂ → ℂ} {K F Φ : ℂ → ℂ} {a b : ∀ n, G n}
  {l : Ultrafilter ℕ}

/-- Limit transformations that crush an open set onto a point of the limit domain are impossible. -/
theorem false_of_crushing (h : ShortLimit C η L Γ G k f φ μ K F Φ a b)
    (hl : (l : Filter ℕ) ≤ atTop) {x : ℕ → ℕ → SL(2, ℂ)} (hx : ∀ j n, x j n ∈ Γ n)
    {M : ℕ → SL(2, ℂ)} (hM : ∀ j, Tendsto (x j) l (𝓝 (M j))) {O : Set ℂ} (hO : IsOpen O)
    (hne : O.Nonempty) {c : ℂ} (hc : c ∈ F '' ball 0 1)
    (hden : ∀ j, ∀ z ∈ O, M j 1 0 * z + M j 1 1 ≠ 0)
    (hlim : ∀ z ∈ O, Tendsto (fun j => moebiusMap (M j) z) atTop (𝓝 c)) : False := by
  obtain ⟨ns, t, N, hns, ht, hN0, hN⟩ := exists_subseq_normalised M
  have hline : ∀ z ∈ O, N 0 0 * z + N 0 1 = c * (N 1 0 * z + N 1 1) := fun z hz =>
    eq_mul_of_tendsto_normalised (M := fun j => M (ns j)) hN (tendsto_const_nhds (x := z))
      (fun j => hden _ z hz) ((hlim z hz).comp hns.tendsto_atTop)
  obtain ⟨z₁, hz₁⟩ := hne
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO z₁ hz₁
  have hz₂ : z₁ + ((ρ / 2 : ℝ) : ℂ) ∈ O :=
    hρO (by simp [dist_eq_norm, abs_of_pos hρ]; linarith)
  have h00 : N 0 0 = c * N 1 0 := by
    have h1 := hline z₁ hz₁
    have h2 := hline _ hz₂
    refine mul_right_cancel₀ (b := ((ρ / 2 : ℝ) : ℂ)) (by simp [hρ.ne']) ?_
    linear_combination h2 - h1
  have h01 : N 0 1 = c * N 1 1 := by linear_combination hline z₁ hz₁ - z₁ * h00
  -- compose with a limit of the pair or with one, to move the kernel off `c`
  obtain ⟨y, Y, hy, hyY, hYne⟩ : ∃ (y : ℕ → SL(2, ℂ)) (Y : SL(2, ℂ)), (∀ n, y n ∈ Γ n) ∧
      Tendsto y l (𝓝 Y) ∧
      N 1 0 * (Y 0 0 * c + Y 0 1) + N 1 1 * (Y 1 0 * c + Y 1 1) ≠ 0 := by
    by_cases hker : N 1 0 * c + N 1 1 = 0
    · obtain ⟨g, Y, -, hY, hYc⟩ := h.exists_move hl c
      refine ⟨_, Y, fun n => h.le n (g n).2, hY, fun e => ?_⟩
      have h10 : N 1 0 ≠ 0 := fun e0 => hN0 <| by
        have e1 : N 1 1 = 0 := by simpa [e0] using hker
        ext p q
        fin_cases p <;> fin_cases q <;> simp [h00, h01, e0, e1]
      exact hYc (mul_left_cancel₀ h10 (by linear_combination e - (Y 1 0 * c + Y 1 1) * hker))
    · exact ⟨fun _ => 1, 1, fun n => (Γ n).one_mem, tendsto_const_nhds, by simpa using hker⟩
  set Q : ℕ → SL(2, ℂ) := fun j => M (ns j) * Y
  obtain ⟨p, hp, hfix⟩ := exists_tendsto_fixedPoint (Q := Q) (t := t)
    (N := N * Y.val) ht
    (fun i q => by
      simp only [Q, Hyperbolic.Jorgensen.mul_apply_two, mul_add, ← mul_assoc, Matrix.mul_apply,
        Fin.sum_univ_two]
      exact ((hN i 0).mul_const _).add ((hN i 1).mul_const _))
    (y := c) (by simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]; ring)
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]; ring)
    (fun e => hYne (by
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
      linear_combination e))
  obtain ⟨j, ⟨hpd, hpf, hQ1, -⟩, hpF⟩ := (hfix.and (hp.eventually
    ((isOpen_image_ball h.differentiableOn_domain h.injOn_domain).mem_nhds hc))).exists
  exact h.moebiusMap_ne_self hl (x := fun n => x (ns j) n * y n)
    (fun n => (Γ n).mul_mem (hx _ n) (hy n)) ((hM _).mul hyY) hQ1 hpF hpd hpf

/-- **The limit subdomain fills the limit domain.**  The hypotheses are those of
`closure_eq_top`: small displacements commute and the packing number is at most `N`. -/
theorem image_domain_subset (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ}
    (hmarg : ∀ n (τ : ℍ) (g g' : G n), dist τ (g • τ) < 2 * δ → dist τ (g' • τ) < 2 * δ →
      Commute g g')
    (hpack : ∀ n, ∀ s : Finset ℍ, (∀ x ∈ s, ∀ g : G n, g ≠ 1 → δ ≤ dist x (g • x)) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : G n, δ ≤ dist x (g • y)) → s.card ≤ N) :
    F '' ball 0 1 ⊆ K '' ball 0 1 := by
  classical
  have hKd := h.differentiableOn_chart
  have hU : IsOpen (K '' ball 0 1) := isOpen_image_ball hKd h.injOn_chart
  have hV : IsOpen (F '' ball 0 1) := isOpen_image_ball h.differentiableOn_domain h.injOn_domain
  refine ((convex_ball 0 1).isPreconnected.image F
    h.differentiableOn_domain.continuousOn).subset_of_closure_inter_subset hU
    ⟨0, ⟨0, mem_ball_self one_pos, h.chart_zero_eq.2⟩, ⟨0, mem_ball_self one_pos, h.chart_zero_eq.1⟩⟩
    fun y hy => ?_
  by_contra hyU
  -- a nearest frontier point and the segment to it
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV y hy.2
  obtain ⟨x₀, hx₀U, hx₀⟩ := Metric.mem_closure_iff.1 hy.1 (ρ / 2) (half_pos hρ)
  obtain ⟨c, hcU, hcd⟩ := hU.isClosed_compl.exists_infDist_eq_dist ⟨y, hyU⟩ x₀
  have hcV : c ∈ F '' ball 0 1 := by
    refine hρV (mem_ball.2 ?_)
    have h1 : dist x₀ c ≤ dist x₀ y := hcd ▸ infDist_le_dist_of_mem hyU
    linarith [dist_triangle c x₀ y, dist_comm x₀ y, dist_comm x₀ c]
  set z : ℝ → ℂ := fun t => x₀ + (t : ℂ) * (c - x₀) with hz
  have hzU : ∀ t ∈ Ico (0 : ℝ) 1, z t ∈ K '' ball 0 1 := fun t ht => by
    by_contra hnot
    have h1 := infDist_le_dist_of_mem (x := x₀) (show z t ∈ (K '' ball 0 1)ᶜ from hnot)
    have hne : 0 < dist x₀ c := dist_pos.2 fun e => hcU (e ▸ hx₀U)
    rw [hcd, dist_eq_norm x₀ (z t), hz] at h1
    simp only [sub_add_cancel_left, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg ht.1] at h1
    rw [← dist_eq_norm, dist_comm c] at h1
    nlinarith [ht.2]
  obtain ⟨P, hPc, hP⟩ := exists_continuousOn_preimage hKd h.injOn_chart
  have hzc : Continuous z := continuous_const.add
    (Complex.continuous_ofReal.mul continuous_const)
  have hτc : ContinuousOn (fun t => P (z t)) (Ico 0 1) := hPc.comp hzc.continuousOn hzU
  have hzlim : ∀ {t : ℕ → ℝ}, Tendsto t atTop (𝓝 1) → (∀ j, t j ∈ Ico (0 : ℝ) 1) →
      Tendsto (fun j => K (discCoord UpperHalfPlane.I (P (z (t j))))) atTop (𝓝 c) :=
    fun {t} ht hmem => by
      have h1 : z 1 = c := by simp [hz]
      exact (h1 ▸ (hzc.tendsto 1).comp ht).congr fun j => (hP _ (hzU _ (hmem j))).symm
  set l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hiso := fun n => (h.disc n).isIsometricSMul
  let Thick : ℍ → Prop := fun τ =>
    ∀ᶠ n in (l : Filter ℕ), ∀ g : G n, g ≠ 1 → δ ≤ dist τ (g • τ)
  -- an element which nearly takes one point to another moves the base point boundedly
  have hbase : ∀ n (g : G n) (σ σ' : ℍ), dist (g • σ) σ' ≤ δ →
      dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤
        dist UpperHalfPlane.I σ' + δ + dist UpperHalfPlane.I σ := fun n g σ σ' hd => by
    have := hiso n
    have h1 := dist_triangle4 UpperHalfPlane.I σ' (g • σ) (g • UpperHalfPlane.I)
    rw [dist_smul, dist_comm σ UpperHalfPlane.I, dist_comm σ' (g • σ)] at h1
    linarith
  by_cases hA : ∀ m : ℕ, ∃ t ∈ Ico (1 - 1 / ((m : ℝ) + 1)) 1, Thick (P (z t))
  · choose t ht hthick using hA
    have ht0 : ∀ j, t j ∈ Ico (0 : ℝ) 1 := fun j => by
      refine ⟨le_trans ?_ (ht j).1, (ht j).2⟩
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have ht1 : Tendsto t atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1)
        tendsto_const_nhds (fun j => (ht j).1) (fun j => (ht j).2.le)
    set τ : ℕ → ℍ := fun j => P (z (t j))
    let Rel : ℕ → ℕ → Prop := fun i j =>
      ∀ᶠ n in (l : Filter ℕ), ∃ g : G n, dist (g • τ i) (τ j) < δ
    have hsymm : ∀ i j, Rel i j → Rel j i := fun i j hij => hij.mono fun n ⟨g, hg⟩ => by
      have := hiso n
      exact ⟨g⁻¹, by rwa [← dist_smul g, smul_inv_smul, dist_comm]⟩
    have hrefl : ∀ i, Rel i i := fun i => .of_forall fun n => ⟨1, by simpa using hδ⟩
    let PS : Finset ℕ → Prop := fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Rel i j
    have hle : ∀ S, PS S → S.card ≤ N := by
      intro S hS
      have hev : ∀ᶠ n in (l : Filter ℕ), (∀ i ∈ S, ∀ g : G n, g ≠ 1 → δ ≤ dist (τ i) (g • τ i)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ g : G n, δ ≤ dist (g • τ i) (τ j) := by
        refine ((S.eventually_all).2 fun i _ => hthick i).and
          ((S.eventually_all).2 fun i hi => (S.eventually_all).2 fun j hj => ?_)
        by_cases hij : i = j
        · exact .of_forall fun n e => absurd hij e
        · exact (Ultrafilter.eventually_not.2 (hS i hi j hj hij)).mono fun n hn _ g =>
            not_lt.1 fun e => hn ⟨g, e⟩
      obtain ⟨n, hn1, hn2⟩ := hev.exists
      have hinj : InjOn τ S := fun i hi j hj e => by_contra fun hij => by
        have h1 := hn2 i hi j hj hij 1
        rw [one_smul, e, dist_self] at h1
        linarith
      rw [← Finset.card_image_of_injOn hinj]
      refine hpack n _ (fun x hx => ?_) fun x hx x' hx' hne g => ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact hn1 i hi
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx'
        rw [dist_comm]
        exact hn2 j hj i hi (fun e => hne (by rw [e])) g
    have hP0 : PS ∅ := by simp [PS]
    obtain ⟨S, hS, hSn⟩ := Nat.findGreatest_spec
      (P := fun m => ∃ S, PS S ∧ S.card = m) (hle _ hP0) ⟨_, hP0, rfl⟩
    have hcov : ∀ j, ∃ i ∈ S, Rel i j := by
      intro j
      by_contra! hno
      have hjS : j ∉ S := fun hj => hno j hj (hrefl j)
      have hPins : PS (insert j S) := by
        intro i hi i' hi' hne
        rcases Finset.mem_insert.1 hi with e | hi <;> rcases Finset.mem_insert.1 hi' with e' | hi'
        · exact absurd (e.trans e'.symm) hne
        · exact fun hr => hno i' hi' (hsymm _ _ (e ▸ hr))
        · exact e' ▸ hno i hi
        · exact hS i hi i' hi' hne
      have := Nat.le_findGreatest (P := fun m => ∃ S, PS S ∧ S.card = m) (hle _ hPins)
        ⟨_, hPins, rfl⟩
      rw [← hSn, Finset.card_insert_of_notMem hjS] at this
      omega
    obtain ⟨i, -, hinf⟩ : ∃ i ∈ S, ∃ᶠ j in atTop, Rel i j := by
      by_contra! hno
      obtain ⟨j, hj⟩ := ((S.eventually_all).2 hno).exists
      obtain ⟨i, hi, hij⟩ := hcov j
      exact hj i hi hij
    obtain ⟨ns, hns, hrel⟩ := extraction_of_frequently_atTop hinf
    have hg : ∀ j, ∃ g : ∀ n, G n,
        ∀ᶠ n in (l : Filter ℕ), dist (g n • τ i) (τ (ns j)) ≤ δ := fun j =>
      ⟨fun n => if e : ∃ g : G n, dist (g • τ i) (τ (ns j)) < δ then e.choose else 1,
        (hrel j).mono fun n e => by simp only [dif_pos e]; exact e.choose_spec.le⟩
    choose g hg using hg
    choose M hM hM' using fun j => h.exists_limit hl (g := g j)
      (R := dist UpperHalfPlane.I (τ (ns j)) + δ + dist UpperHalfPlane.I (τ i))
      ((hg j).mono fun n hn => hbase n _ _ _ hn)
    have hopen : IsOpen (K '' ball 0 1 ∩ P ⁻¹' ball (τ i) 1) :=
      hPc.isOpen_inter_preimage hU isOpen_ball
    refine h.false_of_crushing hl (x := fun j n => (g j n : SL(2, ℂ)))
      (fun j n => h.le n (g j n).2) hM hopen
      ⟨_, hzU _ (ht0 i), mem_ball_self one_pos⟩ hcV (fun j w hw => ?_) fun w hw => ?_
    · obtain ⟨τ', -, hd, -⟩ := hM' j (P w)
      rwa [hP w hw.1] at hd
    · choose σ hσ _ hMσ using fun j => hM' j (P w)
      simp only [hP w hw.1] at hMσ
      simp only [hMσ]
      refine tendsto_chart_of_dist_le hKd h.injOn_chart hcU
        ((hzlim ht1 ht0).comp hns.tendsto_atTop) (R := 1 + δ) fun j => ?_
      refine le_of_tendsto ((hσ j).dist tendsto_const_nhds) ((hg j).mono fun n hn => ?_)
      have := hiso n
      have h1 := dist_triangle (g j n • P w) (g j n • τ i) (τ (ns j))
      rw [dist_smul] at h1
      have h2 := mem_ball.1 hw.2
      show dist (g j n • P w) (τ (ns j)) ≤ 1 + δ
      linarith
  · push Not at hA
    obtain ⟨m, hm⟩ := hA
    set t₀ : ℝ := 1 - 1 / ((m : ℝ) + 1)
    have ht₀ : t₀ ∈ Ico (0 : ℝ) 1 := by
      refine ⟨?_, by simp only [t₀, sub_lt_self_iff]; positivity⟩
      simp only [t₀]
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hsub : Ico t₀ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico ht₀.1 le_rfl
    -- the thin elements along the segment
    have hg : ∀ t : Ico t₀ 1, ∃ g : ∀ n, G n, ∀ᶠ n in (l : Filter ℕ),
        g n ≠ 1 ∧ dist (P (z t)) (g n • P (z t)) ≤ δ ∧ dist (P (z t)) (g n • P (z t)) < δ := by
      intro t
      refine ⟨fun n => if e : ∃ g : G n, g ≠ 1 ∧ dist (P (z t)) (g • P (z t)) < δ then e.choose
        else 1, (Ultrafilter.eventually_not.2 (hm t t.2)).mono fun n hn => ?_⟩
      simp only [not_forall, not_le, exists_prop] at hn
      simp only [dif_pos hn]
      exact ⟨hn.choose_spec.1, hn.choose_spec.2.le, hn.choose_spec.2⟩
    choose g hg using hg
    have hcomm : ∀ s t : Ico t₀ 1, dist (P (z s)) (P (z t)) < δ / 2 →
        ∀ᶠ n in (l : Filter ℕ), Commute (g s n) (g t n) := fun s t hst => by
      filter_upwards [hg s, hg t] with n hs ht
      have := hiso n
      refine hmarg n (P (z t)) _ _ ?_ (by linarith [ht.2.2])
      have h1 := dist_triangle4 (P (z t)) (P (z s)) (g s n • P (z s)) (g s n • P (z t))
      rw [dist_smul] at h1
      linarith [hs.2.2, dist_comm (P (z s)) (P (z t))]
    set o : Ico t₀ 1 := ⟨t₀, le_rfl, ht₀.2⟩
    have hall : ∀ t : Ico t₀ 1, ∀ᶠ n in (l : Filter ℕ), Commute (g t n) (g o n) := by
      have : PreconnectedSpace (Ico t₀ (1 : ℝ)) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
      have hc : Continuous fun t : Ico t₀ 1 => P (z t) :=
        (hτc.mono hsub).domRestrict
      have hev : ∀ t : Ico t₀ 1, ∀ᶠ s in 𝓝 t,
          ((∀ᶠ n in (l : Filter ℕ), Commute (g s n) (g o n)) ↔
            ∀ᶠ n in (l : Filter ℕ), Commute (g t n) (g o n)) := fun t => by
        filter_upwards [hc.continuousAt.eventually (ball_mem_nhds _ (half_pos hδ))] with s hs
        have hst := hcomm s t hs
        constructor <;> intro hso
        · filter_upwards [hst, hso, hg s] with n a b c
          exact commute_trans_of_torsionFree (h.torsionFree n) (h.le n) c.1 a.symm b
        · filter_upwards [hst, hso, hg t] with n a b c
          exact commute_trans_of_torsionFree (h.torsionFree n) (h.le n) c.1 a b
      have hcl : IsClopen {t : Ico t₀ 1 | ∀ᶠ n in (l : Filter ℕ), Commute (g t n) (g o n)} :=
        ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun t ht =>
            (hev t).mono fun s hs e => ht (hs.1 e)),
          isOpen_iff_eventually.2 fun t ht => (hev t).mono fun s hs => hs.2 ht⟩
      exact fun t =>
        eq_univ_iff_forall.1 (hcl.eq_univ ⟨o, .of_forall fun n => Commute.refl _⟩) t
    choose M hM hM' using fun t : Ico t₀ 1 => h.exists_limit hl (g := g t)
      (R := dist UpperHalfPlane.I (P (z t)) + δ + dist UpperHalfPlane.I (P (z t)))
      ((hg t).mono fun n hn => hbase n _ _ _ (by rw [dist_comm]; exact hn.2.1))
    have hne : ∀ t, ∀ᶠ n in (l : Filter ℕ), (g t n : SL(2, ℂ)) ≠ 1 := fun t =>
      (hg t).mono fun n hn e => hn.1 (Subtype.ext e)
    have hMcomm : ∀ t, M t * M o = M o * M t := fun t =>
      tendsto_nhds_unique_of_eventuallyEq ((hM t).mul (hM o)) ((hM o).mul (hM t))
        ((hall t).mono fun n hn => congrArg Subtype.val hn.eq)
    -- points of the segment tending to its end
    have hts : ∀ j : ℕ, 1 - (1 - t₀) / ((j : ℝ) + 1) ∈ Ico t₀ 1 := fun j => by
      have h1 : 0 < 1 - t₀ := sub_pos.2 ht₀.2
      have h2 : (1 - t₀) / ((j : ℝ) + 1) ≤ 1 - t₀ :=
        div_le_self h1.le (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
      exact ⟨by linarith, sub_lt_self _ (by positivity)⟩
    set s : ℕ → Ico t₀ 1 := fun j => ⟨_, hts j⟩
    have hs1 : Tendsto (fun j => (s j : ℝ)) atTop (𝓝 1) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t₀)).const_sub 1
      rw [mul_zero, sub_zero] at this
      exact this.congr fun j => by simp only [s]; ring
    have hslim := hzlim hs1 fun j => hsub (s j).2
    choose σ hσ hσd hMσ using fun j => hM' (s j) (P (z (s j)))
    simp only [hP _ (hzU _ (hsub (s _).2))] at hσd hMσ
    have hσlim : Tendsto (fun j => moebiusMap (M (s j)) (z (s j))) atTop (𝓝 c) := by
      simp only [hMσ]
      refine tendsto_chart_of_dist_le hKd h.injOn_chart hcU hslim (R := δ) fun j => ?_
      exact le_of_tendsto ((hσ j).dist tendsto_const_nhds)
        ((hg (s j)).mono fun n hn => (dist_comm _ _).trans_le hn.2.1)
    obtain ⟨ns, t, N₀, hns, ht, hN0, hN⟩ := exists_subseq_normalised fun j => M (s j)
    have hzs : Tendsto (fun j => z (s j)) atTop (𝓝 c) :=
      hslim.congr fun j => hP _ (hzU _ (hsub (s j).2))
    have hNc := eq_mul_of_tendsto_normalised (M := fun j => M (s (ns j))) hN
      (hzs.comp hns.tendsto_atTop) (fun j => hσd (ns j)) (hσlim.comp hns.tendsto_atTop)
    by_cases hoc : M o 0 0 * c + M o 0 1 = c * (M o 1 0 * c + M o 1 1)
    · have hden : M o 1 0 * c + M o 1 1 ≠ 0 := fun e => by
        have h0 : M o 0 0 * c + M o 0 1 = 0 := by rw [hoc, e, mul_zero]
        exact one_ne_zero (show (1 : ℂ) = 0 by
          linear_combination M o 0 0 * e - M o 1 0 * h0 - det_entries (M o))
      exact h.moebiusMap_ne_self hl (fun n => h.le n (g o n).2) (hM o)
        (h.ne_one_of_tendsto hl (fun n => h.le n (g o n).2) (hne o) (hM o)) hcV hden
        (by rw [moebiusMap, div_eq_iff hden]; exact hoc)
    · have hcommN : N₀ * (M o).val = (M o).val * N₀ := by
        ext p q
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        refine tendsto_nhds_unique (((hN p 0).mul_const _).add ((hN p 1).mul_const _))
          ((((hN 0 q).const_mul _).add ((hN 1 q).const_mul _)).congr fun j => ?_)
        have e := congrArg (fun g : SL(2, ℂ) => g p q) (hMcomm (s (ns j)))
        simp only [Hyperbolic.Jorgensen.mul_apply_two] at e
        linear_combination -(t j : ℂ) * e
      have hscal := eq_smul_one_of_commute hcommN hNc hoc
      set lam := N₀ 1 0 * c + N₀ 1 1
      have hlam : lam ≠ 0 := fun e => hN0 (by rw [hscal, e, zero_smul])
      have ht2 : Tendsto (fun j => ((t j : ℂ)) ^ 2) atTop (𝓝 (lam ^ 2)) := by
        have hdet := ((hN 0 0).mul (hN 1 1)).sub ((hN 0 1).mul (hN 1 0))
        have hval : N₀ 0 0 * N₀ 1 1 - N₀ 0 1 * N₀ 1 0 = lam ^ 2 := by
          rw [hscal]; simp; ring
        rw [hval] at hdet
        refine hdet.congr fun j => ?_
        linear_combination (t j : ℂ) ^ 2 * det_entries (M (s (ns j)))
      have htl : Tendsto (fun j => (t j : ℂ)) atTop (𝓝 (‖lam‖ : ℂ)) := by
        refine (continuous_ofReal.tendsto _).comp ?_
        have h1 := (Real.continuous_sqrt.tendsto _).comp ht2.norm
        rw [norm_pow, Real.sqrt_sq (norm_nonneg _)] at h1
        refine h1.congr fun j => ?_
        simp [Real.sqrt_sq (ht j).le]
      have hnl : (‖lam‖ : ℂ) ≠ 0 := by simpa using hlam
      have he : lam / (‖lam‖ : ℂ) = 1 ∨ lam / (‖lam‖ : ℂ) = -1 := by
        refine sq_eq_one_iff.1 ?_
        rw [div_pow, tendsto_nhds_unique ht2 (htl.pow 2), div_self (pow_ne_zero 2 hnl)]
      refine h.false_of_near hl (x := fun j n => (g (s (ns j)) n : SL(2, ℂ)))
        (fun j n => h.le n (g (s (ns j)) n).2) (fun j => hne _) (M := fun j => M (s (ns j)))
        (fun j => hM _) he fun p q => ?_
      have h1 := (hN p q).div htl hnl
      rw [hscal, Matrix.smul_apply, smul_eq_mul, mul_div_right_comm] at h1
      refine h1.congr fun j => ?_
      simp [mul_div_cancel_left₀, (ht j).ne']

end ShortLimit

end Kleinian.Gluing
