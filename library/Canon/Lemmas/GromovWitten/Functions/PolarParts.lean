/-
Polar parts given by polynomials converge.
-/
import Canon.Lemmas.GromovWitten.Functions.Limit

/-!
# Convergence of polar parts

Polar parts `Q(v / z)` at the marks of model curves converge when the polynomials `Q`, the numbers
`v` and the Taylor coefficients of the coordinates `z` do, also to `v = 0`, where there is no pole.
Only finitely many Taylor coefficients of the coordinates matter.

## Main definitions

* `GromovWitten.taylorCoord`: the coordinate with given Taylor coefficients.

## Main results

* `GromovWitten.exists_polarPartsTendsto`.
* `GromovWitten.differentiableAt_polarPart_sub`, `GromovWitten.IsPolarFunction.taylorCoord`: polar
  parts see only finitely many Taylor coefficients of the coordinates.
-/

open Set Metric Filter Topology Function Asymptotics
open scoped Manifold
open StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs

noncomputable section

namespace GromovWitten

/-- The polynomial in `ζ - x` of degree `N` with coefficients `c 1`, …, `c N`. -/
def taylorCoord (N : ℕ) (c : ℕ → ℂ) (x ζ : ℂ) : ℂ :=
  (ζ - x) * ∑ j ∈ Finset.range N, c (j + 1) * (ζ - x) ^ j

/-- The polynomial depends continuously on everything. -/
theorem continuous_taylorCoord (N : ℕ) :
    Continuous fun q : ((ℕ → ℂ) × ℂ) × ℂ => taylorCoord N q.1.1 q.1.2 q.2 := by
  unfold taylorCoord
  fun_prop

/-- The polynomial is holomorphic. -/
theorem differentiable_taylorCoord (N : ℕ) (c : ℕ → ℂ) (x : ℂ) :
    Differentiable ℂ (taylorCoord N c x) := by
  unfold taylorCoord
  fun_prop

/-- The derivative at the zero is the first coefficient. -/
theorem deriv_taylorCoord {N : ℕ} (hN : 0 < N) (c : ℕ → ℂ) (x : ℂ) :
    deriv (taylorCoord N c x) x = c 1 := by
  obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h : DifferentiableAt ℂ
      (fun ζ => ∑ j ∈ Finset.range (N + 1), c (j + 1) * (ζ - x) ^ j) x := by fun_prop
  refine (((hasDerivAt_id x).sub_const x).mul h.hasDerivAt).deriv.trans ?_
  simp [Finset.sum_range_succ']

/-- Coordinates with nearby coefficients have a single zero in a common ball. -/
theorem exists_taylorCoord_ne_zero {α : Type*} {l : Filter α} {N : ℕ} (hN : 0 < N) {c : α → ℕ → ℂ}
    {c₀ : ℕ → ℂ} (hc : ∀ j, Tendsto (fun a => c a j) l (𝓝 (c₀ j))) (h1 : c₀ 1 ≠ 0) {x : α → ℂ}
    {x₀ : ℂ} (hx : Tendsto x l (𝓝 x₀)) :
    ∃ ρ > 0, (∀ ζ ∈ ball x₀ ρ, ζ ≠ x₀ → taylorCoord N c₀ x₀ ζ ≠ 0) ∧
      ∀ᶠ a in l, ∀ ζ ∈ ball x₀ ρ, ζ ≠ x a → taylorCoord N (c a) (x a) ζ ≠ 0 := by
  set U : ((ℕ → ℂ) × ℂ) × ℂ → ℂ := fun q =>
    ∑ j ∈ Finset.range N, q.1.1 (j + 1) * (q.2 - q.1.2) ^ j with hU
  have hUc : Continuous U := by fun_prop
  have hU0 : U ((c₀, x₀), x₀) ≠ 0 := by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simpa [hU, Finset.sum_range_succ'] using h1
  have hev := hUc.continuousAt.eventually_ne hU0
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, h⟩ := hev
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 hpb
  refine ⟨ρ, hρ, fun ζ hζ hne => mul_ne_zero (sub_ne_zero.2 hne) (h hpa.self_of_nhds (hb hζ)), ?_⟩
  filter_upwards [((tendsto_pi_nhds.2 hc).prodMk_nhds hx).eventually hpa] with a ha ζ hζ hne
    using mul_ne_zero (sub_ne_zero.2 hne) (h ha (hb hζ))

/-- Values of a continuous function at converging parameters converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_of_continuousAt {α X : Type*} [TopologicalSpace X] {l : Filter α}
    {G : X → ℂ → ℂ} {p : α → X} {p₀ : X} (hp : Tendsto p l (𝓝 p₀)) {K : Set ℂ} (hK : IsCompact K)
    (hG : ∀ ζ ∈ K, ContinuousAt (fun q : X × ℂ => G q.1 q.2) (p₀, ζ)) :
    TendstoUniformlyOn (fun a => G (p a)) (G p₀) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hp.eventually (p := fun q => ∀ ζ ∈ K, dist (G p₀ ζ) (G q ζ) < ε)
    (hK.eventually_forall_of_forall_eventually fun ζ hζ => ?_)
  have h1 : ContinuousAt (fun q : X × ℂ => G p₀ q.2) (p₀, ζ) :=
    ContinuousAt.comp (f := fun q : X × ℂ => (p₀, q.2)) (g := fun q : X × ℂ => G q.1 q.2)
      (hG ζ hζ) (by fun_prop)
  exact (h1.dist (hG ζ hζ)).eventually_lt continuousAt_const (by simpa using hε)

/-- Powers of functions with limits differ by no more than the functions. -/
theorem isBigO_pow_sub_pow {α : Type*} {l : Filter α} {A B : α → ℂ} {a b : ℂ}
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) (k : ℕ) :
    (fun x => A x ^ k - B x ^ k) =O[l] fun x => A x - B x := by
  have h1 : (fun x => ∑ i ∈ Finset.range k, A x ^ i * B x ^ (k - 1 - i)) =O[l]
      fun _ => (1 : ℂ) :=
    (tendsto_finsetSum _ fun i _ => (hA.pow i).mul (hB.pow (k - 1 - i))).isBigO_one ℂ
  refine ((isBigO_refl (fun x => A x - B x) l).mul h1).congr (fun x => ?_) fun x => mul_one _
  exact (Commute.all (A x) (B x)).mul_geom_sum₂ k

/-- **Polar parts of order at most `m` see only the Taylor coefficients of the coordinate up to
order `m + 1`.** -/
theorem differentiableAt_polarPart_sub {z z' : ℂ → ℂ} {x : ℂ}
    (hz : ∀ᶠ ζ in 𝓝 x, DifferentiableAt ℂ z ζ) (hz' : ∀ᶠ ζ in 𝓝 x, DifferentiableAt ℂ z' ζ)
    (h0 : z x = 0) (h0' : z' x = 0) (h1 : deriv z x ≠ 0) (h1' : deriv z' x ≠ 0) {m : ℕ}
    (h : (fun ζ => z ζ - z' ζ) =O[𝓝 x] fun ζ => (ζ - x) ^ (m + 2))
    {Q : Polynomial ℂ} (hQ : Q.natDegree ≤ m) (v : ℂ) :
    DifferentiableAt ℂ (fun ζ => polarPart Q v z ζ - polarPart Q v z' ζ) x := by
  -- the quotients of the coordinates by `ζ - x`
  have hlim : ∀ {y : ℂ → ℂ}, (∀ᶠ ζ in 𝓝 x, DifferentiableAt ℂ y ζ) → y x = 0 → deriv y x ≠ 0 →
      Tendsto (fun ζ => (ζ - x) / y ζ) (𝓝[≠] x) (𝓝 (deriv y x)⁻¹) := fun hy hy0 hy1 => by
    have h2 := hasDerivAt_iff_tendsto_slope.1 hy.self_of_nhds.hasDerivAt
    refine (h2.inv₀ hy1).congr fun ζ => ?_
    rw [slope_def_field, hy0, sub_zero, inv_div]
  have hne : ∀ {y : ℂ → ℂ}, (∀ᶠ ζ in 𝓝 x, DifferentiableAt ℂ y ζ) → y x = 0 → deriv y x ≠ 0 →
      ∀ᶠ ζ in 𝓝[≠] x, y ζ ≠ 0 := fun hy hy0 hy1 => by
    have h2 := hy.self_of_nhds.hasDerivAt.eventually_ne (c := 0) hy1
    exact h2
  have hA := (hlim hz h0 h1).const_mul v
  have hB := (hlim hz' h0' h1').const_mul v
  have hxne : ∀ᶠ ζ in 𝓝[≠] x, ζ - x ≠ 0 :=
    eventually_nhdsWithin_of_forall fun ζ hζ => sub_ne_zero.2 hζ
  have hAB : (fun ζ => v * ((ζ - x) / z ζ) - v * ((ζ - x) / z' ζ)) =O[𝓝[≠] x]
      fun ζ => (ζ - x) ^ (m + 1) := by
    have h2 := ((hA.isBigO_one ℂ).mul ((hlim hz' h0' h1').isBigO_one ℂ)).mul
      ((h.mono nhdsWithin_le_nhds).neg_left.mul (isBigO_refl (fun ζ => (ζ - x)⁻¹) (𝓝[≠] x)))
    refine h2.congr' ?_ ?_
    · filter_upwards [hne hz h0 h1, hne hz' h0' h1', hxne] with ζ h₁ h₂ h₃
      field_simp
      ring
    · filter_upwards [hxne] with ζ h₃
      rw [one_mul, one_mul, pow_succ, mul_inv_cancel_right₀ h₃]
  have hk : ∀ k ≤ m, Tendsto (fun ζ => (v / z ζ) ^ k - (v / z' ζ) ^ k) (𝓝[≠] x) (𝓝 0) := by
    intro k hk
    have h2 := ((isBigO_pow_sub_pow hA hB k).trans hAB).mul
      (isBigO_refl (fun ζ => ((ζ - x) ^ k)⁻¹) (𝓝[≠] x))
    have h3 : Tendsto (fun ζ : ℂ => (ζ - x) ^ (m + 1 - k)) (𝓝[≠] x) (𝓝 0) := by
      have : Continuous fun ζ : ℂ => (ζ - x) ^ (m + 1 - k) := by fun_prop
      refine (this.tendsto' x 0 ?_).mono_left nhdsWithin_le_nhds
      rw [sub_self, zero_pow (by omega)]
    refine (IsBigO.trans_tendsto (h2.congr' ?_ ?_) h3)
    · filter_upwards [hxne] with ζ h₃
      rw [← div_eq_mul_inv, sub_div, ← div_pow, ← div_pow]
      congr 2 <;> field_simp
    · filter_upwards [hxne] with ζ h₃
      rw [← div_eq_mul_inv, pow_sub₀ _ h₃ (by omega), div_eq_mul_inv]
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    ?_).differentiableAt
  · filter_upwards [hne hz h0 h1, hne hz' h0' h1', hz.filter_mono nhdsWithin_le_nhds,
      hz'.filter_mono nhdsWithin_le_nhds] with ζ h₁ h₂ h₃ h₄
    have hd : ∀ {y : ℂ → ℂ}, y ζ ≠ 0 → DifferentiableAt ℂ y ζ →
        DifferentiableAt ℂ (polarPart Q v y) ζ := fun hy hy' =>
      Q.differentiable.differentiableAt.comp ζ ((differentiableAt_const v).div hy' hy)
    exact (hd h₁ h₃).sub (hd h₂ h₄)
  · rw [continuousAt_iff_punctured_nhds]
    have h4 : polarPart Q v z x - polarPart Q v z' x = 0 := by simp [polarPart, h0, h0']
    rw [h4]
    have h5 := tendsto_finsetSum (Finset.range (m + 1)) fun k hk' =>
      (hk k (by simpa [Nat.lt_succ_iff] using hk')).const_mul (Q.coeff k)
    simp only [mul_zero, Finset.sum_const_zero] at h5
    refine h5.congr fun ζ => ?_
    simp only [polarPart, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), mul_sub,
      Finset.sum_sub_distrib]

/-- A coordinate and its Taylor polynomial. -/
theorem isBigO_sub_taylorCoord {z : ℂ → ℂ} {x : ℂ} (hz : AnalyticAt ℂ z x) (h0 : z x = 0) (N : ℕ) :
    (fun ζ => z ζ - taylorCoord N (fun j => iteratedDeriv j z x / j.factorial) x ζ) =O[𝓝 x]
      fun ζ => (ζ - x) ^ (N + 1) := by
  have h := (hz.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (N + 1)).comp_tendsto
    ((continuous_sub_right x).tendsto' x 0 (sub_self x))
  refine (h.congr (fun ζ => ?_) fun ζ => rfl).trans (isBigO_of_le _ fun ζ => by simp)
  simp only [comp_apply, add_sub_cancel, FormalMultilinearSeries.partialSum, taylorCoord,
    Finset.mul_sum, FormalMultilinearSeries.ofScalars_apply_eq, Finset.sum_range_succ']
  simp [h0, pow_succ, mul_comm, mul_assoc]

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {α : Type*}
  {w : α → Param F.crit C.nodes n} {w₀ : Param F.crit C.nodes n}

/-- **Polar parts with converging data converge.** -/
theorem exists_polarPartsTendsto {l : Filter α} (hw : Tendsto w l (𝓝 w₀)) {m N : ℕ} (hN : 0 < N)
    {Q : α → Fin n → Polynomial ℂ} {Q₀ : Fin n → Polynomial ℂ} (hm : ∀ a i, (Q a i).natDegree ≤ m)
    (hm₀ : ∀ i, (Q₀ i).natDegree ≤ m)
    (hQ : ∀ i k, Tendsto (fun a => (Q a i).coeff k) l (𝓝 ((Q₀ i).coeff k)))
    {v : α → Fin n → ℂ} {v₀ : Fin n → ℂ} (hv : ∀ i, Tendsto (fun a => v a i) l (𝓝 (v₀ i)))
    {c : α → Fin n → ℕ → ℂ} {c₀ : Fin n → ℕ → ℂ}
    (hc : ∀ i j, Tendsto (fun a => c a i j) l (𝓝 (c₀ i j))) (h1 : ∀ i, c₀ i 1 ≠ 0) :
    ∃ ρ, PolarPartsTendsto l w w₀
      (fun a i => polarPart (Q a i) (v a i) (taylorCoord N (c a i) ((w a).2.2 i)))
      (fun i => polarPart (Q₀ i) (v₀ i) (taylorCoord N (c₀ i) (w₀.2.2 i))) ρ := by
  have hx : ∀ i, Tendsto (fun a => (w a).2.2 i) l (𝓝 (w₀.2.2 i)) := fun i =>
    ((by fun_prop : Continuous fun v : Param F.crit C.nodes n => v.2.2 i).tendsto w₀).comp hw
  choose r hr h₀ h using fun i => exists_taylorCoord_ne_zero hN (hc i) (h1 i) (hx i)
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ i, ρ ≤ r i := by
    rcases isEmpty_or_nonempty (Fin n) with h' | h'
    · exact ⟨1, one_pos, fun i => h'.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min r
      exact ⟨r i, hr i, hi⟩
  have hd : ∀ {Q : Polynomial ℂ} {v x : ℂ} {c : ℕ → ℂ} {S : Set ℂ},
      (∀ ζ ∈ S, taylorCoord N c x ζ ≠ 0) →
        DifferentiableOn ℂ (polarPart Q v (taylorCoord N c x)) S := fun hS => by
    unfold polarPart
    exact (Polynomial.differentiable _).comp_differentiableOn ((differentiableOn_const _).div
      (differentiable_taylorCoord N _ _).differentiableOn hS)
  refine ⟨min ρ 1, hw, lt_min hρ one_pos, min_le_right _ _, fun i => ?_, fun i => ?_,
    fun i K hKs hK => ?_⟩
  · filter_upwards [h i] with a ha
    exact hd fun ζ hζ => ha ζ (ball_subset_ball ((min_le_left _ _).trans (hρr i)) hζ.1) hζ.2
  · exact hd fun ζ hζ => h₀ i ζ (ball_subset_ball ((min_le_left _ _).trans (hρr i)) hζ.1) hζ.2
  · -- all data together are a parameter of a continuous function
    have hp := (tendsto_pi_nhds.2 (hQ i)).prodMk_nhds ((hv i).prodMk_nhds
      ((tendsto_pi_nhds.2 (hc i)).prodMk_nhds (hx i)))
    set G : (ℕ → ℂ) × ℂ × (ℕ → ℂ) × ℂ → ℂ → ℂ := fun q ζ => ∑ k ∈ Finset.range (m + 1),
      q.1 k * (q.2.1 / taylorCoord N q.2.2.1 q.2.2.2 ζ) ^ k with hG
    have he : ∀ {Q : Polynomial ℂ} {v x : ℂ} {c : ℕ → ℂ}, Q.natDegree ≤ m →
        polarPart Q v (taylorCoord N c x) = G (Q.coeff, v, c, x) := fun hQ => funext fun ζ =>
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ) _
    simp only [he (hm _ i), he (hm₀ i)]
    refine tendstoUniformlyOn_of_continuousAt hp hK fun ζ hζ => ?_
    have hne := h₀ i ζ (ball_subset_ball ((min_le_left _ _).trans (hρr i)) (hKs hζ).1) (hKs hζ).2
    have hT : ContinuousAt (fun q : ((ℕ → ℂ) × ℂ × (ℕ → ℂ) × ℂ) × ℂ =>
        taylorCoord N q.1.2.2.1 q.1.2.2.2 q.2) (((Q₀ i).coeff, v₀ i, c₀ i, w₀.2.2 i), ζ) :=
      ((continuous_taylorCoord N).comp (f := fun q : ((ℕ → ℂ) × ℂ × (ℕ → ℂ) × ℂ) × ℂ =>
        ((q.1.2.2.1, q.1.2.2.2), q.2)) (by fun_prop)).continuousAt
    simp only [hG]
    fun_prop (disch := exact hne)

/-- **Only Taylor coefficients matter**: a function with polar parts `Q(v / z)` in coordinates `z`
at the marks of a model curve has those of the Taylor polynomials of `z` in the discs. -/
theorem IsPolarFunction.taylorCoord {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}
    {hN : ∃ f P r, F.Normalises f P r} {Q : Fin n → Polynomial ℂ} {v : Fin n → ℂ}
    {z : Fin n → F.Carrier w hw → ℂ} {f : F.Carrier w hw → ℂ}
    (h : IsPolarFunction (F.curve w hN hw) (fun i => polarPart (Q i) (v i) (z i)) f)
    (hz : ∀ i, ∀ᶠ P in 𝓝 (F.markPoint w hw i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) P)
    (h0 : ∀ i, z i (F.markPoint w hw i) = 0)
    (h1 : ∀ i, deriv (fun ζ => z i (discPoint F w hw i ζ)) (w.2.2 i) ≠ 0) {m : ℕ}
    (hm : ∀ i, (Q i).natDegree ≤ m) :
    IsPolarFunction (F.curve w hN hw) (fun i P => polarPart (Q i) (v i)
      (GromovWitten.taylorCoord (m + 1) (fun j => iteratedDeriv j
        (fun ζ => z i (discPoint F w hw i ζ)) (w.2.2 i) / j.factorial) (w.2.2 i))
          (markCoord F w hw i P)) f := by
  refine ⟨h.mdifferentiableAt, h.node_eq, fun i => ?_⟩
  have hx : ‖w.2.2 i‖ < 2 := (Param.norm_mark_lt hw i).trans (by norm_num)
  set y : ℂ → ℂ := fun ζ => z i (discPoint F w hw i ζ)
  set T := GromovWitten.taylorCoord (m + 1) (fun j => iteratedDeriv j y (w.2.2 i) / j.factorial)
    (w.2.2 i)
  have hy : ∀ᶠ ζ in 𝓝 (w.2.2 i), DifferentiableAt ℂ y ζ := by
    have h2 := (mdifferentiableAt_discPoint hw (i := i) hx).continuousAt.eventually
      (p := fun P => MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) P) (by rw [discPoint_mark]; exact hz i)
    filter_upwards [h2, continuous_norm.continuousAt.eventually_lt continuousAt_const hx]
      with ζ h₁ h₂
    exact mdifferentiableAt_iff_differentiableAt.1 (h₁.comp ζ (mdifferentiableAt_discPoint hw h₂))
  have hy0 : y (w.2.2 i) = 0 := by simp only [y, discPoint_mark, h0]
  have hT : deriv T (w.2.2 i) = deriv y (w.2.2 i) := by
    rw [deriv_taylorCoord m.succ_pos]
    simp
  have hd : DifferentiableAt ℂ (fun ζ => polarPart (Q i) (v i) y ζ - polarPart (Q i) (v i) T ζ)
      (markCoord F w hw i (discPoint F w hw i (w.2.2 i))) := by
    rw [markCoord_discPoint hw hx.le]
    exact differentiableAt_polarPart_sub hy (Eventually.of_forall fun ζ =>
      (differentiable_taylorCoord _ _ _).differentiableAt) hy0 (by
        simp [GromovWitten.taylorCoord]) (h1 i) (hT ▸ h1 i)
      (isBigO_sub_taylorCoord (Complex.analyticAt_iff_eventually_differentiableAt.2 hy) hy0 (m + 1))
      (hm i) (v i)
  have h3 := h.sub i
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun P : F.Carrier w hw => f P - polarPart (Q i) (v i) (z i) P)
    (F.markPoint w hw i) at h3
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun P : F.Carrier w hw => f P -
    polarPart (Q i) (v i) T (markCoord F w hw i P)) (F.markPoint w hw i)
  rw [← discPoint_mark hw] at h3 ⊢
  refine (h3.add ((mdifferentiableAt_iff_differentiableAt.2 hd).comp _
    (mdifferentiableAt_markCoord hw hx.le))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_discPoint hw hx (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))]
    with P hP
  obtain ⟨ζ, hζ, rfl⟩ := hP
  simp only [Pi.add_apply, comp_apply, markCoord_discPoint hw (mem_ball_zero_iff.1 hζ).le]
  simp [polarPart, y]

end GromovWitten
