/-
Orthant spaces are CAT(0).
-/
import Canon.Lemmas.Geometry.CATZero.RadialCATZero
import Canon.Lemmas.Geometry.CATZero.ShortLoopLine
import Canon.Lemmas.Geometry.OrthantSpace.Star

/-!
# Orthant spaces are CAT(0)

Along a local geodesic the weight at a vertex is convex: it is affine where it is positive. So
along a short loop at the apex the weight at a vertex stays positive for a quarter of a turn before
and after its greatest value. As the loop is shorter than a full turn, any two weights that occur
are positive at one time, hence all vertices that occur form a clique. But then the loop lies in one
orthant, where the lines through it are straight lines that never leave the orthant. So there is no
short loop, and the orthant space is CAT(0) by induction on the number of vertices. An infinite
graph needs only finitely many vertices at a time.

This is Gromov's lemma that a flag complex with its all-right spherical metric is CAT(1), for the
cone on the complex.

## Main results

* `Geometry.OrthantSpace.not_isShortLoop`: there are no short loops.
* `Geometry.OrthantSpace.isCATZeroSet_univ`: the midpoint inequality.
* `Geometry.OrthantSpace.hasGeodesics`: any two points are joined by a geodesic.
-/

noncomputable section

open Set Function Filter Topology Metric Real

namespace Geometry.OrthantSpace

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- **The weights are convex along local geodesics**, in the form of midpoints. -/
theorem eventually_two_mul_weight_le {γ : ℝ → OrthantSpace G S} {L t : ℝ} {I : Set ℝ} (hL : 0 ≤ L)
    (hγ : IsLocalGeodesicOn γ L I) (ht : I ∈ 𝓝 t) (v : V) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * (γ t).weight v ≤ (γ (t - e)).weight v + (γ (t + e)).weight v := by
  rcases ((γ t).nonneg v).eq_or_lt with hw | hw
  · exact Eventually.of_forall fun e => by
      rw [← hw, mul_zero]
      exact add_nonneg ((γ _).nonneg v) ((γ _).nonneg v)
  obtain ⟨δ, hδ, hloc⟩ := hγ t (mem_of_mem_nhds ht)
  obtain ⟨ρ, hρ, hρI⟩ := Metric.mem_nhds_iff.1 ht
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < δ ∧ e < ρ ∧ 3 * L * e < (γ t).weight v := by
    have h₁ : ∀ᶠ e in 𝓝 (0 : ℝ), e < δ := Iio_mem_nhds hδ
    have h₂ : ∀ᶠ e in 𝓝 (0 : ℝ), e < ρ := Iio_mem_nhds hρ
    refine Eventually.filter_mono nhdsWithin_le_nhds (h₁.and (h₂.and ?_))
    have : Tendsto (fun e : ℝ => 3 * L * e) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (3 * L)).tendsto (0 : ℝ)
    exact this.eventually (Iio_mem_nhds hw)
  filter_upwards [hsmall, self_mem_nhdsWithin] with e ⟨heδ, heρ, heL⟩ (he : 0 < e)
  have hmem : ∀ x, |x - t| ≤ e → x ∈ I ∩ ball t δ := fun x hx => by
    refine ⟨hρI ?_, ?_⟩ <;> rw [mem_ball, Real.dist_eq] <;> linarith
  have h0 := hmem t (by simpa using he.le)
  have h1 := hmem (t - e) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos he])
  have h2 := hmem (t + e) (by rw [add_sub_cancel_left, abs_of_pos he])
  have d1 := hloc _ h0 _ h1
  have d2 := hloc _ h0 _ h2
  have d3 := hloc _ h1 _ h2
  rw [sub_sub_cancel, abs_of_pos he] at d1
  rw [sub_add_cancel_left, abs_neg, abs_of_pos he] at d2
  rw [show t - e - (t + e) = -(2 * e) by ring, abs_neg, abs_of_pos (by linarith)] at d3
  have hLe := mul_nonneg hL he.le
  have hw1 := (abs_le.1 (abs_weight_sub_le_dist (γ t) (γ (t - e)) v)).2
  have e1 := sq_dist_eq_restrict (p := γ t) (q := γ (t - e)) (v := v) (by linarith)
  have e2 := sq_dist_eq_restrict (p := γ t) (q := γ (t + e)) (v := v) (by linarith)
  have e3 := sq_dist_eq_restrict (p := γ (t - e)) (q := γ (t + e)) (v := v) (by linarith)
  rw [d1] at e1
  rw [d2] at e2
  rw [d3] at e3
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle_left
    (restrict (S ∩ G.neighborSet v) (γ (t - e))) (restrict (S ∩ G.neighborSet v) (γ (t + e)))
    (restrict (S ∩ G.neighborSet v) (γ t))) 2
  have : ((γ (t - e)).weight v + (γ (t + e)).weight v - 2 * (γ t).weight v) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (dist (restrict (S ∩ G.neighborSet v) (γ t))
      (restrict (S ∩ G.neighborSet v) (γ (t - e))) - dist (restrict (S ∩ G.neighborSet v) (γ t))
      (restrict (S ∩ G.neighborSet v) (γ (t + e))))]
  have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  linarith

section Loop

variable {θ : ℝ} {ζ : ℝ → OrthantSpace G S} (hζ : (radial G S).IsShortLoop θ ζ)
  (hG : HasGeodesics (OrthantSpace G S))
include hζ

/-- Short loops are continuous. -/
theorem continuous_of_isShortLoop : Continuous ζ := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨δ, hδ, h⟩ := hζ.dist_eq t
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hc : Tendsto (fun u => 2 - 2 * cos (u - t)) (𝓝 t) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hc.eventually (Iio_mem_nhds (pow_pos hε 2)), ball_mem_nhds t hδ] with u hu hut
  rw [← h u hut t (mem_ball_self hδ)] at hu
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hu

include hG

/-- The weights along the lines through a short loop are convex. -/
theorem weight_line_le (v : V) (t c d : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    √(1 + (c + d * u) ^ 2) * (ζ (t + arctan (c + d * u))).weight v ≤
      (1 - u) * (√(1 + c ^ 2) * (ζ (t + arctan c)).weight v) +
        u * (√(1 + (c + d) ^ 2) * (ζ (t + arctan (c + d))).weight v) := by
  have hline := hζ.isLocalGeodesicOn_line hG t c d univ
  have hw : ∀ s, ((radial G S).scale √(1 + (c + d * s) ^ 2)
      (ζ (t + arctan (c + d * s)))).weight v =
        √(1 + (c + d * s) ^ 2) * (ζ (t + arctan (c + d * s))).weight v := fun s => by
    simp [radial, scale_weight]
  have hc := continuous_of_isShortLoop hζ
  have hv := continuous_weight (G := G) (S := S) v
  have := le_chord_of_eventually_midpoint_convex
    (f := fun s => √(1 + (c + d * s) ^ 2) * (ζ (t + arctan (c + d * s))).weight v)
    (Continuous.continuousOn (by fun_prop)) (fun s _ => by
      have := eventually_two_mul_weight_le (abs_nonneg d) hline (t := s) univ_mem v
      simpa only [hw] using this) hu
  simpa using this

/-- **For a quarter of a turn about its greatest value a weight stays positive.** -/
theorem weight_le_line {v : V} {τ : ℝ} (hmax : ∀ t, (ζ t).weight v ≤ (ζ τ).weight v) (s : ℝ) :
    (ζ τ).weight v ≤ √(1 + s ^ 2) * (ζ (τ + arctan s)).weight v := by
  set C := (ζ τ).weight v
  set g := √(1 + s ^ 2) * (ζ (τ + arctan s)).weight v
  have hC : 0 ≤ C := (ζ τ).nonneg v
  have key : ∀ ε > 0, C ≤ C * s ^ 2 * ε / 2 + g := fun ε hε => by
    have h := weight_line_le hζ hG v τ (-(ε * s)) (s * (1 + ε)) (u := ε / (1 + ε))
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have e : -(ε * s) + s * (1 + ε) * (ε / (1 + ε)) = 0 := by field_simp; ring
    rw [e, show -(ε * s) + s * (1 + ε) = s by ring] at h
    have h1 : √(1 + (-(ε * s)) ^ 2) ≤ 1 + (ε * s) ^ 2 / 2 := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg ((ε * s) ^ 2)]
    have h2 := mul_le_mul h1 (hmax (τ + arctan (-(ε * s)))) ((ζ _).nonneg v) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - ε / (1 + ε) by
      rw [one_sub_div (by positivity), add_sub_cancel_right]; positivity)
    have h4 : C ≤ (1 - ε / (1 + ε)) * ((1 + (ε * s) ^ 2 / 2) * C) + ε / (1 + ε) * g := by
      simpa using h.trans (add_le_add_left h3 _)
    rw [one_sub_div (by positivity), add_sub_cancel_right, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, le_div_iff₀ (by positivity)] at h4
    refine le_of_mul_le_mul_left ?_ hε
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / (C * s ^ 2 + 1)) (by positivity)
  have h5 : C * s ^ 2 * (δ / (C * s ^ 2 + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The vertices with weight somewhere on a short loop form a clique. -/
theorem joined_of_isShortLoop (t t' : ℝ) : Joined (ζ t) (ζ t') := by
  have hc := continuous_of_isShortLoop hζ
  have hθ := hζ.pos
  have hper : Periodic ζ (2 * θ) := hζ.periodic
  have hmax : ∀ v, ∃ τ, ∀ t, (ζ t).weight v ≤ (ζ τ).weight v := fun v => by
    obtain ⟨τ, -, hτ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * θ)).exists_isMaxOn
      (nonempty_Icc.2 (by positivity)) ((continuous_weight v).comp hc).continuousOn
    refine ⟨τ, fun t => ?_⟩
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ (by positivity) t
    rw [e]
    exact hτ (Ico_subset_Icc_self hy)
  have key : ∀ u w, u ≠ w → ∀ t t', (ζ t).weight u ≠ 0 → (ζ t').weight w ≠ 0 → G.Adj u w := by
    intro u w huw t t' hu hw
    obtain ⟨τ, hτ⟩ := hmax u
    obtain ⟨σ, hσ⟩ := hmax w
    have hu0 := (((ζ t).nonneg u).lt_of_ne' hu).trans_le (hτ t)
    have hw0 := (((ζ t').nonneg w).lt_of_ne' hw).trans_le (hσ t')
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico (by positivity) σ (τ - θ)
    rw [e] at hw0
    simp only [e] at hσ
    have h1 := hy.1
    have h2 := hy.2
    have hπ := hζ.lt_pi
    have p1 := weight_le_line hζ hG hτ (tan ((y - τ) / 2))
    have p2 := weight_le_line hζ hG hσ (tan ((τ - y) / 2))
    rw [arctan_tan (by linarith) (by linarith), show τ + (y - τ) / 2 = (τ + y) / 2 by ring] at p1
    rw [arctan_tan (by linarith) (by linarith), show y + (τ - y) / 2 = (τ + y) / 2 by ring] at p2
    have q1 := pos_of_mul_pos_right (hu0.trans_le p1) (by positivity)
    have q2 := pos_of_mul_pos_right (hw0.trans_le p2) (by positivity)
    exact (ζ ((τ + y) / 2)).isClique q1.ne' q2.ne' huw
  rintro u (hu | hu) w (hw | hw) huw <;> exact key u w huw _ _ hu hw

/-- Along the lines through a short loop the weights are also concave, as the loop lies in one
orthant. -/
theorem le_weight_line (v : V) (t c d : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * (√(1 + c ^ 2) * (ζ (t + arctan c)).weight v) +
        u * (√(1 + (c + d) ^ 2) * (ζ (t + arctan (c + d))).weight v) ≤
      √(1 + (c + d * u) ^ 2) * (ζ (t + arctan (c + d * u))).weight v := by
  set γ := fun s => (radial G S).scale √(1 + (c + d * s) ^ 2) (ζ (t + arctan (c + d * s)))
  have hline : IsLocalGeodesicOn γ |d| univ := hζ.isLocalGeodesicOn_line hG t c d univ
  have hj : ∀ x y, dist (γ x) (γ y) = ‖vec (γ x) - vec (γ y)‖ := fun x y =>
    dist_eq_of_joined ((joined_of_isShortLoop hζ hG _ _).scale _ _)
  have hw : ∀ s, (γ s).weight v =
      √(1 + (c + d * s) ^ 2) * (ζ (t + arctan (c + d * s))).weight v := fun s => by
    simp [γ, radial, scale_weight]
  have hmid : ∀ s, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (γ (s - e)).weight v + (γ (s + e)).weight v = 2 * (γ s).weight v := by
    intro s
    obtain ⟨δ, hδ, hloc⟩ := hline s trivial
    filter_upwards [Ioo_mem_nhdsGT hδ] with e he
    have hm : ∀ x, |x - s| ≤ e → x ∈ univ ∩ ball s δ := fun x hx =>
      ⟨trivial, by rw [mem_ball, Real.dist_eq]; linarith [he.2]⟩
    have h0 := hm s (by simpa using he.1.le)
    have h1 := hm (s - e) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos he.1])
    have h2 := hm (s + e) (by rw [add_sub_cancel_left, abs_of_pos he.1])
    have d1 := hloc _ h0 _ h1
    have d2 := hloc _ h0 _ h2
    have d3 := hloc _ h2 _ h1
    rw [sub_sub_cancel, abs_of_pos he.1, hj] at d1
    rw [sub_add_cancel_left, abs_neg, abs_of_pos he.1, hj] at d2
    rw [add_sub_sub_cancel, ← two_mul, abs_of_pos (mul_pos two_pos he.1), hj] at d3
    have h := parallelogram_law_with_norm ℝ (vec (γ s) - vec (γ (s - e)))
      (vec (γ s) - vec (γ (s + e)))
    rw [sub_sub_sub_cancel_left, d1, d2, d3] at h
    have h0 : vec (γ s) - vec (γ (s - e)) + (vec (γ s) - vec (γ (s + e))) = 0 :=
      norm_eq_zero.1 (mul_self_eq_zero.1 (by linear_combination h))
    have := congrArg (fun f : lp (fun _ : V => ℝ) 2 => f v) h0
    simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, vec_apply] at this
    change _ = (0 : ℝ) at this
    linarith
  have hc := continuous_of_isShortLoop hζ
  have hv := continuous_weight (G := G) (S := S) v
  have := le_chord_of_eventually_midpoint_convex (f := fun s => -(γ s).weight v)
    (Continuous.continuousOn (by simp only [hw]; fun_prop)) (fun s _ => by
      filter_upwards [hmid s] with e he
      linarith) hu
  simp only [hw] at this
  simp only [mul_zero, add_zero, mul_one] at this
  linarith

/-- **There are no short loops**: the lines through one would be straight lines in an orthant. -/
theorem not_isShortLoop : False := by
  have key : ∀ v, √2 * (ζ (arctan 1)).weight v = (ζ 0).weight v := fun v => by
    set g := fun s => √(1 + s ^ 2) * (ζ (0 + arctan s)).weight v
    have hg : ∀ s, 0 ≤ g s := fun s => mul_nonneg (sqrt_nonneg _) ((ζ _).nonneg v)
    have hline : ∀ c d u, u ∈ Icc (0 : ℝ) 1 → g (c + d * u) = (1 - u) * g c + u * g (c + d) :=
      fun c d u hu => le_antisymm (weight_line_le hζ hG v 0 c d hu) (le_weight_line hζ hG v 0 c d hu)
    have h1 : |g 1 - g 0| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      set N := 1 + g 0 / ε with hN
      have hN1 : 1 ≤ N := le_add_of_nonneg_right (div_nonneg (hg 0) hε.le)
      have e0 := hline (-N) (2 * N) (1 / 2) ⟨by norm_num, by norm_num⟩
      have e1 := hline (-N) (2 * N) ((1 + N) / (2 * N))
        ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
      rw [show -N + 2 * N * (1 / 2) = 0 by ring, show -N + 2 * N = N by ring] at e0
      rw [mul_div_cancel₀ _ (by positivity), show -N + (1 + N) = 1 by ring,
        show -N + 2 * N = N by ring] at e1
      have e2 : N * (g 1 - g 0) = (g N - g (-N)) / 2 := by
        rw [e1, e0]
        field_simp
        ring
      have hb := hg N
      have ha := hg (-N)
      have e3 : N * |g 1 - g 0| ≤ g 0 := by
        have h := abs_mul N (g 1 - g 0)
        rw [abs_of_pos (zero_lt_one.trans_le hN1)] at h
        rw [← h, e2, abs_le]
        constructor <;> linarith
      have e4 : g 0 ≤ N * ε := by
        rw [hN, add_mul, div_mul_cancel₀ _ hε.ne']
        linarith
      rw [zero_add]
      exact le_of_mul_le_mul_left (e3.trans e4) (zero_lt_one.trans_le hN1)
    have := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
    simpa [g, one_add_one_eq_two] using this
  have hv : vec (ζ 0) = √2 • vec (ζ (arctan 1)) := by
    ext v
    exact (key v).symm
  have hn : ∀ t, ‖vec (ζ t)‖ = 1 := fun t => by
    rw [← hζ.norm_eq_one t, ← norm_neg, ← zero_sub, ← vec_zero (G := G) (S := S),
      ← dist_eq_of_joined (joined_zero _).symm]
    rfl
  have := congrArg norm hv
  rw [norm_smul, hn, hn, mul_one, Real.norm_of_nonneg (sqrt_nonneg _)] at this
  exact one_lt_sqrt_two.ne this

end Loop

/-- On finitely many vertices the orthant space satisfies the midpoint inequality. -/
theorem isCATZeroSet_univ_of_finite (hS : S.Finite) :
    IsCATZeroSet (univ : Set (OrthantSpace G S)) := by
  induction hk : S.ncard using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    have := properSpace (G := G) hS
    have hG := hasGeodesics_of_finite (G := G) hS
    refine RadialStructure.isCATZeroSet_univ_of_forall_not_isShortLoop (R := radial G S) hG
      (fun _ _ => dist_eq_zero.1) (fun y hy => ?_) fun θ ζ h => not_isShortLoop h hG
    obtain ⟨v, hv⟩ : ∃ v, y.weight v ≠ 0 := by
      by_contra! hc
      exact hy.ne' (by rw [show y = 0 from OrthantSpace.ext (funext hc)]; exact dist_self _)
    refine exists_isCATZeroSet_ball ((y.nonneg v).lt_of_ne' hv)
      (ih _ ?_ (hS.subset inter_subset_left) rfl)
    exact hk ▸ ncard_lt_ncard
      ⟨inter_subset_left, fun h => G.loopless.irrefl v (h (y.subset hv)).2⟩ hS

/-- Leaving out vertices without weight keeps distances. -/
theorem dist_restrict_eq {T : Set V} {p q : OrthantSpace G S} (hp : support p.weight ⊆ T)
    (hq : support q.weight ⊆ T) : dist (restrict T p) (restrict T q) = dist p q :=
  le_antisymm (dist_restrict_le T p q) <| by
    simpa only [restrict_restrict hp, restrict_restrict hq] using
      dist_restrict_le S (restrict T p) (restrict T q)

/-- **An orthant space has geodesics.** -/
theorem hasGeodesics : HasGeodesics (OrthantSpace G S) := fun p q => by
  set F := support p.weight ∪ support q.weight
  have hF : F ⊆ S := union_subset p.subset q.subset
  obtain ⟨γ, h0, h1, h⟩ := hasGeodesics_of_finite (G := G) (p.finite.union q.finite)
    (restrict F p) (restrict F q)
  refine ⟨fun t => restrict S (γ t), ?_, ?_, fun u hu w hw => ?_⟩
  · simp only [h0, restrict_restrict (p := p) (T := F) subset_union_left]
  · simp only [h1, restrict_restrict (p := q) (T := F) subset_union_right]
  · rw [dist_restrict_eq ((γ u).subset.trans hF) ((γ w).subset.trans hF), h u hu w hw,
      dist_restrict_eq subset_union_left subset_union_right]

/-- **An orthant space satisfies the midpoint inequality.** -/
theorem isCATZeroSet_univ : IsCATZeroSet (univ : Set (OrthantSpace G S)) where
  exists_midpoint y _ z _ := by
    obtain ⟨γ, h0, h1, h⟩ := hasGeodesics y z
    refine ⟨γ ((0 + 1) / 2), trivial, ?_⟩
    have := isMidpoint_of_dist_eq zero_le_one h
    rwa [h0, h1] at this
  sq_dist_le x _ y _ z _ m _ hm := by
    set F := support x.weight ∪ support y.weight ∪ (support z.weight ∪ support m.weight)
    have hx : support x.weight ⊆ F := subset_union_left.trans subset_union_left
    have hy : support y.weight ⊆ F := subset_union_right.trans subset_union_left
    have hz : support z.weight ⊆ F := subset_union_left.trans subset_union_right
    have hm' : support m.weight ⊆ F := subset_union_right.trans subset_union_right
    have := (isCATZeroSet_univ_of_finite (G := G) (S := F)
      ((x.finite.union y.finite).union (z.finite.union m.finite))).sq_dist_le (restrict F x) trivial
        (restrict F y) trivial (restrict F z) trivial (restrict F m) trivial
        ⟨by rw [dist_restrict_eq hy hm', dist_restrict_eq hy hz, hm.1],
          by rw [dist_restrict_eq hm' hz, dist_restrict_eq hy hz, hm.2]⟩
    rwa [dist_restrict_eq hx hm', dist_restrict_eq hx hy, dist_restrict_eq hx hz,
      dist_restrict_eq hy hz] at this

end Geometry.OrthantSpace
