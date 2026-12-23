/-
Functions with simple poles on a connected sum with a long neck.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.NeckLimits

/-!
# Rigid points on a long neck

Rigid points of the two summands of a connected sum, off the discs at which it is formed, are rigid
on the sum once the neck is long.  Otherwise there would be functions with simple poles which,
scaled to have the maximum one on the bodies of the summands, converge to a constant on each body.
The constants agree, as the means over the two circles that bound the neck do, and one can be
taken to be zero.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.IsNeckPair`: functions on the summands which match.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_neck_const`: for long necks they are constant.
-/

open Filter Set Topology Function Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {ι κ : Type*} {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ}
  {x : ι → S} {y : κ → T} {ε : ℝ} {f : S → ℂ} {g : T → ℂ}

/-- Functions on the two summands, off the closed discs of radius `ε` and with at most simple
poles at the points, which match in the neck. -/
structure IsNeckPair (z : OpenPartialHomeomorph S ℂ) (w : OpenPartialHomeomorph T ℂ) (x : ι → S)
    (y : κ → T) (ε : ℝ) (f : S → ℂ) (g : T → ℂ) : Prop where
  /-- The function on the first summand. -/
  left : IsOffDisc z x ε f
  /-- The function on the second summand. -/
  right : IsOffDisc w y ε g
  /-- The functions match. -/
  glue : ∀ v : ℂ, ε < ‖v‖ → ‖v‖ < 1 → f (z.symm v) = g (w.symm (ε / v))

/-- The summands may be exchanged. -/
theorem IsNeckPair.symm (h : IsNeckPair z w x y ε f g) (hε : 0 < ε) :
    IsNeckPair w z y x ε g f where
  left := h.right
  right := h.left
  glue v hv hv1 := by
    have hv0 : v ≠ 0 := norm_pos_iff.1 (hε.trans hv)
    have hn : ‖(ε : ℂ) / v‖ = ε / ‖v‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have h1 : (ε : ℂ) / (ε / v) = v := by
      have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
      field_simp
    have := h.glue (ε / v) (by
      rw [hn, lt_div_iff₀ (hε.trans hv)]
      exact mul_lt_of_lt_one_right hε hv1) (by
      rw [hn, div_lt_one (hε.trans hv)]
      exact hv)
    rw [h1] at this
    exact this.symm

/-- A function with simple poles may be moved by a constant and scaled. -/
theorem IsOffDisc.affine [RiemannSurface S] (h : IsOffDisc z x ε f) (a c : ℂ) :
    IsOffDisc z x ε fun s => c * (f s - a) where
  mdifferentiableAt s hs hsx := ((h.mdifferentiableAt s hs hsx).sub
    mdifferentiableAt_const).const_smul c
  isBigO i := by
    set φ := chartAt ℂ (x i)
    have h1 : IsBigO (𝓝[≠] (x i)) (fun s => (φ s - φ (x i)) * a) fun _ => (1 : ℂ) := by
      have : Tendsto (fun s => (φ s - φ (x i)) * a) (𝓝[≠] (x i)) (𝓝 ((φ (x i) - φ (x i)) * a)) :=
        (((φ.continuousAt (mem_chart_source ℂ (x i))).tendsto.sub_const _).mul_const a).mono_left
          nhdsWithin_le_nhds
      exact this.isBigO_one ℂ
    exact (((h.isBigO i).sub h1).const_mul_left c).congr_left fun s => by ring

/-- A matching pair may be moved by a constant and scaled. -/
theorem IsNeckPair.affine [RiemannSurface S] [RiemannSurface T] (h : IsNeckPair z w x y ε f g)
    (a c : ℂ) : IsNeckPair z w x y ε (fun s => c * (f s - a)) fun t => c * (g t - a) :=
  ⟨h.left.affine a c, h.right.affine a c, fun v hv hv1 => by rw [h.glue v hv hv1]⟩

section Bounds

variable {r : ι → ℝ} {r' : κ → ℝ} {M : ℝ}

/-- The functions of a pair are holomorphic in the neck. -/
theorem IsNeckPair.differentiableAt (h : IsNeckPair z w x y ε f g)
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hr : IsPoleRadii z x r) {v : ℂ} (hv : ε < ‖v‖) (hv1 : ‖v‖ ≤ 1) :
    DifferentiableAt ℂ (f ∘ z.symm) v := by
  have hvt : v ∈ z.target := hz (mem_closedBall_zero_iff.2 hv1)
  have := FloerAnalysis.Diag.differentiableAt_comp_symm hzm (z.map_target hvt)
    (h.left.mdifferentiableAt (z.symm v) ?_ ?_)
  · rwa [z.right_inv hvt] at this
  · rintro ⟨v', hv', he⟩
    have hv'1 : v' ∈ z.target := by
      refine hz (closedBall_subset_closedBall ?_ hv')
      exact (hv.le).trans hv1
    have := z.symm.injOn hv'1 hvt he
    subst this
    exact (mem_closedBall_zero_iff.1 hv').not_gt hv
  · rintro ⟨i, hi⟩
    exact disjoint_left.1 (hr.disjoint_disc i) ⟨_, mem_closedBall_self (hr.pos i).le,
      (chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i))⟩
      ⟨v, mem_closedBall_zero_iff.2 hv1, hi.symm⟩

/-- A function of a pair is continuous on the body. -/
theorem IsOffDisc.continuousOn_body (h : IsOffDisc z x ε f) (hε1 : ε < 1 / 4)
    (hr : IsPoleRadii z x r) : ContinuousOn f (body z x r) := fun s hs =>
  (h.mdifferentiableAt s (fun ⟨v, hv, he⟩ => hs (Or.inl ⟨v, mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hv).trans_lt (by linarith)), he⟩)) fun ⟨i, hi⟩ => hs (Or.inr
      (mem_iUnion.2 ⟨i, _, mem_ball_self (hr.pos i), by
        rw [(chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i)), hi]⟩))).continuousAt
          |>.continuousWithinAt

omit [ChartedSpace ℂ T] [TopologicalSpace T] in
/-- Functions which converge on the body to a constant have means on the circle which do. -/
theorem tendsto_mean (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hr : IsPoleRadii z x r) {α : Type*}
    {l : Filter α} {f : α → S → ℂ} {A : ℂ} (hA : TendstoUniformlyOn f (fun _ => A) l (body z x r))
    (hf : ∀ a, ContinuousOn (f a) (body z x r)) :
    Tendsto (fun a => Real.circleAverage (f a ∘ z.symm) 0 (1 / 2)) l (𝓝 A) := by
  have hmem : ∀ v ∈ sphere (0 : ℂ) (1 / 2), z.symm v ∈ body z x r := fun v hv => by
    have hn := mem_sphere_zero_iff_norm.1 hv
    exact symm_mem_body hz hr hn.ge (by rw [hn]; norm_num)
  have := tendsto_circleAverage (l := l) (r := 1 / 2) (G := fun a => f a ∘ z.symm)
    (g := fun _ => A) (by norm_num) (Metric.tendstoUniformlyOn_iff.2 fun δ hδ => by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hA δ hδ] with a ha v hv
      exact ha _ (hmem v hv))
    (Eventually.of_forall fun a => (hf a).comp (z.continuousOn_symm.mono
      (sphere_subset_closedBall.trans
        ((closedBall_subset_closedBall (by norm_num)).trans hz))) hmem)
    continuousOn_const
  rwa [Real.circleAverage_const] at this

/-- In the neck a pair is bounded by its bound on the bodies. -/
theorem IsNeckPair.norm_le (h : IsNeckPair z w x y ε f g) (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hw : closedBall (0 : ℂ) 1 ⊆ w.target) (hr : IsPoleRadii z x r) (hr' : IsPoleRadii w y r')
    (hf : ∀ s ∈ body z x r, ‖f s‖ ≤ M) (hg : ∀ t ∈ body w y r', ‖g t‖ ≤ M) {v : ℂ}
    (hv : ε < ‖v‖) (hv1 : ‖v‖ ≤ 1 / 2) : ‖f (z.symm v)‖ ≤ M := by
  have hn : ∀ v : ℂ, ‖(ε : ℂ) / v‖ = ε / ‖v‖ := fun v => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hend : ∀ v : ℂ, ε < ‖v‖ → ‖v‖ ≤ 2 * ε → ‖f (z.symm v)‖ ≤ M := fun v hv hv2 => by
    have hv0 : 0 < ‖v‖ := hε.trans hv
    rw [h.glue v hv (by linarith)]
    refine hg _ (symm_mem_body hw hr' ?_ ?_)
    · rw [hn, le_div_iff₀ hv0]
      linarith
    · rw [hn, div_le_one hv0]
      exact hv.le
  rcases le_total ‖v‖ (2 * ε) with h2 | h2
  · exact hend v hv h2
  · refine norm_le_of_annulus (h := f ∘ z.symm) (r := 2 * ε) (R := 1 / 2)
      (fun v hv hv1 => h.differentiableAt hzm hz hr (by linarith) (by linarith)) (fun v hv => ?_)
      h2 hv1
    rcases hv with hv | hv
    · exact hend v (by linarith) hv.le
    · exact hf _ (symm_mem_body hz hr hv.ge (by linarith))

variable [RiemannSurface S]

/-- A pair which vanishes on the bodies vanishes. -/
theorem IsNeckPair.eq_zero (h : IsNeckPair z w x y ε f g) (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hw : closedBall (0 : ℂ) 1 ⊆ w.target) (hr : IsPoleRadii z x r) (hr' : IsPoleRadii w y r')
    (hf : ∀ s ∈ body z x r, ‖f s‖ ≤ 0) (hg : ∀ t ∈ body w y r', ‖g t‖ ≤ 0) {s : S}
    (hs : s ∉ z.symm '' closedBall 0 ε) (hsx : s ∉ range x) : f s = 0 := by
  by_cases hb : s ∈ body z x r
  · exact norm_le_zero_iff.1 (hf s hb)
  rcases not_not.1 hb with ⟨v, hv, rfl⟩ | hb
  · exact norm_le_zero_iff.1 (h.norm_le hε hε1 hzm hz hw hr hr' hf hg
      (not_le.1 fun h => hs ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩) (mem_ball_zero_iff.1 hv).le)
  · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hb
    have hne : v ≠ chartAt ℂ (x i) (x i) := fun h => hsx ⟨i, by
      rw [h, (chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i))]⟩
    have := h.left.norm_mul_le (by linarith) hr hf (ball_subset_closedBall hv) hne
    rw [mul_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this (norm_pos_iff.2 (sub_ne_zero.2 hne)))

variable [RiemannSurface T]

/-- A pair which is not one constant can be moved and scaled so that its maximum on the bodies is
one and it vanishes at a given point of the body. -/
theorem IsNeckPair.exists_normalised [CompactSpace S] [CompactSpace T]
    (h : IsNeckPair z w x y ε f g) (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
    (hr : IsPoleRadii z x r) (hr' : IsPoleRadii w y r')
    (hne : ¬ ∃ a, (∀ s ∉ z.symm '' closedBall 0 ε, s ∉ range x → f s = a) ∧
      ∀ t ∉ w.symm '' closedBall 0 ε, t ∉ range y → g t = a) :
    ∃ f' g', IsNeckPair z w x y ε f' g' ∧ (∀ s ∈ body z x r, ‖f' s‖ ≤ 1) ∧
      (∀ t ∈ body w y r', ‖g' t‖ ≤ 1) ∧ f' (z.symm (1 / 2)) = 0 ∧
      ((∃ s ∈ body z x r, ‖f' s‖ = 1) ∨ ∃ t ∈ body w y r', ‖g' t‖ = 1) := by
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hs₀ : z.symm (1 / 2) ∈ body z x r := symm_mem_body hz hr hn.ge (by rw [hn]; norm_num)
  have ht₀ : w.symm (1 / 2) ∈ body w y r' := symm_mem_body hw hr' hn.ge (by rw [hn]; norm_num)
  set a := f (z.symm (1 / 2)) with ha
  have h1 := h.affine a 1
  simp only [one_mul] at h1
  obtain ⟨s₁, hs₁, hmax⟩ := (isCompact_body hz hr).exists_isMaxOn ⟨_, hs₀⟩
    (h1.left.continuousOn_body hε1 hr).norm
  obtain ⟨t₁, ht₁, hmax'⟩ := (isCompact_body hw hr').exists_isMaxOn ⟨_, ht₀⟩
    (h1.right.continuousOn_body hε1 hr').norm
  set M := max ‖f s₁ - a‖ ‖g t₁ - a‖ with hM
  have hfM : ∀ s ∈ body z x r, ‖f s - a‖ ≤ M := fun s hs => (hmax hs).trans (le_max_left _ _)
  have hgM : ∀ t ∈ body w y r', ‖g t - a‖ ≤ M := fun t ht => (hmax' ht).trans (le_max_right _ _)
  have hM0 : 0 < M := by
    refine lt_of_le_of_ne ((norm_nonneg _).trans (le_max_left _ _)) fun h0 => hne ⟨a, ?_, ?_⟩
    · exact fun s hs hsx => sub_eq_zero.1 (h1.eq_zero hε hε1 hzm hz hw hr hr' (h0 ▸ hfM) (h0 ▸ hgM)
        hs hsx)
    · exact fun t ht hty => sub_eq_zero.1 ((h1.symm hε).eq_zero hε hε1 hwm hw hz hr' hr (h0 ▸ hgM)
        (h0 ▸ hfM) ht hty)
  have hc : ∀ v : ℂ, ‖((M⁻¹ : ℝ) : ℂ) * v‖ = ‖v‖ / M := fun v => by
    rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hM0.le, mul_comm, div_eq_mul_inv]
  refine ⟨_, _, h.affine a (M⁻¹ : ℝ), fun s hs => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [hc, div_le_one hM0]
    exact hfM s hs
  · rw [hc, div_le_one hM0]
    exact hgM t ht
  · rw [← ha, sub_self, mul_zero]
  · rcases max_choice ‖f s₁ - a‖ ‖g t₁ - a‖ with hm | hm
    · exact Or.inl ⟨s₁, hs₁, by rw [hc, ← hm, ← hM, div_self hM0.ne']⟩
    · exact Or.inr ⟨t₁, ht₁, by rw [hc, ← hm, ← hM, div_self hM0.ne']⟩

/-- **Rigid points stay rigid on a long neck.**  For small parameters the functions of a matching
pair are one constant. -/
theorem exists_neck_const [CompactSpace S] [CompactSpace T] [Finite ι] [Finite κ]
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
    (hx : Injective x) (hy : Injective y) (hxz : ∀ i, x i ∉ z.symm '' closedBall 0 1)
    (hyw : ∀ i, y i ∉ w.symm '' closedBall 0 1) (hrx : IsRigid x) (hry : IsRigid y) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ f g, IsNeckPair z w x y ε f g →
      ∃ a, (∀ s ∉ z.symm '' closedBall 0 ε, s ∉ range x → f s = a) ∧
        ∀ t ∉ w.symm '' closedBall 0 ε, t ∉ range y → g t = a := by
  by_contra! hcon
  obtain ⟨r, hr⟩ := exists_isPoleRadii hz hx hxz
  obtain ⟨r', hr'⟩ := exists_isPoleRadii hw hy hyw
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 5) := fun n => by positivity
  have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (n + 5) ∧ ∃ f g, IsNeckPair z w x y ε f g ∧
      (∀ s ∈ body z x r, ‖f s‖ ≤ 1) ∧ (∀ t ∈ body w y r', ‖g t‖ ≤ 1) ∧ f (z.symm (1 / 2)) = 0 ∧
      ((∃ s ∈ body z x r, ‖f s‖ = 1) ∨ ∃ t ∈ body w y r', ‖g t‖ = 1) := fun n => by
    obtain ⟨ε, hε, hεn, f, g, h, hne⟩ := hcon _ (hpos n)
    have h4 : ε < 1 / 4 := hεn.trans_le (one_div_le_one_div_of_le (by norm_num) (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith))
    refine ⟨ε, hε, hεn, h.exists_normalised hε h4 hzm hwm hz hw hr hr' ?_⟩
    rintro ⟨a, ha, ha'⟩
    obtain ⟨t, ht, hty, hta⟩ := hne a ha
    exact hta (ha' t ht hty)
  choose ε hε hεn f g h hf hg h0 hmax using hseq
  have h4 : ∀ n, ε n < 1 / 4 := fun n => (hεn n).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith))
  have h1 : ∀ n, ε n ≤ 1 := fun n => (h4 n).le.trans (by norm_num)
  have hlim : Tendsto ε (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    refine (squeeze_zero (fun n => (hε n).le) (fun n => (hεn n).le) ?_).mono_left
      Nat.hyperfilter_le_atTop
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  obtain ⟨A, hA⟩ := exists_tendsto_const hzm hz hr hrx (hyperfilter ℕ) h1 hlim (fun n => (h n).left)
    hf fun n v hv hv1 => (h n).norm_le (hε n) (h4 n) hzm hz hw hr hr' (hf n) (hg n)
      (by linarith [hε n]) hv1
  obtain ⟨B, hB⟩ := exists_tendsto_const hwm hw hr' hry (hyperfilter ℕ) h1 hlim
    (fun n => (h n).right) hg fun n v hv hv1 => ((h n).symm (hε n)).norm_le (hε n) (h4 n) hwm hw hz
      hr' hr (hg n) (hf n) (by linarith [hε n]) hv1
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hs₀ : z.symm (1 / 2) ∈ body z x r := symm_mem_body hz hr hn.ge (by rw [hn]; norm_num)
  have hA0 : A = 0 := tendsto_nhds_unique (hA.tendsto_at hs₀)
    (by simpa only [h0] using tendsto_const_nhds)
  have hmean : ∀ n, Real.circleAverage (f n ∘ z.symm) 0 (1 / 2) =
      Real.circleAverage (g n ∘ w.symm) 0 (1 / 2) := fun n => by
    have hε0 := hε n
    have hε4 := h4 n
    rw [circleAverage_eq_of_annulus (r := 2 * ε n) (by linarith) (by linarith) fun v hv =>
      ((h n).differentiableAt hzm hz hr (by linarith [hv.1])
        (by linarith [hv.2])).differentiableWithinAt,
      show (1 / 2 : ℝ) = ‖(ε n : ℂ)‖ / (2 * ε n) by
        rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
        field_simp, ← circleAverage_comp_div]
    refine Real.circleAverage_congr_sphere fun v hv => ?_
    have hv' : ‖v‖ = 2 * ε n := by
      rw [mem_sphere_zero_iff_norm.1 hv, abs_of_pos (by linarith)]
    exact (h n).glue v (by linarith) (by linarith)
  have hB0 : B = 0 := by
    rw [← hA0]
    refine tendsto_nhds_unique (tendsto_mean hw hr' hB fun n =>
      (h n).right.continuousOn_body (h4 n) hr') ?_
    simpa only [hmean] using tendsto_mean hz hr hA fun n =>
      (h n).left.continuousOn_body (h4 n) hr
  subst hA0 hB0
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hA 1 one_pos).and
    (Metric.tendstoUniformlyOn_iff.1 hB 1 one_pos)).exists
  rcases hmax n with ⟨s, hs, hs1⟩ | ⟨t, ht, ht1⟩
  · have := hn1 s hs
    rw [dist_zero_left, hs1] at this
    exact lt_irrefl _ this
  · have := hn2 t ht
    rw [dist_zero_left, ht1] at this
    exact lt_irrefl _ this

end Bounds

end FurtherTheory.FloerNaturality.Placement

end
