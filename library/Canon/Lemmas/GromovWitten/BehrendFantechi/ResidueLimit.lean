/-
Residues at moving points of converging surfaces.
-/
import Canon.Lemmas.GromovWitten.BranchMap.MarkPowerSum
import Canon.Lemmas.GromovWitten.FixedMaps.FormMap
import Canon.Lemmas.GromovWitten.Functions.PairingLimits
import Canon.Lemmas.GromovWitten.Hodge.Limit
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder

/-!
# Residues at moving points

Let surfaces `Y a` tend to a surface `X`, let `T a` be functions that tend to a coordinate of `X`
near a point `x`, and let points `y a` tend to `x`.  When differentials `θ a` converge near `x`, so
do the residues of `θ a / (T a - T a (y a)) ^ (k + 1)` at the points `y a`.

## Main results

* `GromovWitten.tendsto_residue_div_pow`: the case of the plane.
* `RiemannSurface.TendsToForm.tendsto_residueAt`: the general case.
-/

open Filter Set Topology Metric GromovWitten StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section

variable {α : Type*} {l : Filter α} {G F : α → ℂ → ℂ} {g f : ℂ → ℂ} {U : Set ℂ} {ζ : α → ℂ} {c : ℂ}

/-- Holomorphic functions that converge at moving points have converging derivatives of all
orders. -/
theorem tendsto_iteratedDeriv_of_tendsto (hU : IsOpen U)
    (hG : ∀ᶠ a in l, DifferentiableOn ℂ (G a) U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ w ∈ U, Tendsto (fun p : α × ℂ => G p.1 p.2) (l ×ˢ 𝓝 w) (𝓝 (g w))) (hc : c ∈ U)
    (hζ : Tendsto ζ l (𝓝 c)) (k : ℕ) :
    Tendsto (fun a => iteratedDeriv k (G a) (ζ a)) l (𝓝 (iteratedDeriv k g c)) := by
  have hd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (k : ℕ) :
      DifferentiableOn ℂ (iteratedDeriv k f) U := by
    rw [iteratedDeriv_eq_iterate]
    exact ((hf.analyticOnNhd hU).iterated_deriv k).differentiableOn
  have key :
      TendstoLocallyUniformlyOn (fun a => iteratedDeriv k (G a)) (iteratedDeriv k g) l U := by
    induction k with
    | zero => simpa using tendstoLocallyUniformlyOn_of_tendsto hg.continuousOn h
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (hG.mono fun a ha => hd ha k) hU
  exact key.tendsto_comp ((hd hg k).continuousOn c hc) hc
    (tendsto_nhdsWithin_iff.2 ⟨hζ, hζ.eventually_mem (hU.mem_nhds hc)⟩)

/-- The difference quotients at converging points of holomorphic functions that converge at moving
points converge. -/
theorem tendsto_dslope (hU : IsOpen U) (hG : ∀ᶠ a in l, DifferentiableOn ℂ (G a) U)
    (hg : DifferentiableOn ℂ g U)
    (h : ∀ w ∈ U, Tendsto (fun p : α × ℂ => G p.1 p.2) (l ×ˢ 𝓝 w) (𝓝 (g w)))
    (hc : c ∈ U) (hζ : Tendsto ζ l (𝓝 c)) {w : ℂ} (hw : w ∈ U) :
    Tendsto (fun p : α × ℂ => dslope (G p.1) (ζ p.1) p.2) (l ×ˢ 𝓝 w) (𝓝 (dslope g c w)) := by
  have hζ1 : Tendsto (fun p : α × ℂ => ζ p.1) (l ×ˢ 𝓝 w) (𝓝 c) := hζ.comp tendsto_fst
  rcases ne_or_eq w c with hwc | rfl
  · have h1 : Tendsto (fun p : α × ℂ => p.2 - ζ p.1) (l ×ˢ 𝓝 w) (𝓝 (w - c)) := tendsto_snd.sub hζ1
    have h2 := ((h w hw).sub ((h c hc).comp (tendsto_fst.prodMk hζ1))).div h1 (sub_ne_zero.2 hwc)
    rw [dslope_of_ne _ hwc, slope_def_field]
    refine h2.congr' ?_
    filter_upwards [h1.eventually_ne (sub_ne_zero.2 hwc)] with p hp
    rw [dslope_of_ne _ (sub_ne_zero.1 hp), slope_def_field]
    rfl
  -- the functions are nearly linear
  have h1 := tendsto_iteratedDeriv_of_tendsto (l := l ×ˢ 𝓝 w) (G := fun p => G p.1) hU
    (tendsto_fst.eventually hG) hg (fun v hv => (h v hv).comp
      ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)) hw tendsto_snd 1
  simp only [iteratedDeriv_one] at h1
  rw [dslope_same]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨pa, ha, V, hV, h2⟩ :=
    eventually_prod_iff.1 (Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε))
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 (hV.and (hU.eventually_mem hw))
  filter_upwards [tendsto_fst.eventually (ha.and hG), hζ1 (ball_mem_nhds _ hr),
    tendsto_snd (ball_mem_nhds _ hr)] with ⟨a, v⟩ ⟨h3, h4⟩ h5 h6
  have h7 := (convex_ball w r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => G a v - deriv g w * v) (f' := fun v => deriv (G a) v - deriv g w * 1)
    (C := ε / 2) (fun v hv => ((h4.differentiableAt (hU.mem_nhds (hrV v hv).2)).hasDerivAt.sub
      ((hasDerivAt_id v).const_mul _)).hasDerivWithinAt)
    (fun v hv => by simpa [dist_eq_norm] using (h2 h3 (hrV v hv).1).le) h5 h6
  rcases eq_or_ne v (ζ a) with rfl | hv
  · simpa using (h2 h3 (hrV _ h6).1).trans (half_lt_self hε)
  · have h8 : dslope (G a) (ζ a) v - deriv g w =
        (G a v - deriv g w * v - (G a (ζ a) - deriv g w * ζ a)) / (v - ζ a) := by
      rw [dslope_of_ne _ hv, slope_def_field, eq_div_iff (sub_ne_zero.2 hv), sub_mul,
        div_mul_cancel₀ _ (sub_ne_zero.2 hv)]
      ring
    rw [dist_eq_norm]
    change ‖dslope (G a) (ζ a) v - deriv g w‖ < ε
    rw [h8, norm_div]
    exact (div_le_of_le_mul₀ (norm_nonneg _) (half_pos hε).le h7).trans_lt (half_lt_self hε)

/-- A residue at a zero of a coordinate as a Taylor coefficient. -/
theorem residue_div_sub_pow (hg : AnalyticAt ℂ g c) (hf : AnalyticAt ℂ f c) (hf' : deriv f c ≠ 0)
    (k : ℕ) : residue (fun w => g w / (f w - f c) ^ (k + 1)) c =
      iteratedDeriv k (fun w => g w / dslope f c w ^ (k + 1)) c / k.factorial := by
  have hd : AnalyticAt ℂ (dslope f c) c := by
    obtain ⟨s, hs⟩ := hf
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have h0 : dslope f c c ≠ 0 := by rwa [dslope_same]
  refine (residue_congr ?_).trans (residue_div_pow (hg.fun_div (hd.fun_pow (k + 1))
    (pow_ne_zero _ h0)) k)
  refine .of_forall fun w => ?_
  beta_reduce
  rw [← sub_smul_dslope f c w, smul_eq_mul, mul_pow, div_div, mul_comm]

/-- **Residues at moving points converge.** -/
theorem tendsto_residue_div_pow (hU : IsOpen U) (hG : ∀ᶠ a in l, DifferentiableOn ℂ (G a) U)
    (hg : DifferentiableOn ℂ g U)
    (h : ∀ w ∈ U, Tendsto (fun p : α × ℂ => G p.1 p.2) (l ×ˢ 𝓝 w) (𝓝 (g w)))
    (hF : ∀ᶠ a in l, DifferentiableOn ℂ (F a) U) (hf : DifferentiableOn ℂ f U)
    (h' : ∀ w ∈ U, Tendsto (fun p : α × ℂ => F p.1 p.2) (l ×ˢ 𝓝 w) (𝓝 (f w))) (hc : c ∈ U)
    (hf' : deriv f c ≠ 0) (hζ : Tendsto ζ l (𝓝 c)) (k : ℕ) :
    Tendsto (fun a => residue (fun w => G a w / (F a w - F a (ζ a)) ^ (k + 1)) (ζ a)) l
      (𝓝 (residue (fun w => g w / (f w - f c) ^ (k + 1)) c)) := by
  have hq (w) (hw : w ∈ U) := tendsto_dslope hU hF hf h' hc hζ hw
  have h0 : dslope f c c ≠ 0 := by rwa [dslope_same]
  -- a disc on which the difference quotients are not zero
  obtain ⟨pa, ha, V, hV, h1⟩ := eventually_prod_iff.1 ((hq c hc).eventually_ne h0)
  have hd : DifferentiableOn ℂ (dslope f c) U := (Complex.differentiableOn_dslope
    (hU.mem_nhds hc)).2 hf
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 (hV.and ((hU.eventually_mem hc).and
    ((hd.continuousOn.continuousAt (hU.mem_nhds hc)).eventually_ne h0)))
  have hrU : ball c r ⊆ U := fun w hw => (hrV w hw).2.1
  rw [residue_div_sub_pow (hg.analyticAt (hU.mem_nhds hc)) (hf.analyticAt (hU.mem_nhds hc)) hf']
  refine ((tendsto_iteratedDeriv_of_tendsto (l := l) (U := ball c r) isOpen_ball
    (G := fun a w => G a w / dslope (F a) (ζ a) w ^ (k + 1)) ?_
    ((hg.mono hrU).div ((hd.mono hrU).pow _) fun w hw => pow_ne_zero _ (hrV w hw).2.2)
    (fun w hw => (h w (hrU hw)).div ((hq w (hrU hw)).pow _) (pow_ne_zero _ (hrV w hw).2.2))
    (mem_ball_self hr) hζ k).div_const (k.factorial : ℂ)).congr' ?_
  · filter_upwards [ha, hG, hF, hζ (hU.mem_nhds hc)] with a h2 h3 h4 h5
    exact (h3.mono hrU).div ((((Complex.differentiableOn_dslope (hU.mem_nhds h5)).2 h4).mono
      hrU).pow _) fun w hw => pow_ne_zero _ (h1 h2 (hrV w hw).1)
  · filter_upwards [ha, hG, hF, hζ (hU.mem_nhds hc), hζ (ball_mem_nhds c hr)] with a h2 h3 h4 h5 h6
    refine (residue_div_sub_pow (h3.analyticAt (hU.mem_nhds h5)) (h4.analyticAt (hU.mem_nhds h5)) ?_
      k).symm
    simpa using h1 h2 (hrV _ h6).1

end

/-- Functions that converge along all convergent sequences of points converge at moving points. -/
theorem tendsto_prod_nhds_of_forall_tendsto {W Z : Type*} [TopologicalSpace W]
    [FirstCountableTopology W] {F : ℕ → W → Z} {w : W} {N : Filter Z}
    (h : ∀ v : ℕ → W, Tendsto v atTop (𝓝 w) → Tendsto (fun a => F a (v a)) atTop N) :
    Tendsto (fun p : ℕ × W => F p.1 p.2) (atTop ×ˢ 𝓝 w) N := by
  refine fun S hS => by_contra fun hn => ?_
  have hn : ∃ᶠ p : ℕ × W in atTop ×ˢ 𝓝 w, F p.1 p.2 ∉ S := not_eventually.1 hn
  obtain ⟨u, hu, huS⟩ := exists_seq_forall_of_frequently hn
  obtain ⟨σ, hσ, hs⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hu)
  set s : ℕ → ℕ := (Prod.fst ∘ u) ∘ σ
  have hext (k : ℕ) := hs.injective.extend_apply (fun k => (u (σ k)).2) (fun _ => w) k
  have hv : Tendsto (Function.extend s (fun k => (u (σ k)).2) fun _ => w) atTop (𝓝 w) := by
    intro V hV
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (((tendsto_snd.comp hu).comp hσ.tendsto_atTop).eventually hV)
    refine mem_map.2 (mem_atTop_sets.2 ⟨s K, fun a ha => ?_⟩)
    by_cases h : ∃ k, s k = a
    · obtain ⟨k, rfl⟩ := h
      rw [mem_preimage, hext]
      exact hK k (hs.le_iff_le.1 ha)
    · rw [mem_preimage, Function.extend_apply' _ _ _ h]
      exact mem_of_mem_nhds hV
  obtain ⟨k, hk⟩ := (((h _ hv).comp hs.tendsto_atTop).eventually hS).exists
  refine huS (σ k) ?_
  have hk : F (s k) (Function.extend s (fun k => (u (σ k)).2) (fun _ => w) (s k)) ∈ S := hk
  rwa [hext] at hk

end GromovWitten

namespace StableMappingClass.Moduli.IsCoordinateLimit

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {h : ∀ a, X → Y a}
  {z : OpenPartialHomeomorph X ℂ} {x : X} {c : ℂ} {r : ℝ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}

/-- Coordinates follow a coordinate near all points near the centre. -/
theorem recentre (hz : IsCoordinateLimit l h z c r φ) {w : ℂ} (hw : w ∈ ball c (r / 2)) :
    IsCoordinateLimit l h z w (r / 2 - dist w c) φ := by
  have hr : 0 < r / 2 - dist w c := sub_pos.2 hw
  have h1 : ball w (r / 2 - dist w c) ⊆ ball c (r / 2) := ball_subset (sub_sub_cancel _ _).ge
  have h2 : ball w (r / 2 - dist w c) ⊆ ball c r :=
    h1.trans (ball_subset_ball (by linarith [hz.pos]))
  refine ⟨hz.mem_atlas, hr, fun v hv => hz.subset_target (mem_closedBall.2 ?_), ?_,
    hz.tendsto.mono h2⟩
  · linarith [dist_triangle v w c, mem_closedBall.1 hv, hz.pos]
  filter_upwards [hz.eventually_chart, Metric.tendstoUniformlyOn_iff.1 hz.tendsto
    ((r / 2 - dist w c) / 2) (half_pos hr)] with a ⟨hat, hmap, htgt, himg⟩ hu
  have h3 : ball w ((r / 2 - dist w c) / 2) ⊆ ball c (r / 2) :=
    (ball_subset_ball (half_le_self hr.le)).trans h1
  refine ⟨hat, hmap.mono_left h2, h3.trans htgt, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨_, ⟨v', hv', rfl⟩, hvv⟩ := himg (mem_image_of_mem _ (h3 hv))
  refine ⟨z.symm v', mem_image_of_mem _ (mem_ball.2 ?_), hvv⟩
  have h4 := hu v' hv'
  rw [id, show φ a (h a (z.symm v')) = v by rw [hvv, (φ a).right_inv (htgt (h3 hv))]] at h4
  linarith [dist_triangle v' v w, mem_ball.1 hv]

/-- Points whose coordinates tend to that of `x` tend to `x`. -/
theorem eventually_symm_mem (hz : IsCoordinateLimit l h z (z x) r φ) (hx : x ∈ z.source)
    {v : α → ℂ} (hv : Tendsto v l (𝓝 (z x))) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∀ᶠ a in l, (φ a).symm (v a) ∈ h a '' V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((z.continuousAt_symm (z.map_source hx)).preimage_mem_nhds (by rwa [z.left_inv hx]))
  have hm := lt_min hz.pos hε
  filter_upwards [(hz.mono hm (min_le_left r ε)).eventually_chart,
    hv (ball_mem_nhds _ (half_pos hm))] with a ha hva
  exact image_mono (image_subset_iff.2 ((ball_subset_ball (min_le_right r ε)).trans hεV))
    (ha.2.2.2 (mem_image_of_mem _ hva))

/-- The coordinates of points that tend to `x` tend to that of `x`. -/
theorem tendsto_apply (hz : IsCoordinateLimit l h z (z x) r φ) (hx : x ∈ z.source) {y : ∀ a, Y a}
    (hy : ∀ V ∈ 𝓝 x, ∀ᶠ a in l, y a ∈ h a '' V) :
    (∀ᶠ a in l, y a ∈ (φ a).source) ∧ Tendsto (fun a => φ a (y a)) l (𝓝 (z x)) := by
  have hV {ε : ℝ} (hε : 0 < ε) : z.source ∩ z ⁻¹' ball (z x) ε ∈ 𝓝 x :=
    (z.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self hε⟩
  refine ⟨?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · filter_upwards [hz.eventually_chart, hy _ (hV hz.pos)] with a ha ⟨v, hv, hva⟩
    have h1 := ha.2.1 hv.2
    simp only [z.left_inv hv.1, hva] at h1
    exact h1
  · filter_upwards [hy _ (hV (lt_min hz.pos (half_pos hε))),
      Metric.tendstoUniformlyOn_iff.1 hz.tendsto (ε / 2) (half_pos hε)] with a ⟨v, hv, hva⟩ hu
    have hv2 := mem_ball.1 hv.2
    have h1 := hu (z v) (ball_subset_ball (min_le_left r (ε / 2)) hv.2)
    rw [id, z.left_inv hv.1, hva, dist_comm] at h1
    linarith [dist_triangle (φ a (y a)) (z v) (z x), min_le_right r (ε / 2)]

end StableMappingClass.Moduli.IsCoordinateLimit

namespace RiemannSurface

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {U : Set X}
  {θ : atlas ℂ X → ℂ → ℂ} {φ : OpenPartialHomeomorph X ℂ} {x : X}

omit [RiemannSurface X] in
/-- A differential is analytic in the chart at a point near which it is holomorphic. -/
theorem analyticAt_of_mem_formsOn (hθ : θ ∈ formsOn U) (hU : U ∈ 𝓝 x) :
    AnalyticAt ℂ (θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x) :=
  (hθ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩).1.analyticAt
    (inter_mem ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
      (((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds
        (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])))

/-- The coefficient of a differential in a coordinate is holomorphic where the differential is. -/
theorem analyticAt_coefficient_of_mem_formsOn (hθ : θ ∈ formsOn U)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hx : x ∈ φ.source) (hU : U ∈ 𝓝 x) :
    AnalyticAt ℂ (fun ζ => coefficient φ (φ.symm ζ) θ) (φ x) :=
  analyticAt_coefficient (fun e e' => (hθ e e').2.2) hφ hx (analyticAt_of_mem_formsOn hθ hU)

/-- A function holomorphic near a point is analytic there in every coordinate. -/
theorem analyticAt_comp_symm_of_mem_maximalAtlas (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hx : x ∈ φ.source) {T : X → ℂ} (hT : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) T y) :
    AnalyticAt ℂ (T ∘ φ.symm) (φ x) :=
  analyticAt_comp_symm_of_coordinate (IsManifold.chart_mem_maximalAtlas x) hφ (mem_chart_source ℂ x)
    hx (analyticAt_comp_symm ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (mem_chart_target ℂ x)
      (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]))

/-- The residue of a differential divided by powers of a coordinate, in another coordinate. -/
theorem residueAt_div_pow (hθ : θ ∈ formsOn U) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hx : x ∈ φ.source) (hU : U ∈ 𝓝 x) {T : X → ℂ} (hT : AnalyticAt ℂ (T ∘ φ.symm) (φ x)) (k : ℕ) :
    residueAt (fun e w => θ e w / (T (e.1.symm w) - T x) ^ k) x =
      residue (fun ζ => coefficient φ (φ.symm ζ) θ / (T (φ.symm ζ) - T x) ^ k) (φ x) := by
  have hTa := analyticAt_comp_symm_of_coordinate hφ (IsManifold.chart_mem_maximalAtlas x) hx
    (mem_chart_source ℂ x) hT
  have hm := ((hTa.meromorphicAt.sub (.const (T x) _)).pow k).inv.mul
    (analyticAt_of_mem_formsOn hθ hU).meromorphicAt
  simp only [div_eq_inv_mul]
  exact residueAt_mul_eq_residue (fun e e' => (hθ e e').2.2) hφ hx
    (R := fun y => ((T y - T x) ^ k)⁻¹) hm

end

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {Y : ℕ → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {h : ∀ a, X → Y a} {B : Set X}
  {θ : ∀ a, atlas ℂ (Y a) → ℂ → ℂ} {θ₀ : atlas ℂ X → ℂ → ℂ} {z : OpenPartialHomeomorph X ℂ} {x : X}
  {r : ℝ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}

/-- The coefficients of converging differentials converge at moving points. -/
theorem TendsToForm.tendsto_coefficient_symm (H : TendsToForm atTop h B θ θ₀) (hxB : x ∉ B)
    (hx : x ∈ z.source) (hz : IsCoordinateLimit atTop h z (z x) r φ) :
    Tendsto (fun p : ℕ × ℂ => coefficient (φ p.1) ((φ p.1).symm p.2) (θ p.1)) (atTop ×ˢ 𝓝 (z x))
      (𝓝 (coefficient z x θ₀)) :=
  tendsto_prod_nhds_of_forall_tendsto (F := fun a w => coefficient (φ a) ((φ a).symm w) (θ a))
    fun _ hv => H x hxB z r φ hx hz _ fun _ hV => hz.eventually_symm_mem hx hv hV

variable [RiemannSurface X] [∀ a, RiemannSurface (Y a)]

/-- **Residues at moving points converge**, for differentials that converge, with poles given by
functions that converge to a coordinate. -/
theorem TendsToForm.tendsto_residueAt (H : TendsToForm atTop h B θ θ₀) {U : ∀ a, Set (Y a)}
    {U₀ V : Set X} (hθ : ∀ a, θ a ∈ formsOn (U a)) (hθ₀ : θ₀ ∈ formsOn U₀) (hV : V ∈ 𝓝 x)
    (hVU : V ⊆ U₀ \ B) (hU : ∀ᶠ a in atTop, MapsTo (h a) V (U a)) (hx : x ∈ z.source)
    (hz : IsCoordinateLimit atTop h z (z x) r φ) {T : ∀ a, Y a → ℂ} {T₀ : X → ℂ}
    (hT : ∀ᶠ a in atTop, ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (T a) (h a v))
    (hT₀ : ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) T₀ v)
    (hlim : ∀ v ∈ V, Tendsto (fun p : ℕ × X => T p.1 (h p.1 p.2)) (atTop ×ˢ 𝓝 v) (𝓝 (T₀ v)))
    (hd : deriv (T₀ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    {y : ∀ a, Y a} (hy : ∀ V ∈ 𝓝 x, ∀ᶠ a in atTop, y a ∈ h a '' V) (k : ℕ) :
    Tendsto (fun a => residueAt
      (fun e w => θ a e w / (T a (e.1.symm w) - T a (y a)) ^ (k + 1)) (y a)) atTop
      (𝓝 (residueAt (fun e w => θ₀ e w / (T₀ (e.1.symm w) - T₀ x) ^ (k + 1)) x)) := by
  -- a small disc on which the differentials are holomorphic
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((z.continuousAt_symm (z.map_source hx)).preimage_mem_nhds
      (by rw [z.left_inv hx]; exact interior_mem_nhds.2 hV))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hz.pos hε
  have hzρ := hz.mono hρ (min_le_left r ε)
  have hρV : ball (z x) ρ ⊆ z.symm ⁻¹' interior V := (ball_subset_ball (min_le_right r ε)).trans hεV
  set D := ball (z x) (ρ / 2)
  have hsub : D ⊆ ball (z x) ρ := ball_subset_ball (half_le_self hρ.le)
  have hD (w) (hw : w ∈ D) : w ∈ z.target ∧ z.symm w ∈ interior V :=
    ⟨hzρ.subset_target (ball_subset_closedBall (hsub hw)), hρV (hsub hw)⟩
  have hUa : ∀ᶠ a in atTop, φ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y a) ∧ D ⊆ (φ a).target ∧
      ∀ w ∈ D, U a ∈ 𝓝 ((φ a).symm w) ∧ AnalyticAt ℂ (T a ∘ (φ a).symm) w := by
    filter_upwards [hzρ.eventually_chart, hU, hT] with a ⟨h1, _, h2, h3⟩ h4 h5
    have h6 : (φ a).symm '' D ⊆ h a '' V := h3.trans (image_mono (image_subset_iff.2
      (hρV.trans (preimage_mono interior_subset))))
    refine ⟨h1, h2, fun w hw => ?_⟩
    have h7 := ((φ a).isOpen_image_symm_of_subset_target isOpen_ball h2).mem_nhds
      (mem_image_of_mem _ hw)
    refine ⟨mem_of_superset h7 (h6.trans h4.image_subset), ?_⟩
    have h8 := analyticAt_comp_symm_of_mem_maximalAtlas h1 ((φ a).map_target (h2 hw)) (T := T a)
      (mem_of_superset h7 fun y hy => by
        obtain ⟨v, hv, rfl⟩ := h6 hy
        exact h5 v hv)
    rwa [(φ a).right_inv (h2 hw)] at h8
  have hT₀' (w) (hw : w ∈ D) : AnalyticAt ℂ (T₀ ∘ z.symm) w := by
    have h1 := analyticAt_comp_symm_of_mem_maximalAtlas hz.mem_atlas (z.map_target (hD w hw).1)
      (T := T₀) (mem_of_superset (mem_interior_iff_mem_nhds.1 (hD w hw).2) hT₀)
    rwa [z.right_inv (hD w hw).1] at h1
  obtain ⟨hys, hyt⟩ := hz.tendsto_apply hx hy
  have hxD : z x ∈ D := mem_ball_self (half_pos hρ)
  have key := tendsto_residue_div_pow isOpen_ball
    (G := fun a ζ => coefficient (φ a) ((φ a).symm ζ) (θ a))
    (g := fun ζ => coefficient z (z.symm ζ) θ₀) (F := fun a => T a ∘ (φ a).symm)
    (f := T₀ ∘ z.symm) (U := D) ?_ ?_ ?_ (hUa.mono fun a ha w hw =>
      (ha.2.2 w hw).2.differentiableAt.differentiableWithinAt) (fun w hw =>
        (hT₀' w hw).differentiableAt.differentiableWithinAt) ?_ hxD
          (deriv_comp_symm_ne_zero hz.mem_atlas hx (hT₀' _ hxD) (order_sub_eq_one
            (mem_chart_source ℂ x) (analyticAt_comp_symm_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
                (mem_of_superset hV hT₀)) hd)) hyt k
  · simp only [Function.comp_apply, z.left_inv hx] at key
    rw [residueAt_div_pow hθ₀ hz.mem_atlas hx (mem_of_superset hV fun v hv => (hVU hv).1)
      (hT₀' _ hxD)]
    refine key.congr' ?_
    filter_upwards [hUa, hys, hyt (ball_mem_nhds _ (half_pos hρ))] with a h1 h2 h3
    have h4 := h1.2.2 _ h3
    simp only [(φ a).left_inv h2] at h4 ⊢
    exact (residueAt_div_pow (hθ a) h1.1 h2 h4.1 h4.2 (k + 1)).symm
  · filter_upwards [hUa] with a ha ζ hζ
    have h1 := analyticAt_coefficient_of_mem_formsOn (hθ a) ha.1 ((φ a).map_target (ha.2.1 hζ))
      (ha.2.2 ζ hζ).1
    rw [(φ a).right_inv (ha.2.1 hζ)] at h1
    exact h1.differentiableAt.differentiableWithinAt
  · intro ζ hζ
    have h1 := analyticAt_coefficient_of_mem_formsOn hθ₀ hz.mem_atlas (z.map_target (hD ζ hζ).1)
      (mem_of_superset (mem_interior_iff_mem_nhds.1 (hD ζ hζ).2) fun v hv => (hVU hv).1)
    rw [z.right_inv (hD ζ hζ).1] at h1
    exact h1.differentiableAt.differentiableWithinAt
  · intro w hw
    have h1 := H.tendsto_coefficient_symm (hVU (interior_subset (hD w hw).2)).2
      (z.map_target (hD w hw).1) (φ := φ) (r := ρ / 2 - dist w (z x))
    rw [z.right_inv (hD w hw).1] at h1
    exact h1 (hzρ.recentre hw)
  · refine fun w hw N hN => mem_map.2 ?_
    obtain ⟨pa, ha, V', hV', h1⟩ := eventually_prod_iff.1
      ((hlim _ (interior_subset (hD w hw).2)).eventually hN)
    have h2 : IsCoordinateLimit (atTop ×ˢ 𝓝 w) (fun p => h p.1) z (z (z.symm w))
        (ρ / 2 - dist w (z x)) fun p => φ p.1 := by
      rw [z.right_inv (hD w hw).1]
      exact (hzρ.recentre hw).comp_tendsto tendsto_fst
    filter_upwards [h2.eventually_symm_mem (z.map_target (hD w hw).1) (v := Prod.snd)
      (by rw [z.right_inv (hD w hw).1]; exact tendsto_snd) hV', tendsto_fst.eventually ha]
      with p ⟨v, hv, he⟩ hp
    have h4 := h1 hp hv
    rwa [he] at h4

end RiemannSurface
