/-
Limits of invariant discs and of their boundedly moving elements.
-/
import Canon.Lemmas.Kleinian.Gluing.LimitDifferential
import Canon.Lemmas.Kleinian.Gluing.Short.InvariantDisc
import Canon.Lemmas.Kleinian.Univalent.NormalFamily
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Limits of invariant discs

When charts of invariant discs converge locally uniformly to an injection, points of the
half-plane converge as soon as their images converge to a point of the limit image, and elements
with bounded entries that move the base point boundedly have limit transformations which the
limit chart carries to limits of the isometries.

## Main results

* `Kleinian.Gluing.tendsto_of_tendsto_chart`, `Kleinian.Gluing.exists_tendsto_preimage`: preimages.
* `Kleinian.Gluing.exists_limit_transformation`: limit transformations.
-/

open Complex Metric Set Filter Topology Kleinian.Deformation Kleinian.Univalent
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- Along an ultrafilter matrices with bounded entries converge. -/
theorem exists_tendsto_of_entries_le {ι : Type*} (l : Ultrafilter ι) {g : ι → SL(2, ℂ)} {B : ℝ}
    (h : ∀ᶠ n in (l : Filter ι), ∀ i j, ‖g n i j‖ ≤ B) :
    ∃ M, Tendsto g l (𝓝 M) := by
  obtain ⟨M, -, hM⟩ := (isCompact_setOf_entries_le B).ultrafilter_le_nhds (l.map g)
    (le_principal_iff.2 h)
  exact ⟨M, hM⟩

/-- Along an ultrafilter points at bounded distance converge. -/
theorem exists_tendsto_of_dist_le {ι X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (l : Ultrafilter ι) {σ : ι → X} {τ : X} {R : ℝ}
    (h : ∀ᶠ n in (l : Filter ι), dist (σ n) τ ≤ R) :
    ∃ σ' ∈ closedBall τ R, Tendsto σ l (𝓝 σ') := by
  obtain ⟨σ', hσ', hlim⟩ := (isCompact_closedBall τ R).ultrafilter_le_nhds (l.map σ)
    (le_principal_iff.2 h)
  exact ⟨σ', hσ', hlim⟩

/-- The disc coordinate is continuous. -/
theorem continuous_discCoord (τ : ℍ) : Continuous (discCoord τ) := by
  refine (UpperHalfPlane.continuous_coe.sub continuous_const).div
    (UpperHalfPlane.continuous_coe.sub continuous_const) fun w h => ?_
  have h1 := congrArg Complex.im (sub_eq_zero.1 h)
  simp at h1
  linarith [τ.im_pos, w.im_pos]

variable {ι : Type*} {l : Filter ι} {k : ι → ℂ → ℂ} {K : ℂ → ℂ}

/-- Values of converging charts at converging points converge. -/
theorem tendsto_chart_discCoord [l.NeBot] (hk : ∀ n, DifferentiableOn ℂ (k n) (ball 0 1))
    (hlim : TendstoLocallyUniformlyOn k K l (ball 0 1)) {σ : ι → ℍ} {τ : ℍ}
    (hσ : Tendsto σ l (𝓝 τ)) :
    Tendsto (fun n => k n (discCoord UpperHalfPlane.I (σ n))) l
      (𝓝 (K (discCoord UpperHalfPlane.I τ))) :=
  hlim.tendsto_comp
    ((hlim.differentiableOn (.of_forall hk) isOpen_ball).continuousOn.continuousWithinAt
      (discCoord_mem_ball _ _))
    (discCoord_mem_ball _ _)
    (tendsto_nhdsWithin_iff.2 ⟨((continuous_discCoord _).tendsto τ).comp hσ,
      .of_forall fun _ => discCoord_mem_ball _ _⟩)

/-- Recentred, the charts converge as well. -/
theorem tendstoLocallyUniformlyOn_pointChart
    (hlim : TendstoLocallyUniformlyOn k K l (ball 0 1)) (τ : ℍ) :
    TendstoLocallyUniformlyOn (fun n => pointChart (k n) τ) (pointChart K τ) l (ball 0 1) := by
  obtain ⟨hd, -, him⟩ := pointChart_spec (k := id) differentiableOn_id (injOn_id _) τ
  have hmaps : MapsTo (pointChart id τ) (ball 0 1) (ball 0 1) := fun u hu =>
    by simpa using him.subset (mem_image_of_mem _ hu)
  exact hlim.comp (pointChart id τ) hmaps hd.continuousOn

/-- Points converge if their images converge to the image of a point under the limit chart. -/
theorem tendsto_of_tendsto_chart [l.NeBot] (hk : ∀ n, DifferentiableOn ℂ (k n) (ball 0 1))
    (hki : ∀ n, InjOn (k n) (ball 0 1)) (hlim : TendstoLocallyUniformlyOn k K l (ball 0 1))
    (hK : InjOn K (ball 0 1)) {σ : ι → ℍ} {τ : ℍ}
    (h : Tendsto (fun n => k n (discCoord UpperHalfPlane.I (σ n))) l
      (𝓝 (K (discCoord UpperHalfPlane.I τ)))) : Tendsto σ l (𝓝 τ) := by
  have hd := fun n => pointChart_spec (hk n) (hki n) τ
  obtain ⟨hKd, hKi, -⟩ :=
    pointChart_spec (hlim.differentiableOn (.of_forall hk) isOpen_ball) hK τ
  have hderiv : Tendsto (fun n => ‖deriv (pointChart (k n) τ) 0‖) l
      (𝓝 ‖deriv (pointChart K τ) 0‖) :=
    (((tendstoLocallyUniformlyOn_pointChart hlim τ).deriv (.of_forall fun n => (hd n).1)
      isOpen_ball).tendsto_at (mem_ball_self one_pos)).norm
  have hpos : 0 < ‖deriv (pointChart K τ) 0‖ := norm_pos_iff.2
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hKd hKi (mem_ball_self one_pos))
  have hsmall : Tendsto (fun n => 320 * ‖k n (discCoord UpperHalfPlane.I (σ n)) -
      k n (discCoord UpperHalfPlane.I τ)‖) l (𝓝 0) := by
    simpa using
      ((h.sub (tendsto_chart_discCoord hk hlim (tendsto_const_nhds (x := τ)))).norm.const_mul 320)
  have hu : Tendsto (fun n => ‖discCoord τ (σ n)‖) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (by simpa using hsmall.div hderiv hpos.ne')
    filter_upwards [hderiv.eventually (lt_mem_nhds hpos)] with n hn
    rw [Pi.div_apply, le_div_iff₀ hn, mul_comm]
    simpa [pointChart_discCoord, pointChart_zero] using
      mul_norm_le_norm_sub (hd n).1 (hd n).2.1 (discCoord_mem_ball τ (σ n))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h0 : 0 < Real.tanh (ε / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (half_pos hε)) (Real.cosh_pos _)
  filter_upwards [hu.eventually (gt_mem_nhds h0)] with n hn
  rw [norm_discCoord, ← Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh] at hn
  linarith

/-- Points converging to a point of the limit image are eventually images of points converging to
its preimage. -/
theorem exists_tendsto_preimage [l.NeBot] (hk : ∀ n, DifferentiableOn ℂ (k n) (ball 0 1))
    (hki : ∀ n, InjOn (k n) (ball 0 1)) (hlim : TendstoLocallyUniformlyOn k K l (ball 0 1))
    (hK : InjOn K (ball 0 1)) {z : ι → ℂ} {τ : ℍ}
    (hz : Tendsto z l (𝓝 (K (discCoord UpperHalfPlane.I τ)))) :
    ∃ σ : ι → ℍ, (∀ᶠ n in l, k n (discCoord UpperHalfPlane.I (σ n)) = z n) ∧
      Tendsto σ l (𝓝 τ) := by
  classical
  have hKd := hlim.differentiableOn (.of_forall hk) isOpen_ball
  obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_image_ball hKd hK).mem_nhds
      (mem_image_of_mem K (discCoord_mem_ball UpperHalfPlane.I τ)))
  have hev : ∀ᶠ n in l, ∃ σ : ℍ, k n (discCoord UpperHalfPlane.I σ) = z n := by
    filter_upwards [eventually_subset_image hk hki hlim hK (isCompact_closedBall _ ρ) hsub,
      hz.eventually (closedBall_mem_nhds _ hρ)] with n hn hn'
    obtain ⟨u, hu, e⟩ := hn hn'
    obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
    exact ⟨σ, e⟩
  refine ⟨fun n => if h : ∃ σ : ℍ, k n (discCoord UpperHalfPlane.I σ) = z n then h.choose else τ,
    ?_, ?_⟩
  · filter_upwards [hev] with n hn
    rw [dif_pos hn]
    exact hn.choose_spec
  · refine tendsto_of_tendsto_chart hk hki hlim hK (hz.congr' ?_)
    filter_upwards [hev] with n hn
    rw [dif_pos hn]
    exact hn.choose_spec.symm

variable {G : ι → Subgroup SL(2, ℂ)} [∀ n, MulAction (G n) ℍ]

/-- **Limit transformations.**  Elements with bounded entries that move the base point boundedly
tend along an ultrafilter to a transformation, which the limit chart carries to the limit of the
isometries. -/
theorem exists_limit_transformation {l : Ultrafilter ι} (hd : ∀ n, InvariantDisc (G n) (k n))
    (hlim : TendstoLocallyUniformlyOn k K l (ball 0 1)) {g : ∀ n, G n} {B R : ℝ}
    (hB : ∀ᶠ n in (l : Filter ι), ∀ i j, ‖(g n : SL(2, ℂ)) i j‖ ≤ B)
    (hR : ∀ᶠ n in (l : Filter ι), dist UpperHalfPlane.I (g n • UpperHalfPlane.I) ≤ R) :
    ∃ M : SL(2, ℂ), Tendsto (fun n => (g n : SL(2, ℂ))) l (𝓝 M) ∧ ∀ τ : ℍ, ∃ τ' : ℍ,
      Tendsto (fun n => g n • τ) l (𝓝 τ') ∧
      M 1 0 * K (discCoord UpperHalfPlane.I τ) + M 1 1 ≠ 0 ∧
      moebiusMap M (K (discCoord UpperHalfPlane.I τ)) = K (discCoord UpperHalfPlane.I τ') := by
  obtain ⟨M, hM⟩ := exists_tendsto_of_entries_le l hB
  refine ⟨M, hM, fun τ => ?_⟩
  set R' := R + 2 * dist UpperHalfPlane.I τ
  have hτ : ∀ᶠ n in (l : Filter ι), dist τ (g n • τ) ≤ R' := hR.mono fun n hn => by
    have := (hd n).isIsometricSMul
    have h := dist_triangle4 τ UpperHalfPlane.I (g n • UpperHalfPlane.I) (g n • τ)
    rw [dist_smul] at h
    linarith [dist_comm τ UpperHalfPlane.I]
  obtain ⟨τ', -, hτ'⟩ := exists_tendsto_of_dist_le l
    (hτ.mono fun n hn => (dist_comm _ _).trans_le hn)
  obtain ⟨C, hC1, hC⟩ := InvariantDisc.exists_entries_le R'
  have hk := fun n => (hd n).differentiableOn
  have hw := tendsto_chart_discCoord hk hlim (tendsto_const_nhds (x := τ))
  have hent : ∀ i j, Tendsto (fun n => (g n : SL(2, ℂ)) i j) l (𝓝 (M i j)) := fun i j =>
    ((show Continuous fun h : SL(2, ℂ) => h i j from
      continuous_induced_dom.matrix_elem i j).tendsto M).comp hM
  have hden := ((hent 1 0).mul hw).add (hent 1 1)
  have hne : M 1 0 * K (discCoord UpperHalfPlane.I τ) + M 1 1 ≠ 0 := by
    refine norm_pos_iff.1 (lt_of_lt_of_le (one_div_pos.2 (zero_lt_one.trans_le hC1)) ?_)
    refine ge_of_tendsto hden.norm (hτ.mono fun n hn => ?_)
    have h := (hC (G n) (k n) (hd n) (g n) τ hn).1
    rwa [(inCoordinate_apply _ _ _).2.2.2, pointChart_zero] at h
  refine ⟨τ', hτ', hne, tendsto_nhds_unique ?_ (tendsto_chart_discCoord hk hlim hτ')⟩
  simp only [(hd _).apply_smul]
  exact (((hent 0 0).mul hw).add (hent 0 1)).div hden hne

end Kleinian.Gluing
