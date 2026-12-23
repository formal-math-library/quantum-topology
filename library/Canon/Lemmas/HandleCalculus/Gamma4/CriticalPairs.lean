/-
Near a cubic critical point of a slice no slice has two critical points with one value.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.CubicCritical
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Critical points near a cubic one

If two nearby critical points of a slice have one value, then along the segment between them the
derivative in its direction has three zeros, so second and third derivatives vanish somewhere on
it; in the limit a kernel direction has vanishing third derivative. The same shows that a cubic
critical point is isolated in its slice.

## Main results

* `HandleCalculus.Gamma4.eventually_not_pair`
* `HandleCalculus.Gamma4.eventually_slice_fderiv_ne_zero`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

variable {k : Param → ℝ} {O : Set Param}

/-- The applied third differential is continuous in the point and the vectors. -/
theorem continuousAt_thirdDiff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] {k : X → ℝ} {O : Set X} (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O)
    {q a b c : Y → X} {y : Y} (hy : q y ∈ O) (hq : ContinuousAt q y) (ha : ContinuousAt a y)
    (hb : ContinuousAt b y) (hc : ContinuousAt c y) :
    ContinuousAt (fun p => fderiv ℝ (fderiv ℝ (fderiv ℝ k)) (q p) (a p) (b p) (c p)) y :=
  (((((((hk.fderiv_of_isOpen (m := ∞) hO (by simp)).fderiv_of_isOpen (m := ∞) hO (by simp))
    |>.fderiv_of_isOpen (m := ∞) hO (by simp)).continuousOn.continuousAt (hO.mem_nhds hy)).comp
      hq).clm_apply ha).clm_apply hb).clm_apply hc

/-- Along segments in a slice near a cubic critical point the second differential is nonzero on the
direction in some slot, or a direction in the kernel at the point pairs with it to a nonzero third
differential. -/
theorem exists_segment_bound (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O) {q₀ : Param} (hq : q₀ ∈ O)
    (hc : IsCubicCritical (fun u => k (q₀.1, u)) q₀.2) :
    ∃ ρ > 0, Metric.ball q₀ ρ ⊆ O ∧ ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 →
      (∃ v, ∀ q ∈ Metric.ball q₀ ρ, fderiv ℝ (fderiv ℝ k) q (0, w) (0, v) ≠ 0) ∨
      ∃ w₀, (∀ v, fderiv ℝ (fderiv ℝ k) q₀ (0, v) (0, w₀) = 0) ∧ ∀ q ∈ Metric.ball q₀ ρ,
        fderiv ℝ (fderiv ℝ (fderiv ℝ k)) q (0, w) (0, w) (0, w) ≠ 0 ∧
          fderiv ℝ (fderiv ℝ (fderiv ℝ k)) q (0, w) (0, w) (0, w₀) ≠ 0 := by
  set H := fderiv ℝ (fderiv ℝ k)
  set T := fderiv ℝ H
  have hH : ContDiffOn ℝ ∞ H O := (hk.fderiv_of_isOpen (m := ∞) hO (by simp)).fderiv_of_isOpen hO
      (by simp)
  set κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => k (q₀.1, u)
  have hk0 : ContDiffAt ℝ ∞ k q₀ := hk.contDiffAt (hO.mem_nhds hq)
  have hκ : ContDiffAt ℝ ∞ κ q₀.2 :=
    hk0.comp (f := fun u => (q₀.1, u)) q₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hOs : IsOpen {u : EuclideanSpace ℝ (Fin 2) | (q₀.1, u) ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  have dk : ∀ {l : Param → ℝ}, ContDiffOn ℝ ∞ l O → ∀ y ∈ O, DifferentiableAt ℝ l y :=
    fun hl y hy => (hl.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)
  have e1 : ∀ a, ∀ u ∈ {u : EuclideanSpace ℝ (Fin 2) | (q₀.1, u) ∈ O},
      dirDeriv κ a u = dirDeriv k (0, a) (q₀.1, u) := fun a u hu => dirDeriv_slice (dk hk _ hu) _
  have e2 : ∀ a b, ∀ u ∈ {u : EuclideanSpace ℝ (Fin 2) | (q₀.1, u) ∈ O},
      dirDeriv (dirDeriv κ a) b u = dirDeriv (dirDeriv k (0, a)) (0, b) (q₀.1, u) := fun a b u hu =>
    (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T b)
      (EventuallyEq.fderiv_eq (eventually_of_mem (hOs.mem_nhds hu) (e1 a)))).trans
      (dirDeriv_slice (dk (contDiffOn_dirDeriv_infty hO hk _) _ hu) _)
  have h2 : ∀ a b, fderiv ℝ (fderiv ℝ κ) q₀.2 a b = H q₀ (0, a) (0, b) := fun a b => by
    rw [← dirDeriv_dirDeriv_eq hκ, e2 _ _ _ hq, dirDeriv_dirDeriv_eq hk0]
  have h3 : ∀ a b c, fderiv ℝ (fderiv ℝ (fderiv ℝ κ)) q₀.2 a b c = T q₀ (0, a) (0, b) (0, c) :=
    fun a b c => by
    rw [← dirDeriv_thrice_eq hκ]
    refine ((congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T a)
      (EventuallyEq.fderiv_eq (eventually_of_mem (hOs.mem_nhds hq) (e2 c b)))).trans
      (dirDeriv_slice (dk (contDiffOn_dirDeriv_infty hO (contDiffOn_dirDeriv_infty hO hk _) _) _
        hq) _)).trans ?_
    rw [dirDeriv_thrice_eq hk0]
  have hHc : Continuous fun p : Param × EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), p.2) :=
    continuous_const.prodMk continuous_snd
  let P : ℝ × EuclideanSpace ℝ (Fin 2) → Prop := fun z =>
    (∃ v, ∀ q ∈ Metric.ball q₀ z.1, H q (0, z.2) (0, v) ≠ 0) ∨
      ∃ w₀, (∀ v, H q₀ (0, v) (0, w₀) = 0) ∧ ∀ q ∈ Metric.ball q₀ z.1,
        T q (0, z.2) (0, z.2) (0, z.2) ≠ 0 ∧ T q (0, z.2) (0, z.2) (0, w₀) ≠ 0
  have hsymm : ∀ a b, H q₀ (0, a) (0, b) = H q₀ (0, b) (0, a) := fun a b =>
    fderiv_fderiv_symm hk0 _ _
  have hloc : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ᶠ z in 𝓝 ((0 : ℝ), w), P z :=
      by
    intro w hw
    by_cases hv : ∃ v, H q₀ (0, w) (0, v) ≠ 0
    · obtain ⟨v, hv⟩ := hv
      have hc : ∀ᶠ p in 𝓝 (q₀, w), H p.1 (0, p.2) (0, v) ≠ 0 :=
        ((((hH.continuousOn.continuousAt (hO.mem_nhds hq)).comp (x := (q₀, w))
          continuousAt_fst).clm_apply hHc.continuousAt).clm_apply
            continuousAt_const).eventually_ne hv
      obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1 hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), w) he] with z hz
      rw [← ball_prod_same] at hz
      refine .inl ⟨v, fun q hq' => hball (q, z.2) ?_⟩
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (le_of_lt ((le_abs_self _).trans_lt (by
        simpa [Real.dist_eq] using hz.1))) hq', hz.2⟩
    · push Not at hv
      have hw0 : w ≠ 0 := Metric.ne_of_mem_sphere hw one_ne_zero
      have hT0 : T q₀ (0, w) (0, w) (0, w) ≠ 0 := by
        rw [← h3]
        exact hc.2.2 w hw0 (ContinuousLinearMap.ext fun b => by rw [h2, hv]; simp)
      have hTc : ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), Continuous u →
          ContinuousAt (fun p : Param × EuclideanSpace ℝ (Fin 2) =>
            T p.1 (0, p.2) (0, p.2) (0, u p.2)) (q₀, w) := fun u hu =>
        continuousAt_thirdDiff hO hk hq continuousAt_fst hHc.continuousAt hHc.continuousAt
          (continuous_const.prodMk (hu.comp continuous_snd)).continuousAt
      obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (((hTc id continuous_id).eventually_ne hT0).and
          ((hTc (fun _ => w) continuous_const).eventually_ne hT0))
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), w) he] with z hz
      rw [← ball_prod_same] at hz
      refine .inr ⟨w, fun v => by rw [hsymm]; exact hv v, fun q hq' => hball (q, z.2) ?_⟩
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (le_of_lt ((le_abs_self _).trans_lt (by
        simpa [Real.dist_eq] using hz.1))) hq', hz.2⟩
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, P (r, w) :=
    (isCompact_sphere 0 1).eventually_forall_of_forall_eventually hloc
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hO q₀ hq
  obtain ⟨r, ⟨hr, hre⟩, hr0⟩ := (((hev.and (eventually_le_nhds he)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨r, hr0, (Metric.ball_subset_ball hre).trans hball,
    fun w hw => hr w (mem_sphere_zero_iff_norm.2 hw)⟩

/-- Derivatives along a segment in a slice. -/
theorem hasDerivAt_segment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Param → G}
    {t s : ℝ} {u w : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (t, u + s • w)) :
    HasDerivAt (fun s => f (t, u + s • w)) (fderiv ℝ f (t, u + s • w) (0, w)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk
    (by simpa using ((hasDerivAt_id s).smul_const w).const_add u))

/-- A segment with ends in a ball of the parameter space stays there. -/
theorem segment_mem_ball {q₀ : Param} {ρ t : ℝ} {u u' : EuclideanSpace ℝ (Fin 2)}
    (hu : (t, u) ∈ Metric.ball q₀ ρ) (hu' : (t, u') ∈ Metric.ball q₀ ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) ‖u' - u‖) (hne : u ≠ u') :
    (t, u + s • (‖u' - u‖⁻¹ • (u' - u))) ∈ Metric.ball q₀ ρ := by
  have hl : 0 < ‖u' - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have h := (convex_ball q₀ ρ).add_smul_mem (x := (t, u)) (y := ((0 : ℝ), u' - u)) hu
    (by simpa using hu') (t := s / ‖u' - u‖)
    ⟨div_nonneg hs.1 hl.le, (div_le_one hl).2 hs.2⟩
  simpa [smul_smul, div_eq_mul_inv] using h

/-- **No two critical points with one value near a cubic one.** -/
theorem eventually_not_pair (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O) {q₀ : Param} (hq : q₀ ∈ O)
    (hc : IsCubicCritical (fun u => k (q₀.1, u)) q₀.2) :
    ∃ N ∈ 𝓝 q₀, ∀ (t : ℝ) (u u' : EuclideanSpace ℝ (Fin 2)), (t, u) ∈ N → (t, u') ∈ N →
      (∀ v, fderiv ℝ k (t, u) (0, v) = 0) → (∀ v, fderiv ℝ k (t, u') (0, v) = 0) →
      k (t, u) = k (t, u') → u = u' := by
  obtain ⟨ρ, hρ, hρO, hρw⟩ := exists_segment_bound hO hk hq hc
  refine ⟨Metric.ball q₀ ρ, Metric.ball_mem_nhds _ hρ, fun t u u' hu hu' h1 h1' hv => ?_⟩
  by_contra hne
  set l := ‖u' - u‖
  have hl : 0 < l := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  set w := l⁻¹ • (u' - u)
  have hmem : ∀ s ∈ Icc (0 : ℝ) l, (t, u + s • w) ∈ Metric.ball q₀ ρ := fun s hs =>
    segment_mem_ball hu hu' hs hne
  have hk1 : ContDiffOn ℝ ∞ (fderiv ℝ k) O := hk.fderiv_of_isOpen hO (by simp)
  have hk2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ k)) O := hk1.fderiv_of_isOpen hO (by simp)
  have d0 : ∀ s ∈ Icc (0 : ℝ) l, HasDerivAt (fun s => k (t, u + s • w))
      (fderiv ℝ k (t, u + s • w) (0, w)) s := fun s hs => hasDerivAt_segment
    ((hk.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hρO (hmem s hs))))
  have d1 : ∀ v, ∀ s ∈ Icc (0 : ℝ) l, HasDerivAt (fun s => fderiv ℝ k (t, u + s • w) (0, v))
      (fderiv ℝ (fderiv ℝ k) (t, u + s • w) (0, w) (0, v)) s := fun v s hs => by
    simpa using (hasDerivAt_segment ((hk1.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hρO (hmem s hs))))).clm_apply (hasDerivAt_const s ((0 : ℝ), v))
  have d2 : ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivAt (fun s => fderiv ℝ (fderiv ℝ k) (t, u + s • w) (0, w) (0, w))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ k)) (t, u + s • w) (0, w) (0, w) (0, w)) s := fun s hs => by
    simpa using (((hasDerivAt_segment ((hk2.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hρO (hmem s hs))))).clm_apply (hasDerivAt_const s ((0 : ℝ), w)))).clm_apply
        (hasDerivAt_const s ((0 : ℝ), w))
  have hend : u + l • w = u' := by simp [w, smul_smul, hl.ne']
  have rolle : ∀ {f f' : ℝ → ℝ} {a b : ℝ}, 0 ≤ a → a < b → b ≤ l →
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivAt f (f' s) s) → f a = f b → ∃ c ∈ Ioo a b, f' c = 0 :=
    fun ha hab hb hd he => exists_hasDerivAt_eq_zero hab
      (fun s hs => (hd s ⟨ha.trans hs.1, hs.2.trans hb⟩).continuousAt.continuousWithinAt) he
      fun s hs => hd s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl, inv_mul_cancel₀ hl.ne']
  rcases hρw w hw with ⟨v, hv'⟩ | ⟨w₀, -, hT⟩
  · obtain ⟨c, hc, hc0⟩ := rolle le_rfl hl le_rfl (d1 v) (by simp [hend, h1, h1'])
    exact hv' _ (hmem c (Ioo_subset_Icc_self hc)) hc0
  · obtain ⟨ξ, hξ, hξ0⟩ := rolle le_rfl hl le_rfl d0 (by simp [hend, hv])
    obtain ⟨ξ₁, hξ₁, h₁⟩ := rolle le_rfl hξ.1 hξ.2.le (d1 w) (by simp [h1, hξ0])
    obtain ⟨ξ₂, hξ₂, h₂⟩ := rolle hξ.1.le hξ.2 le_rfl (d1 w) (by simp [hend, h1', hξ0])
    obtain ⟨η, hη, hη0⟩ := rolle hξ₁.1.le (hξ₁.2.trans hξ₂.1) hξ₂.2.le d2 (h₁.trans h₂.symm)
    exact (hT _ (hmem η ⟨hξ₁.1.le.trans hη.1.le, hη.2.le.trans hξ₂.2.le⟩)).1 hη0

/-- **A cubic critical point is isolated in its slice.** -/
theorem eventually_slice_fderiv_ne_zero (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O) {q₀ : Param}
    (hq : q₀ ∈ O) (hc : IsCubicCritical (fun u => k (q₀.1, u)) q₀.2) :
    ∀ᶠ u in 𝓝[≠] q₀.2, ∃ v, fderiv ℝ k (q₀.1, u) (0, v) ≠ 0 := by
  obtain ⟨ρ, hρ, hρO, hρw⟩ := exists_segment_bound hO hk hq hc
  have h0 : ∀ v, fderiv ℝ k q₀ (0, v) = 0 := fun v => by
    have := dirDeriv_slice ((hk.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq)) v
    simpa [dirDeriv, hc.1] using this.symm
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q₀.2 hρ),
    self_mem_nhdsWithin] with u' hu' (hne' : u' ≠ q₀.2)
  by_contra! h1
  set u := q₀.2
  set t := q₀.1
  have hu : (t, u) ∈ Metric.ball q₀ ρ := Metric.mem_ball_self hρ
  have hu'' : (t, u') ∈ Metric.ball q₀ ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [t] using hρ, hu'⟩
  set l := ‖u' - u‖
  have hl : 0 < l := norm_pos_iff.2 (sub_ne_zero.2 hne')
  set w := l⁻¹ • (u' - u)
  have hmem : ∀ s ∈ Icc (0 : ℝ) l, (t, u + s • w) ∈ Metric.ball q₀ ρ := fun s hs =>
    segment_mem_ball hu hu'' hs (Ne.symm hne')
  have hk1 : ContDiffOn ℝ ∞ (fderiv ℝ k) O := hk.fderiv_of_isOpen hO (by simp)
  have hk2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ k)) O := hk1.fderiv_of_isOpen hO (by simp)
  have d1 : ∀ v, ∀ s ∈ Icc (0 : ℝ) l, HasDerivAt (fun s => fderiv ℝ k (t, u + s • w) (0, v))
      (fderiv ℝ (fderiv ℝ k) (t, u + s • w) (0, w) (0, v)) s := fun v s hs => by
    simpa using (hasDerivAt_segment ((hk1.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hρO (hmem s hs))))).clm_apply (hasDerivAt_const s ((0 : ℝ), v))
  have hend : u + l • w = u' := by simp [w, smul_smul, hl.ne']
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl, inv_mul_cancel₀ hl.ne']
  have rolle1 : ∀ v, ∃ c ∈ Ioo 0 l, fderiv ℝ (fderiv ℝ k) (t, u + c • w) (0, w) (0, v) = 0 :=
    fun v => exists_hasDerivAt_eq_zero hl
      (fun s hs => (d1 v s hs).continuousAt.continuousWithinAt) (by simp [hend, h1, h0, t, u])
      fun s hs => d1 v s (Ioo_subset_Icc_self hs)
  rcases hρw w hw with ⟨v, hv'⟩ | ⟨w₀, hker, hT⟩
  · obtain ⟨c, hc', hc0⟩ := rolle1 v
    exact hv' _ (hmem c (Ioo_subset_Icc_self hc')) hc0
  · obtain ⟨c, hc', hc0⟩ := rolle1 w₀
    have d2 : ∀ s ∈ Icc (0 : ℝ) c,
        HasDerivAt (fun s => fderiv ℝ (fderiv ℝ k) (t, u + s • w) (0, w) (0, w₀))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ k)) (t, u + s • w) (0, w) (0, w) (0, w₀)) s := fun s hs => by
      simpa using (((hasDerivAt_segment ((hk2.differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds (hρO (hmem s ⟨hs.1, hs.2.trans hc'.2.le⟩))))).clm_apply
          (hasDerivAt_const s ((0 : ℝ), w)))).clm_apply (hasDerivAt_const s ((0 : ℝ), w₀))
    obtain ⟨η, hη, hη0⟩ := exists_hasDerivAt_eq_zero hc'.1
      (fun s hs => (d2 s hs).continuousAt.continuousWithinAt)
      (by rw [hc0]; simpa [t, u] using hker w) fun s hs => d2 s (Ioo_subset_Icc_self hs)
    exact (hT _ (hmem η ⟨hη.1.le, hη.2.le.trans hc'.2.le⟩)).2 hη0

end HandleCalculus.Gamma4

end
