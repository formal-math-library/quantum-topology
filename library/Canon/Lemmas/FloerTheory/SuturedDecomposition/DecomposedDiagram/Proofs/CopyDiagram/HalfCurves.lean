/-
Half trajectories into zeros, in the diagram and in a copy of the cut model.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Copy
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Middle

/-!
# Half trajectories into zeros

A half trajectory into a zero may start at any point of its trajectory between the extreme
levels.  Half trajectories into zeros from the middle level of a copy of the cut model correspond
to those from the level zero of the diagram that do not cross the surface.

## Main results

* `FarFloer.Sutured.exists_halfCurve_of_reaches`
* `FarFloer.Sutured.CutData.IsModelCopy.exists_halfCurve_copy`
* `FarFloer.Sutured.CutData.IsModelCopy.exists_halfCurve_diagram`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured Manifold

/-- A function of the reals monotone on a half line is between its value at zero and its
limit. -/
private theorem abs_le_max_of_tendsto {φ : ℝ → ℝ} {L : ℝ} {s : Set ℝ} {l : Filter ℝ}
    (hsl : s = Iic 0 ∧ l = atBot ∨ s = Ici 0 ∧ l = atTop) (hφ : MonotoneOn φ s)
    (hlim : Tendsto φ l (𝓝 L)) {r : ℝ} (hr : r ∈ s) : |φ r| ≤ max |φ 0| |L| := by
  rcases hsl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : φ r ≤ φ 0 := hφ hr self_mem_Iic hr
    have h2 : L ≤ φ r := le_of_tendsto hlim (by
      filter_upwards [eventually_le_atBot r] with u hu using hφ (hu.trans hr) hr hu)
    exact (abs_le_max_abs_abs h2 h1).trans_eq (max_comm _ _)
  · have h1 : φ 0 ≤ φ r := hφ self_mem_Ici hr hr
    have h2 : φ r ≤ L := ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop r] with u hu using hφ hr (le_trans hr hu) hu)
    exact abs_le_max_abs_abs h1 h2

/-- A half line contains zero, is convex and is eventually everything of its filter. -/
private theorem halfLine_spec {s : Set ℝ} {l : Filter ℝ}
    (hsl : s = Iic 0 ∧ l = atBot ∨ s = Ici 0 ∧ l = atTop) :
    s.OrdConnected ∧ (0 : ℝ) ∈ s ∧ (∀ᶠ r in l, r ∈ s) ∧ l.NeBot ∧
      ∀ t, Tendsto (fun r => r + t) l l := by
  rcases hsl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ordConnected_Iic, self_mem_Iic, eventually_le_atBot 0, inferInstance,
      fun t => tendsto_atBot_add_const_right _ t tendsto_id⟩
  · exact ⟨ordConnected_Ici, self_mem_Ici, eventually_ge_atTop 0, inferInstance,
      fun t => tendsto_atTop_add_const_right _ t tendsto_id⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {s : Set ℝ} {l : Filter ℝ}

/-- **A half trajectory may start anywhere on its trajectory.** -/
theorem exists_halfCurve_of_reaches (hsl : s = Iic 0 ∧ l = atBot ∨ s = Ici 0 ∧ l = atTop)
    {q x a : M} {t : ℝ} (h : CurveReaches D.field q t x) (hq : |D.height q| < 1)
    (hx : |D.height x| < 1) (ha : |D.height a| < 1) {c : ℝ → M}
    (hc : IsMIntegralCurveOn c D.field s) (hc0 : c 0 = q) (hlim : Tendsto c l (𝓝 a)) :
    ∃ c' : ℝ → M, IsMIntegralCurveOn c' D.field s ∧ c' 0 = x ∧ Tendsto c' l (𝓝 a) ∧
      ∀ r ∈ s, CurveReaches D.field q (r + t) (c' r) ∧ |D.height (c' r)| < 1 := by
  have hgl := D.isGradientLike
  obtain ⟨hso, h0, hev, -, hshift⟩ := halfLine_spec hsl
  set S₀ := max (max |D.height q| |D.height x|) |D.height a|
  have hS₀ : S₀ < 1 := max_lt (max_lt hq hx) ha
  obtain ⟨σ, hσ0, hσ1⟩ := exists_between hS₀
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    (((abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hσ0.le) hσ1
    fun p => hgl.abs_lt_one_of_zero
  have hold : ∀ u ∈ s, CurveReaches D.field q u (c u) ∧ |D.height (c u)| ≤ S₀ := fun u hu => by
    refine ⟨by simpa [hc0] using CurveReaches.of_curve hc hso h0 hu,
      (abs_le_max_of_tendsto hsl (hgl.monotoneOn_height D.tori_eq_empty hso hc)
        ((hgl.2.1.continuous.tendsto a).comp hlim) hu).trans ?_⟩
    rw [Function.comp_apply, hc0]
    exact max_le_max (le_max_left _ _) le_rfl
  have hreach : ∀ u, u ∈ s ∨ u ∈ uIcc 0 t →
      CurveReaches D.field q u (Θ u q) ∧ |D.height (Θ u q)| ≤ S₀ := fun u hu => by
    obtain ⟨y, hy, hyS⟩ : ∃ y, CurveReaches D.field q u y ∧ |D.height y| ≤ S₀ := by
      rcases hu with hu | hu
      · exact ⟨c u, hold u hu⟩
      obtain ⟨c₁, hc₁, rfl, rfl⟩ := h
      exact ⟨c₁ u, ⟨c₁, hc₁.mono (uIcc_subset_uIcc_left hu), rfl, rfl⟩,
        (BalancedDiagram.abs_height_le_max hc₁ hu).trans (le_max_left _ _)⟩
    rw [BalancedDiagram.flow_eq_of_reaches hΘ hvw
      (((le_max_left _ _).trans (le_max_left _ _)).trans hσ0.le) (hyS.trans hσ0.le) hy]
    exact ⟨hy, hyS⟩
  have htime : ∀ r ∈ s, r + t ∈ s ∨ r + t ∈ uIcc 0 t := fun r hr => by
    rcases hsl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases le_total (r + t) 0 with hle | hle
      · exact Or.inl hle
      · exact Or.inr (mem_uIcc.2 (Or.inl ⟨hle, by linarith [show r ≤ 0 from hr]⟩))
    · rcases le_total 0 (r + t) with hle | hle
      · exact Or.inl hle
      · exact Or.inr (mem_uIcc.2 (Or.inr ⟨by linarith [show 0 ≤ r from hr], hle⟩))
  refine ⟨fun r => Θ (r + t) q, fun r hr => ?_, ?_, ?_,
    fun r hr => ⟨(hreach _ (htime r hr)).1, (hreach _ (htime r hr)).2.trans_lt hS₀⟩⟩
  · rw [← hvw _ ((hreach _ (htime r hr)).2.trans hσ0.le)]
    exact ((hΘ.isMIntegralCurve q).comp_add t r).hasMFDerivWithinAt
  · show Θ (0 + t) q = x
    rw [zero_add]
    exact (hreach t (Or.inr right_mem_uIcc)).1.eq hgl.1 h
  · refine (hlim.comp (hshift t)).congr' ?_
    filter_upwards [(hshift t).eventually hev] with r hr
    exact (hold _ hr).1.eq hgl.1 (hreach _ (Or.inl hr)).1

namespace CutData.IsModelCopy

variable {C : SurfaceCut D.Surface} {S : DecomposingSurface γ} {K : CutData D C S}
  {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M} {a : ℝ}
  (hK : K.IsModelCopy γN e a)
  {w : ∀ q : MN, TangentSpace (𝓡∂ 3) q}
  (hw : ∀ q, 1 / 4 ≤ K.radius (e q) → mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (w q) = D.field (e q))
  {z : C.Decomposed} {t₀ : ℝ} {q a₀ : MN} (hp : D.IsOnPiece C S z t₀ (e q))

include hK hw hp

/-- **A half trajectory from the level zero that does not cross the surface is in the copy.** -/
theorem exists_halfCurve_copy
    (hsl : s = Iic 0 ∧ l = atBot ∧ z ∈ range C.liftA ∨
      s = Ici 0 ∧ l = atTop ∧ z ∈ range C.liftB)
    (hρ : 1 / 2 < K.rho z) (hH : K.level (e q) = 0) (h0 : D.field (e a₀) = 0) {c : ℝ → M}
    (hc : IsMIntegralCurveOn c D.field s) (hc0 : c 0 = D.inclusion (C.proj z))
    (hlim : Tendsto c l (𝓝 (e a₀))) :
    ∃ cN : ℝ → MN, IsMIntegralCurveOn cN w s ∧ cN 0 = q ∧ Tendsto cN l (𝓝 a₀) := by
  classical
  have hsl' : s = Iic 0 ∧ l = atBot ∨ s = Ici 0 ∧ l = atTop :=
    hsl.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  obtain ⟨hso, hs0, hev, hne, -⟩ := halfLine_spec hsl'
  have hgl := D.isGradientLike
  have hlev : |D.height (D.inclusion (C.proj z))| < 1 := by
    rw [(D.inclusion_mem_level _).2, abs_zero]; exact one_pos
  obtain ⟨c', hc', hc'0, hlim', hc'r⟩ := exists_halfCurve_of_reaches hsl' hp.1 hlev
    (D.abs_height_lt_one_of_interior hp.2.1.1) (hgl.abs_lt_one_of_zero h0) hc hc0 hlim
  have hU : ∀ r ∈ s, c' r ∈ (𝓡∂ 3).interior M \ S.carrier := fun r hr => by
    obtain ⟨hr1, hr2⟩ := hc'r r hr
    refine ⟨(BalancedDiagram.mem_interior_iff_of_reaches hr1 hlev hr2).1
      (D.inclusion_mem_level _).1, fun hS => ?_⟩
    obtain ⟨hA, hB⟩ := hp.2.2 _ _ hS hr1
    rcases hsl with ⟨rfl, -, hz⟩ | ⟨rfl, -, hz⟩
    · linarith [hA hz, show r ≤ 0 from hr]
    · linarith [hB hz, show 0 ≤ r from hr]
  have hR : ∀ r ∈ s, 1 / 2 < K.radius (c' r) := fun r hr => by
    rw [K.radius_eq_of_curve hso hc' hU hr hs0, hc'0]
    exact K.isCutModel.half_lt z t₀ _ hp hρ
  have hδ := K.isCutModel.delta_mem
  have hdom : ∀ r ∈ s, c' r ∈ K.domain := fun r hr =>
    ⟨hU r hr, by linarith [hR r hr, hδ.2]⟩
  have hne0 : ∀ r ∈ s, D.field (c' r) ≠ 0 := fun r hr h => by
    have h1 := apply_eq_of_field_eq_zero hgl.1 hso hc' hr hs0 h
    rw [hc'0] at h1
    exact K.level_ne_zero_of_field_eq_zero (h1 ▸ h) hH
  have hmono : MonotoneOn (K.level ∘ c') s := fun r hr r' hr' hrr => by
    rcases hrr.eq_or_lt with rfl | hlt
    · exact le_rfl
    exact (K.isCutModel.height_lt c' r r' hlt (hc'.mono (hso.out hr hr'))
      (fun u hu => hdom u (hso.out hr hr' hu)) (hne0 r hr)).le
  have hlow : ∀ r ∈ s, steepProfile K.width K.profile (K.level (c' r)) < K.radius (c' r) :=
    fun r hr => by
      have hle := abs_le_max_of_tendsto hsl' hmono ((K.isCutModel.continuousOn_height.continuousAt
        (K.isOpen_domain.mem_nhds (K.mem_domain_of_field_eq_zero h0))).tendsto.comp hlim') hr
      rw [Function.comp_apply, Function.comp_apply, hc'0, hH, abs_zero,
        max_eq_right (abs_nonneg _)] at hle
      have hsmall : |K.level (c' r)| ≤ 1 / 2 :=
        hle.trans ((K.isCutModel.apply_zero _ h0).1.le.trans (by norm_num))
      rw [K.isBandProfile.steepProfile_of_abs_le hsmall]
      have h2 : K.level (c' r) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (K.level (c' r))]
      nlinarith [mul_le_mul_of_nonneg_left h2 hδ.1.le, hδ.2, hR r hr]
  choose g hgi hge using fun (r : ℝ) (hr : r ∈ s) => hK.exists_preimage (hU r hr) (hlow r hr)
  set cN : ℝ → MN := fun r => if h : r ∈ s then g r h else q
  have hcN : ∀ r ∈ s, e (cN r) = c' r := fun r hr => by simp only [cN, dif_pos hr, hge]
  have hcomp : IsMIntegralCurveOn (e ∘ cN) D.field s := fun r hr => by
    rw [Function.comp_apply, hcN r hr]
    exact (hc' r hr).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall hcN) (hcN r hr)
  refine ⟨cN, hK.isMIntegralCurveOn_lift hcomp
    (hK.isEmbedding.isInducing.continuousOn_iff.2 hcomp.continuousOn) (fun r hr => ?_)
    (fun r hr => hw _ ?_), hK.isEmbedding.injective ((hcN 0 hs0).trans hc'0), ?_⟩
  · simp only [cN, dif_pos hr, hgi]
  · rw [hcN r hr]
    linarith [hR r hr]
  · refine hK.isEmbedding.isInducing.tendsto_nhds_iff.2 (hlim'.congr' ?_)
    filter_upwards [hev] with r hr using (hcN r hr).symm

/-- **A half trajectory of the copy comes from one from the level zero that does not cross the
surface.** -/
theorem exists_halfCurve_diagram (hsl : s = Iic 0 ∧ l = atBot ∨ s = Ici 0 ∧ l = atTop)
    (h0 : D.field (e a₀) = 0) {cN : ℝ → MN} (hc : IsMIntegralCurveOn cN w s) (hc0 : cN 0 = q)
    (hlim : Tendsto cN l (𝓝 a₀)) :
    1 / 2 ≤ K.rho z ∧ (s = Iic 0 → z ∈ range C.liftA) ∧ (s = Ici 0 → z ∈ range C.liftB) ∧
      ∃ c : ℝ → M, IsMIntegralCurveOn c D.field s ∧ c 0 = D.inclusion (C.proj z) ∧
        Tendsto c l (𝓝 (e a₀)) := by
  obtain ⟨hso, hs0, hev, hne, -⟩ := halfLine_spec hsl
  have hgl := D.isGradientLike
  set φ : ℝ → ℝ := fun r => K.radius (e (cN r))
  have hRd : ∀ p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.radius (e p) := fun p =>
    K.isRegular.contMDiffOn_piece.contMDiffAt
      (S.isOpen_interior_diff_carrier.mem_nhds (hK.mem_domain p).1)
  have hφc : ContinuousOn φ s := (continuous_iff_continuousAt.2 fun p =>
    (hRd p).continuousAt.comp hK.contMDiff.continuous.continuousAt).comp_continuousOn
      hc.continuousOn
  have hflat : ∀ r ∈ s, ∀ r' ∈ s, r ≤ r' → (∀ u ∈ Icc r r', 1 / 4 ≤ φ u) → φ r' = φ r :=
    fun r hr r' hr' hrr hbig => by
      refine constant_of_has_deriv_right_zero (hφc.mono (hso.out hr hr')) (fun u hu => ?_) r'
        (right_mem_Icc.2 hrr)
      have hus := hso.out hr hr' (Ico_subset_Icc_self hu)
      have hd := (((hRd _).comp (cN u) (hK.contMDiff _)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt u (hc u hus)
      have h0 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (K.radius ∘ e) (cN u) (w (cN u))) = 0 := by
        refine (_root_.mfderiv_comp_apply (cN u) ((hRd _).mdifferentiableAt (by simp))
          ((hK.contMDiff _).mdifferentiableAt (by simp)) (w (cN u))).trans ?_
        rw [hw _ (hbig u (Ico_subset_Icc_self hu))]
        exact K.isRegular.mfderiv_piece_field _ (hK.mem_domain (cN u)).1
      have hd0 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s u (0 : ℝ →L[ℝ] ℝ) := by
        refine hd.congr_mfderiv (ContinuousLinearMap.ext fun b => ?_)
        refine (map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (K.radius ∘ e) (cN u)) (show ℝ from b)
          (w (cN u))).trans ?_
        exact (congrArg ((show ℝ from b) * ·) h0).trans (mul_zero _)
      have hd' : HasDerivWithinAt φ 0 s u := by
        simpa using (show HasFDerivWithinAt φ (0 : ℝ →L[ℝ] ℝ) s u from
          hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hd0).hasDerivWithinAt
      exact hd'.mono_of_mem_nhdsWithin (mem_of_superset
        (Icc_mem_nhdsGE hu.2) ((Icc_subset_Icc_left hu.1).trans (hso.out hr hr')))
  have hlimφ : Tendsto φ l (𝓝 1) := by
    have := ((hRd a₀).continuousAt.tendsto.comp
      ((hK.contMDiff.continuous.tendsto a₀).comp hlim))
    rwa [(K.isCutModel.apply_zero _ h0).2] at this
  have hsome : ∃ r ∈ s, φ r = 1 := by
    have hbig := hlimφ.eventually (eventually_ge_nhds (show (1 / 4 : ℝ) < 1 by norm_num))
    rcases hsl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.1 (hbig.and hev)
      refine ⟨T, (hT T le_rfl).2, tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlimφ ?_⟩
      filter_upwards [eventually_le_atBot T] with r hr
      exact hflat r (hT r hr).2 T (hT T le_rfl).2 hr fun u hu => (hT u hu.2).1
    · obtain ⟨T, hT⟩ := eventually_atTop.1 (hbig.and hev)
      refine ⟨T, (hT T le_rfl).2, tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlimφ ?_⟩
      filter_upwards [eventually_ge_atTop T] with r hr
      exact (hflat T (hT T le_rfl).2 r (hT r hr).2 hr fun u hu => (hT u hu.1).1).symm
  have hone : ∀ r ∈ s, φ r = 1 := by
    obtain ⟨r₀, hr₀, hφ₀⟩ := hsome
    have : PreconnectedSpace s := Subtype.preconnectedSpace hso.isPreconnected
    set A : Set s := {r | φ r = 1}
    have hφc' : Continuous fun r : s => φ r :=
      hφc.comp_continuous continuous_subtype_val fun r => r.2
    have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun u hu => by
      have hlt : (1 / 4 : ℝ) < φ u := by rw [show φ u = 1 from hu]; norm_num
      have hbig : ∀ᶠ r : s in 𝓝 u, 1 / 4 < φ r :=
        (hφc'.tendsto u).eventually (eventually_gt_nhds hlt)
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hbig
      refine Metric.mem_nhds_iff.2 ⟨η, hη, fun r hr => ?_⟩
      have hnear : ∀ v ∈ uIcc u.1 r.1, 1 / 4 ≤ φ v := fun v hv => by
        refine (hball (y := ⟨v, hso.uIcc_subset u.2 r.2 hv⟩) ?_).le
        rw [Subtype.dist_eq, Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hv).trans_lt (by
          simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 hr)
      rcases le_total u.1 r.1 with h | h
      · exact (hflat _ u.2 _ r.2 h fun v hv => hnear v (Icc_subset_uIcc hv)).trans hu
      · exact (hflat _ r.2 _ u.2 h fun v hv => hnear v (Icc_subset_uIcc' hv)).symm.trans hu
    have hA := IsClopen.eq_univ ⟨isClosed_eq hφc' continuous_const, hAo⟩ ⟨⟨r₀, hr₀⟩, hφ₀⟩
    exact fun r hr => hA.symm.subset (mem_univ (⟨r, hr⟩ : s))
  have hρ : 1 / 2 ≤ K.rho z := le_of_not_gt fun hlt => by
    have h1 : K.radius (e q) = 1 := hc0 ▸ hone 0 hs0
    rw [K.isCutModel.eq_end z t₀ _ hp hlt.le] at h1
    linarith
  set c : ℝ → M := e ∘ cN
  have hcd : IsMIntegralCurveOn c D.field s := fun r hr => by
    refine (((hK.contMDiff (cN r)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      r (hc r hr)).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun b => ?_
    show mfderiv (𝓡∂ 3) (𝓡∂ 3) e (cN r) ((show ℝ from b) • w (cN r)) =
      (show ℝ from b) • D.field (e (cN r))
    rw [map_smul, hw _ (show (1 / 4 : ℝ) ≤ φ r by rw [hone r hr]; norm_num)]
  have hclim : Tendsto c l (𝓝 (e a₀)) := (hK.contMDiff.continuous.tendsto a₀).comp hlim
  have hlev : |D.height (D.inclusion (C.proj z))| < 1 := by
    rw [(D.inclusion_mem_level _).2, abs_zero]; exact one_pos
  obtain ⟨c', hc', hc'0, hlim', -⟩ := exists_halfCurve_of_reaches hsl hp.1.symm
    (D.abs_height_lt_one_of_interior hp.2.1.1) hlev (hgl.abs_lt_one_of_zero h0) hcd
    (congrArg e hc0) hclim
  have hcross : ∀ T, ∀ y ∈ S.carrier, CurveReaches D.field (D.inclusion (C.proj z)) T y →
      T - t₀ ∉ s := fun T y hy hT hTs => by
    have h1 : CurveReaches D.field (D.inclusion (C.proj z)) T (c (T - t₀)) := by
      have h2 := CurveReaches.of_curve hcd hso hs0 hTs
      rw [show c 0 = e q from congrArg e hc0] at h2
      simpa using hp.1.trans hgl.1 h2
    exact (hK.mem_domain (cN (T - t₀))).1.2
      (show c (T - t₀) ∈ S.carrier from h1.eq hgl.1 hT ▸ hy)
  refine ⟨hρ, fun hs => by_contra fun hz => ?_, fun hs => by_contra fun hz => ?_,
    c', hc', hc'0, hlim'⟩
  · obtain ⟨hzB, hreg⟩ := C.mem_range_liftB_of_notMem_range_liftA hz
    obtain ⟨T, y, hy, hT⟩ := K.adapted.exists_crossing_of_mem_region hreg
    refine hcross T y hy hT (hs ▸ (?_ : T - t₀ ≤ 0))
    linarith [(hp.2.2 T y hy hT).2 hzB]
  · obtain ⟨hzA, hreg⟩ := C.mem_range_liftA_of_notMem_range_liftB hz
    obtain ⟨T, y, hy, hT⟩ := K.adapted.exists_crossing_of_mem_region hreg
    refine hcross T y hy hT (hs ▸ (?_ : 0 ≤ T - t₀))
    linarith [(hp.2.2 T y hy hT).1 hzA]

end CutData.IsModelCopy

end FarFloer.Sutured

end
