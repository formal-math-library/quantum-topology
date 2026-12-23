/-
A meridian of a link spans no disc in the complement, if no sphere crosses the link once.
-/
import Canon.Bridge.Proofs.Manifold.NullDisc
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.ThinTube
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Port.Manifold.DiscProductRegion
import Canon.Lemmas.FurtherProofs.TightWeb.Exterior

/-!
# Meridians of tight links

A singular disc off the link with a meridian as its rim gives an embedded one, by Dehn's lemma, and
with the disc in the tube this is a sphere that crosses the link in a single point.

## Main results

* `FurtherProofs.TightWeb.exists_thinDisc`: discs off a link with their rims on thin tubes.
* `FurtherProofs.TightWeb.exists_isLevelSphere_crossesAt`: the sphere.
* `FurtherProofs.TightWeb.IsTight.exists_ne_meridian`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open GaugeAnalysis.KnotExterior (profile profile_pos_iff profile_of_le)

/-- Space as the product of a line and a plane. -/
private def spaceLine : Space ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, ⟨x 1, x 2⟩)
      invFun := fun p => !₂[p.1, p.2.re, p.2.im]
      map_add' := fun x y => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun c x => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      left_inv := fun x => by
        ext j
        fin_cases j <;> rfl
      right_inv := fun _ => rfl }

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {n : ℕ} {L : Knot.Link (𝓡 3) N n}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A compact set off a link is off a thin tube. -/
theorem exists_disjoint_closedTube_scale (T : Knot.Tube L) {K : Set N} (hK : IsCompact K)
    (hKL : Disjoint K L.carrier) :
    ∃ (r : ℝ) (hr : 0 < r), r < 1 ∧ Disjoint K (T.scale r hr.ne').closedTube := by
  have hmono {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≤ s) :
      (T.scale r hr.ne').closedTube ⊆ (T.scale s hs.ne').closedTube := by
    intro y hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    refine T.apply_mem_closedTube_scale hs.ne' i t ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, abs_of_pos hs]
    nlinarith [mem_closedBall_zero_iff.1 hw, norm_nonneg w]
  have key : ∃ (r : ℝ) (hr : 0 < r), Disjoint K (T.scale r hr.ne').closedTube := by
    refine hK.induction_on (p := fun K => ∃ (r : ℝ) (hr : 0 < r),
      Disjoint K (T.scale r hr.ne').closedTube) ⟨1, one_pos, disjoint_bot_left⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨r, hr, h⟩
      exact ⟨r, hr, h.mono_left hAB⟩
    · rintro A B ⟨r, hr, h⟩ ⟨s, hs, h'⟩
      exact ⟨min r s, lt_min hr hs, disjoint_union_left.2 ⟨h.mono_right
        (hmono (lt_min hr hs) hr (min_le_left r s)),
        h'.mono_right (hmono (lt_min hr hs) hs (min_le_right r s))⟩⟩
    · intro x hx
      obtain ⟨r, hr, -, h⟩ := T.exists_notMem_closedTube_scale (disjoint_left.1 hKL hx)
      have h1 := (T.scale r hr.ne').isClosed_closedTube.isOpen_compl.mem_nhds h
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h1, r, hr, disjoint_compl_left⟩
  obtain ⟨r, hr, h⟩ := key
  have h0 : 0 < min r (1 / 2) := lt_min hr one_half_pos
  exact ⟨_, h0, (min_le_right _ _).trans_lt one_half_lt_one,
    h.mono_right (hmono h0 hr (min_le_left _ _))⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The level function is positive off the tubes. -/
theorem level_pos_of_notMem (T : Knot.Tube L) {y : N} (hy : y ∉ T.closedTube) : 0 < level T y := by
  refine ((mem_exterior_iff T y).1 fun h => hy ?_).lt_of_ne fun h => hy ?_
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, (t, w), ⟨trivial, ball_subset_closedBall hw⟩, rfl⟩
  · obtain ⟨i, t, w, hw, rfl⟩ := (level_eq_zero_iff T y).1 h.symm
    exact mem_iUnion.2 ⟨i, (t, w), ⟨trivial, mem_closedBall_zero_iff.2 hw.le⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- **A disc off a link** whose rim runs round a tube is continued to the exterior of a thinner
tube, with its rim on that tube. -/
theorem exists_thinDisc (T : Knot.Tube L) (i : Fin n) {k : ℤ} {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hFL : Disjoint (F '' closedBall 0 1) L.carrier)
    (hFk : ∀ z ∈ sphere (0 : ℂ) 1, F z = T i (0, z ^ k)) :
    ∃ (T' : Knot.Tube L) (G : ℂ → N), ContinuousOn G (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, G z = T' i (0, z ^ k)) ∧
        ∀ z ∈ ball (0 : ℂ) 1, 0 < level T' (G z) := by
  obtain ⟨c, hc, hc1, hd⟩ := exists_disjoint_closedTube_scale T
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hF) hFL
  set T' := T.scale c hc.ne'
  let ρ : ℂ → ℝ := fun z => 2 - 2 * ‖z‖ + (2 * ‖z‖ - 1) * c
  let R : ℂ → N := fun z => T i (0, ρ z * ((‖z‖ : ℂ)⁻¹ * z) ^ k)
  have hR : ContinuousOn R {z | z ≠ 0} := by
    refine (T.continuous i).comp_continuousOn (continuousOn_const.prodMk (.mul (by fun_prop)
      (ContinuousOn.zpow₀ (.mul (.inv₀ (by fun_prop) fun z hz => by simpa using hz)
        continuousOn_id) k fun z hz => Or.inl ?_)))
    have hz : z ≠ 0 := hz
    simp [hz]
  let G : ℂ → N := fun z => if ‖z‖ < 1 / 2 then F (2 * z) else R z
  have hG1 : EqOn G (fun z => F (2 * z)) (closedBall 0 (1 / 2)) := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact if_pos h
    · have h2 : (2 : ℂ) * z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat, h]
        norm_num
      refine (if_neg h.not_lt).trans (Eq.trans ?_ (hFk _ h2).symm)
      simp only [R, ρ, h]
      norm_num
  have hG2 : EqOn G R {z | 1 / 2 ≤ ‖z‖} := fun z hz => if_neg (not_lt.2 hz)
  refine ⟨T', G, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 (1 / 2) ∪ closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z‖} :=
      fun z hz => (le_total ‖z‖ (1 / 2)).imp mem_closedBall_zero_iff.2 fun h => ⟨hz, h⟩
    refine ContinuousOn.mono (.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))) h1
    · refine .congr (hF.comp (by fun_prop) fun z hz => ?_) hG1
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · refine (hR.mono fun z hz h0 => ?_).congr fun z hz => hG2 hz.2
      have := hz.2
      rw [h0, mem_ofPred_eq, norm_zero] at this
      linarith
  · rw [mem_sphere_zero_iff_norm] at hz
    rw [hG2 (show 1 / 2 ≤ ‖z‖ by rw [hz]; norm_num)]
    simp only [R, ρ, hz]
    norm_num
    rfl
  · rw [mem_ball_zero_iff] at hz
    rcases le_total ‖z‖ (1 / 2) with h | h
    · rw [hG1 (mem_closedBall_zero_iff.2 h)]
      refine level_pos_of_notMem _ (disjoint_left.1 hd (mem_image_of_mem _ ?_))
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    · have hz0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      have h1 : ‖((‖z‖ : ℂ)⁻¹ * z) ^ k‖ = 1 := by
        rw [norm_zpow, norm_mul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (by linarith), one_zpow]
      have h2 : R z = T' i (0, (c : ℂ)⁻¹ * (ρ z * ((‖z‖ : ℂ)⁻¹ * z) ^ k)) := by
        rw [T.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne')]
      have h3 : c < ρ z := by
        have := mul_pos (sub_pos.2 hz) (sub_pos.2 hc1)
        linarith
      have h4 : 1 < ‖(c : ℂ)⁻¹ * (ρ z * ((‖z‖ : ℂ)⁻¹ * z) ^ k)‖ := by
        rw [norm_mul, norm_mul, h1, mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (hc.trans h3).le, inv_mul_eq_div,
          one_lt_div hc]
        exact h3
      rw [hG2 h, h2, level_apply, profile_pos_iff]
      nlinarith

/-- **A disc off a link with a meridian as its rim** closes up to a sphere that crosses the link
once. -/
theorem exists_isLevelSphere_crossesAt (T : Knot.Tube L) (i : Fin n) {δ τ r₀ : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) (hδτ : δ * τ ≤ 1) (hr₀ : 0 < r₀) {e : ℂ × ℝ → N}
    (hband : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ, 1 - r₀ ≤ ‖p.1‖ →
      e p = T i (δ * p.2, ((5 - ‖p.1‖) / 4) • ((‖p.1‖⁻¹ : ℝ) • p.1)))
    (hd : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e p)
    (hinj : InjOn e (ball 0 2 ×ˢ Ioo (-τ) τ))
    (hpos : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ, 0 < level T (e p)) :
    ∃ Z, Port.IsLevelSphere Z ∧ Z ∩ L.carrier = {L i 0} ∧ CrossesAt L.carrier Z (L i 0) := by
  classical
  have hin (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : level T (T i (t, w)) ≤ 0 := by
    rw [level_apply]
    exact not_lt.1 fun h => by nlinarith [profile_pos_iff.1 h, norm_nonneg w]
  -- the two charts
  obtain ⟨κ, hκs, hκt, hκe, hκ, hκ'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (isOpen_ball.prod isOpen_Ioo) hinj hd
  have hTi : InjOn (T i) (Ioo (-1) 1 ×ˢ univ) :=
    T.injOn_Ioo_prod_univ i (by linarith [Real.pi_gt_three])
  set V' : Set (ℝ × ℂ) := Ioo (-1) 1 ×ˢ ball 0 1
  obtain ⟨ν, hνs, hνt, hνe, hν, hν'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (f := T i) (U := V') (isOpen_Ioo.prod isOpen_ball)
    (hTi.mono (prod_mono_right (subset_univ _))) fun p _ => T.isLocalDiffeomorphAt_self i p
  have hκi (p : ℂ × ℝ) (hp : p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ) : κ.symm (e p) = p := by
    rw [← hκe]
    exact κ.left_inv (hκs ▸ hp)
  have hνi (q : ℝ × ℂ) (hq : q ∈ V') : ν.symm (T i q) = q := by
    rw [← hνe]
    exact ν.left_inv (hνs ▸ hq)
  -- the level function
  have hagree (y : N) (hy : y ∈ κ.target) (hy' : y ∈ ν.target) :
      δ * (κ.symm y).2 = (ν.symm y).1 := by
    rw [hκt] at hy
    rw [hνt] at hy'
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨⟨t, w⟩, hq, hpq⟩ := hy'
    rw [hκi p hp, ← hpq, hνi _ hq]
    have h1 : 1 ≤ ‖p.1‖ := by
      by_contra! h1
      exact (hpos p ⟨mem_ball_zero_iff.2 h1, hp.2⟩).not_ge
        (hpq ▸ hin t (mem_ball_zero_iff.1 hq.2).le)
    rw [hband p hp (by linarith)] at hpq
    have h2 : |δ * p.2| < 1 := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_lt_mul_of_pos_left (abs_lt.2 hp.2) hδ).trans_le hδτ
    exact (congrArg Prod.fst (hTi ⟨hq.1, trivial⟩ ⟨abs_lt.1 h2, trivial⟩ hpq)).symm
  let f : N → ℝ := κ.target.piecewise (fun y => δ * (κ.symm y).2) fun y => (ν.symm y).1
  have hf1 : EqOn f (fun y => δ * (κ.symm y).2) κ.target := piecewise_eqOn _ _ _
  have hf2 : EqOn f (fun y => (ν.symm y).1) ν.target := fun y hy => by
    by_cases h : y ∈ κ.target
    · exact (hf1 h).trans (hagree y h hy)
    · exact piecewise_eq_of_notMem _ _ _ h
  have hf1' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f κ.target :=
    ((contDiff_const.mul contDiff_snd).contMDiff.comp_contMDiffOn hκ').congr hf1
  have hf2' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ν.target :=
    (contDiff_fst.contMDiff.comp_contMDiffOn hν').congr hf2
  set U := κ.target ∪ ν.target
  have hU : IsOpen U := κ.open_target.union ν.open_target
  have hreg (y : N) (hy : y ∈ U) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0 := by
    rcases hy with hy | hy
    · have h1 : HasFDerivAt (fun p : ℂ × ℝ => δ * p.2) (δ • ContinuousLinearMap.snd ℝ ℂ ℝ)
        (κ.symm y) := hasFDerivAt_snd.const_mul δ
      refine Port.mfderiv_comp_ne_zero (e := κ.symm) (f := fun p => δ * p.2) hκ' hκ hy
        (hf1.eventuallyEq_of_mem (κ.open_target.mem_nhds hy)) h1.differentiableAt.mdifferentiableAt
        fun h => hδ.ne' ?_
      rw [mfderiv_eq_fderiv, h1.fderiv] at h
      exact (mul_one δ).symm.trans (DFunLike.congr_fun h ((0 : ℂ), (1 : ℝ)))
    · refine Port.mfderiv_comp_ne_zero (e := ν.symm) (f := Prod.fst) hν' hν hy
        (hf2.eventuallyEq_of_mem (ν.open_target.mem_nhds hy))
        differentiableAt_fst.mdifferentiableAt fun h => one_ne_zero (α := ℝ) ?_
      rw [mfderiv_eq_fderiv, fderiv_fst] at h
      exact DFunLike.congr_fun h ((1 : ℝ), (0 : ℂ))
  let ι := Complex.orthonormalBasisOneI.repr
  let D₁ : Port.planeDisc → N := fun p => e (ι.symm p.1, 0)
  let D₂ : Port.planeDisc → N := fun p => T i (0, ι.symm p.1)
  have : CompactSpace Port.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.2 hτ, hτ⟩
  have hmem (p : Port.planeDisc) : (ι.symm p.1, (0 : ℝ)) ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ :=
    ⟨mem_ball_zero_iff.2 (by
      rw [ι.symm.norm_map]
      linarith [mem_closedBall_zero_iff.1 p.2]), h0⟩
  have hD₁ : IsEmbedding D₁ := by
    refine (Continuous.isClosedEmbedding ?_ fun p q h => ?_).isEmbedding
    · refine continuous_iff_continuousAt.2 fun p => ?_
      exact ((hd _ (hmem p)).contMDiffAt.continuousAt).comp
        (f := fun p : Port.planeDisc => (ι.symm p.1, (0 : ℝ))) (by fun_prop)
    · exact Subtype.ext (ι.symm.injective (Prod.mk.inj (hinj (hmem p) (hmem q) h)).1)
  have hD₂ : IsEmbedding D₂ := by
    refine (Continuous.isClosedEmbedding ((T.continuous i).comp (by fun_prop))
      fun p q h => ?_).isEmbedding
    exact Subtype.ext (ι.symm.injective (T.injective h).2.1)
  have hrim (z : ℂ) (hz : ‖z‖ = 1) : e (z, 0) = T i (0, z) := by
    rw [hband (z, 0) (⟨mem_ball_zero_iff.2 (by rw [hz]; norm_num), h0⟩) (by
      change 1 - r₀ ≤ ‖z‖
      linarith)]
    simp only [hz, mul_zero, inv_one, one_smul]
    norm_num
  have hZ : {y | y ∈ U ∧ f y = 0} = range D₁ ∪ range D₂ := by
    ext y
    constructor
    · rintro ⟨hy | hy, h⟩
      · rw [hf1 hy] at h
        rw [hκt] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        simp only [hκi p hp, mul_eq_zero, hδ.ne', false_or] at h
        obtain ⟨z, x⟩ := p
        obtain rfl : x = 0 := h
        rcases le_or_gt ‖z‖ 1 with hz | hz
        · exact .inl ⟨⟨ι z, mem_closedBall_zero_iff.2 ((ι.norm_map z).trans_le hz)⟩, by simp [D₁]⟩
        · refine .inr ?_
          rw [hband _ hp (by change 1 - r₀ ≤ ‖z‖; linarith)]
          refine ⟨⟨ι (((5 - ‖z‖) / 4) • ((‖z‖⁻¹ : ℝ) • z)), mem_closedBall_zero_iff.2 ?_⟩,
            by simp [D₂]⟩
          have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hp.1
          rw [ι.norm_map, norm_smul, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (by linarith), mul_one, Real.norm_of_nonneg (by linarith)]
          linarith
      · rw [hf2 hy] at h
        rw [hνt] at hy
        obtain ⟨⟨t, w⟩, hq, rfl⟩ := hy
        simp only [hνi _ hq] at h
        subst h
        exact .inr ⟨⟨ι w, mem_closedBall_zero_iff.2 ((ι.norm_map w).trans_le
          (mem_ball_zero_iff.1 hq.2).le)⟩, by simp [D₂]⟩
    · have h1 (p : Port.planeDisc) : D₁ p ∈ U ∧ f (D₁ p) = 0 := by
        have h : D₁ p ∈ κ.target := hκt ▸ mem_image_of_mem e (hmem p)
        refine ⟨.inl h, (hf1 h).trans ?_⟩
        simp only [D₁, hκi _ (hmem p), mul_zero]
      rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact h1 p
      · rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h | h
        · have hq : ((0 : ℝ), ι.symm p.1) ∈ V' :=
            ⟨by norm_num, mem_ball_zero_iff.2 ((ι.symm.norm_map _).trans_lt h)⟩
          have h2 : D₂ p ∈ ν.target := hνt ▸ mem_image_of_mem (T i) hq
          refine ⟨.inr h2, (hf2 h2).trans ?_⟩
          simp only [D₂, hνi _ hq]
        · rw [show D₂ p = D₁ p from (hrim _ ((ι.symm.norm_map _).trans h)).symm]
          exact h1 p
  have hcore (y : N) : y ∈ L.carrier ↔ ∃ j t, T j (t, 0) = y := by
    rw [Knot.Link.carrier, mem_iUnion]
    exact exists_congr fun j => exists_congr fun t => by rw [T.core]
  refine ⟨range D₁ ∪ range D₂, ⟨?_, U, f, hU, hf1'.union_of_isOpen hf2' κ.open_target ν.open_target,
    fun y hy _ => hreg y hy, hZ.symm⟩, ?_, ?_⟩
  · refine Port.nonempty_homeomorph_sphere_of_discs hD₁ hD₂ ?_ ?_
    · exact image_congr fun p hp => hrim _ ((ι.symm.norm_map _).trans hp)
    · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      refine mem_image_of_mem _ ?_
      by_contra h
      have h1 := (mem_closedBall_zero_iff.1 p.2).lt_of_ne h
      have h2 : level T (D₁ p) ≤ 0 :=
        hq ▸ hin 0 ((ι.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 q.2))
      exact (hpos _ ⟨mem_ball_zero_iff.2 ((ι.symm.norm_map _).trans_lt h1),
        (hmem p).2⟩).not_ge h2
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyL⟩
      obtain ⟨j, t, rfl⟩ := (hcore y).1 hyL
      rcases hy with ⟨p, hp⟩ | ⟨p, hp⟩
      · exfalso
        have h1 : level T (D₁ p) < 0 := by
          rw [hp, level_apply, norm_zero, profile_of_le (by norm_num)]
          norm_num
        rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h | h
        · exact (hpos _ ⟨mem_ball_zero_iff.2 ((ι.symm.norm_map _).trans_lt h),
            (hmem p).2⟩).not_gt h1
        · refine h1.ne ((level_eq_zero_iff T _).2 ⟨i, 0, ι.symm p.1, ?_, (hrim _ ?_).symm⟩) <;>
            exact (ι.symm.norm_map _).trans h
      · obtain ⟨rfl, hw, -⟩ := T.injective hp
        rw [mem_singleton_iff, ← hp, ← T.core, ← hw]
    · rintro _ rfl
      exact ⟨.inr ⟨⟨0, mem_closedBall_self zero_le_one⟩, (congrArg (fun w => T i (0, w))
        (map_zero ι.symm)).trans (T.core i 0)⟩, (hcore _).2 ⟨i, 0, T.core i 0⟩⟩
  · have h1 : ((0 : ℝ), (0 : ℂ)) ∈ V' := ⟨by norm_num, mem_ball_self one_pos⟩
    have h2 : ν.symm (L i 0) = 0 := by rw [← T.core, hνi _ h1]; rfl
    refine ⟨ν.symm.transHomeomorph spaceLine.symm.toHomeomorph,
      show L i 0 ∈ ν.target from hνt ▸ ⟨_, h1, T.core i 0⟩,
      (congrArg spaceLine.symm h2).trans (map_zero _),
      spaceLine.symm.contDiff.contMDiff.comp_contMDiffOn hν',
      hν.comp spaceLine.contDiff.contMDiff.contMDiffOn fun _ h => h, fun y hy => ?_⟩
    have hy' : y ∈ ν.target := hy
    have hyf := hf2 hy'
    rw [hνt] at hy'
    obtain ⟨⟨t, w⟩, hq, rfl⟩ := hy'
    have h3 : (ν.symm.transHomeomorph spaceLine.symm.toHomeomorph) (T i (t, w)) =
        !₂[t, w.re, w.im] := congrArg spaceLine.symm (hνi _ hq)
    simp only [hνi _ hq] at hyf
    rw [h3, hcore, ← hZ]
    refine ⟨⟨?_, fun h => ⟨i, t, congrArg (fun w => T i (t, w)) ?_⟩⟩, fun h => ?_, fun h => ?_⟩
    · rintro ⟨j, s, h⟩
      obtain ⟨-, rfl, -⟩ := T.injective h
      simp
    · exact (Complex.ext h.1 h.2).symm
    · exact hyf.symm.trans h.2
    · exact ⟨.inr hy, hyf.trans h⟩

variable [SigmaCompactSpace N]

open Canon.Smoothing (bandPolar isLocalDiffeomorphAt_bandPolar norm_bandPolar_fst eq_of_bandPolar_eq
  exists_nullDisc norm_inv_norm_smul) in
/-- **A meridian of a tight link spans no disc off the link.** -/
theorem IsTight.exists_ne_meridian (ht : IsTight L.carrier ∅) (T : Knot.Tube L) (i : Fin n)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFL : Disjoint (F '' closedBall 0 1) L.carrier) :
    ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ T i (0, z) := by
  by_contra! hFT
  obtain ⟨T, G, hG, hGT, hGpos⟩ := exists_thinDisc T i (k := 1) hF hFL (by simpa using hFT)
  simp only [zpow_one] at hGT
  -- the annulus about the meridian, with a collar
  let J : (ℂ × ℝ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℂ))
  have hJ (p : ℂ × ℝ) : J p = (-p.2, p.1) := rfl
  let ι : ℂ × ℝ → N := fun p => T i (J (bandPolar (1 / 4) p))
  set A : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} ×ˢ Ioo (-1) 1
  have hA {p : ℂ × ℝ} (hp : p ∈ A) : p.1 ≠ 0 ∧ 0 < 1 + 1 / 4 * p.2 := by
    refine ⟨fun h => ?_, by linarith [hp.2.1]⟩
    have := hp.1.1
    rw [h, norm_zero] at this
    linarith
  have hιd : ∀ p ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p := fun p hp =>
    ((isLocalDiffeomorphAt_bandPolar (by norm_num) (hA hp).1 (hA hp).2).comp (K := 𝓘(ℝ, ℝ × ℂ))
      (P := ℝ × ℂ) (J.toDiffeomorph.isLocalDiffeomorph _)).comp (K := 𝓡 3) (P := N)
        (T.isLocalDiffeomorphAt_self i _)
  have hιi : InjOn ι A := fun p hp q hq h => by
    have hmem {p : ℂ × ℝ} (hp : p ∈ A) : J (bandPolar (1 / 4) p) ∈ Ioo (-1 : ℝ) 1 ×ˢ univ := by
      have h1 := hp.1.1
      have h2 := hp.1.2
      exact ⟨⟨show -1 < -(1 - ‖p.1‖) by linarith, show -(1 - ‖p.1‖) < 1 by linarith⟩, trivial⟩
    exact eq_of_bandPolar_eq (by norm_num) (hA hp).1 (hA hq).1 (hA hp).2 (hA hq).2 (J.injective
      (T.injOn_Ioo_prod_univ i (by linarith [Real.pi_gt_three]) (hmem hp) (hmem hq) h))
  let H : N → ℝ := fun y => 4 * (√(1 + level T y) - 1)
  have hlev (p : ℂ × ℝ) (hp : p ∈ A) : 1 + level T (ι p) = (1 + 1 / 4 * p.2) ^ 2 := by
    have h1 := norm_bandPolar_fst (hA hp).1 (hA hp).2.le
    have h2 : level T (ι p) = profile (‖(bandPolar (1 / 4) p).1‖ ^ 2 - 1) := level_apply _ _ _ _
    rw [h2, h1, profile_of_le (by nlinarith [hp.2.1, hp.2.2])]
    ring
  have hιH : ∀ p ∈ A, H (ι p) = p.2 := fun p hp => by
    change 4 * (√(1 + level T (ι p)) - 1) = p.2
    rw [hlev p hp, Real.sqrt_sq (hA hp).2.le]
    ring
  set W : Set N := {y | 0 < level T y} ∪ ι '' A
  have hAo : IsOpen A := (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo
  have hW : IsOpen W := by
    obtain ⟨κ, -, hκ, -⟩ := Manifold.exists_openPartialHomeomorph_of_injOn hAo hιi hιd
    exact (isOpen_lt continuous_const (contMDiff_level T).continuous).union (hκ ▸ κ.open_target)
  have hH0 {y : N} (hy : 0 < level T y) : 0 < H y := by
    have h1 : 1 < √(1 + level T y) := Real.lt_sqrt_of_sq_lt (by linarith)
    exact mul_pos four_pos (sub_pos.2 h1)
  have hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W := fun y hy => by
    have h1 : 1 + level T y ≠ 0 := by
      rcases hy with hy | ⟨p, hp, rfl⟩
      · exact (add_pos one_pos hy).ne'
      · rw [hlev p hp]
        exact pow_ne_zero 2 (hA hp).2.ne'
    have h2 : ContDiffAt ℝ ∞ (fun s => 4 * (√(1 + s) - 1)) (level T y) :=
      contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).sqrt h1).sub contDiffAt_const)
    exact (h2.contMDiffAt.comp y (contMDiff_level T y)).contMDiffWithinAt
  have hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ ι (z, 0) = y := by
    rintro y (hy | ⟨p, hp, rfl⟩) h0
    · exact absurd h0 (hH0 hy).ne'
    · rw [hιH p hp] at h0
      exact ⟨p.1, hp.1, by rw [← h0]⟩
  have hGι : ∀ z ∈ sphere (0 : ℂ) 1, G z = ι (z, 0) := fun z hz => by
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    refine (hGT z hz).trans (congrArg (T i) ?_)
    simp [hJ, bandPolar, hz1]
  have hGW : MapsTo G (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · have h1 := hGpos z (mem_ball_zero_iff.2 h)
      exact ⟨.inl h1, (hH0 h1).le⟩
    · have h1 : (z, (0 : ℝ)) ∈ A := ⟨by
        change ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
        rw [h]
        norm_num, by norm_num⟩
      rw [hGι z (mem_sphere_zero_iff_norm.2 h)]
      exact ⟨.inr ⟨_, h1, rfl⟩, (hιH _ h1).ge⟩
  obtain ⟨r₀, δ, τ, e, hr₀, -, hδ, hτ, hband, hed, hei, -, heH⟩ :=
    exists_nullDisc (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hW hH hιi
      hιd (fun p hp => .inr ⟨p, hp, rfl⟩) hιH hlevel hG hGW hGι
  have hV : ball (0 : ℂ) 2 ×ˢ Ioo (-min τ δ⁻¹) (min τ δ⁻¹) ⊆ ball 0 2 ×ˢ Ioo (-τ) τ :=
    prod_mono subset_rfl (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  refine (exists_isLevelSphere_crossesAt T i hδ (lt_min hτ (inv_pos.2 hδ))
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) hδ.le).trans_eq (mul_inv_cancel₀ hδ.ne')) hr₀
    (fun p hp hp1 => ?_) (fun p hp => hed p (hV hp)) (hei.mono hV) fun p hp => ?_).elim
    fun Z hZ => ht.not_crossesAt Z hZ.1 _ (notMem_empty _) hZ.2.1 hZ.2.2
  · obtain ⟨h1, h2⟩ := hband p (hV hp) hp1
    have h3 : p.1 ≠ 0 := fun h => by
      have h4 := h1.1.1
      rw [bandPolar, h, smul_zero, smul_zero, norm_zero] at h4
      linarith
    have h4 : 0 < 1 + δ * p.2 := by
      have h5 : -(δ * δ⁻¹) < δ * p.2 := by
        rw [← mul_neg]
        exact mul_lt_mul_of_pos_left ((neg_le_neg (min_le_right _ _)).trans_lt hp.2.1) hδ
      rw [mul_inv_cancel₀ hδ.ne'] at h5
      linarith
    have h5 := norm_bandPolar_fst h3 h4.le
    rw [h2]
    refine congrArg (T i) (Prod.ext ?_ ?_)
    · change -(1 - ‖(bandPolar δ p).1‖) = δ * p.2
      rw [h5]
      ring
    · change (1 + 1 / 4 * (1 - ‖p.1‖)) • ((‖(bandPolar δ p).1‖⁻¹ : ℝ) •
        ((1 + δ * p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1))) = _
      rw [h5, inv_smul_smul₀ h4.ne']
      congr 1
      ring
  · have h1 : 0 < 4 * (√(1 + level T (e p)) - 1) := heH p ⟨hp.1, (hV ⟨ball_subset_ball
      one_le_two hp.1, hp.2⟩).2⟩
    have h2 : 1 < √(1 + level T (e p)) := by linarith
    have h3 := (Real.lt_sqrt zero_le_one).1 h2
    linarith

end FurtherProofs.TightWeb
