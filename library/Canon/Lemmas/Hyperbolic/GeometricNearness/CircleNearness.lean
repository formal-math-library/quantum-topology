/-
Which hyperbolic circles are geometrically near each other.
-/
import Canon.Lemmas.Hyperbolic.GeometricNearness.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nearness of hyperbolic circles

A map of 1-manifolds whose differential changes lengths by factors between `K⁻¹` and `K` changes
small distances by factors that are not much further from 1, so a homeomorphism of circles with
this property changes their lengths by a factor at most `K`.

## Main results

* `Hyperbolic.ManifoldStructure.IsBilipschitzAt.eventually_pathEDist_le`: the change of small
  distances.
* `Hyperbolic.GeodesicCircle.isNear_iff`: two circles are `(ε, K)`-near exactly when both are
  shorter than `ε`, or neither is and the quotients of the lengths are at most `K`.
-/

open Set Topology Filter unitInterval
open scoped ENNReal ContDiff

noncomputable section

namespace Hyperbolic

open GeodesicCircle

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A map whose differential at `x` changes lengths by factors between `K⁻¹` and `K` changes the
distances from `x` of nearby points by factors between `K'⁻¹` and `K'`, for every `K' > K`. -/
theorem ManifoldStructure.IsBilipschitzAt.eventually_pathEDist_le {S : ManifoldStructure 1 M}
    {T : ManifoldStructure 1 N} {K : ℝ} {f : M → N} {x : M}
    (H : ManifoldStructure.IsBilipschitzAt S T K f x) (hf : ContinuousAt f x) (hK : 0 < K)
    {K' : ℝ} (hK' : K < K') :
    ∀ᶠ y in 𝓝 x, T.pathEDist (f x) (f y) ≤ ENNReal.ofReal K' * S.pathEDist x y ∧
      S.pathEDist x y ≤ ENNReal.ofReal K' * T.pathEDist (f x) (f y) := by
  obtain ⟨φ, hφ, ψ, hψ, hx, hfx, hd, hv⟩ := H
  set F := ManifoldStructure.readIn φ ψ f with hF_def
  set G : ℝ → ℝ := fun u => Real.log (F (Space.coord (n := 0) (linePoint u)) (Fin.last 0))
    with hG_def
  have hG : ∀ y ∈ φ.source, G (logHeight (φ y)) = logHeight (ψ (f y)) := fun y hy => by
    change Real.log (F (Space.coord (linePoint (logHeight (φ y)))) (Fin.last 0)) = _
    rw [show F (Space.coord (linePoint (logHeight (φ y)))) = Space.coord (ψ (f (φ.symm (φ y))))
        from (congrArg F (congrArg Space.coord (linePoint_logHeight (φ y)))).trans
          (ManifoldStructure.readIn_coord φ ψ f (φ y)), φ.left_inv hy]
    rfl
  set u₀ := logHeight (φ x) with hu₀
  have hc : ∀ u, Space.coord (n := 0) (linePoint u) =
      Real.exp u • EuclideanSpace.single (Fin.last 0) (1 : ℝ) := fun u => by
    ext i
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    change (linePoint u).height = _
    simp [linePoint, HalfSpaceModel.height_axisPoint]
  set v₀ := Real.exp u₀ • EuclideanSpace.single (Fin.last 0) (1 : ℝ) with hv₀
  have hx0 : Space.coord (φ x) = v₀ := by
    rw [hv₀, ← hc, hu₀]
    exact congrArg Space.coord (linePoint_logHeight (φ x)).symm
  have hxh : Space.coord (φ x) (Fin.last 0) = Real.exp u₀ := by
    rw [hx0, hv₀]
    simp
  have hFx : F (Space.coord (φ x)) = Space.coord (ψ (f x)) := by
    rw [hF_def, ManifoldStructure.readIn_coord, φ.left_inv hx]
  set g : ℝ := fderiv ℝ F (Space.coord (φ x)) v₀ (Fin.last 0) /
    Space.coord (ψ (f x)) (Fin.last 0) with hg_def
  have hpos : 0 < Space.coord (ψ (f x)) (Fin.last 0) := (Space.toHalfSpaceModel (ψ (f x))).2
  have hdG : HasDerivAt G g u₀ := by
    have h1 : HasDerivAt (fun u => Space.coord (n := 0) (linePoint u)) v₀ u₀ := by
      simp only [hc]
      exact (Real.hasDerivAt_exp u₀).smul_const _
    have h2 : HasFDerivAt F (fderiv ℝ F (Space.coord (φ x)))
        (Space.coord (n := 0) (linePoint u₀)) := by
      rw [hc, ← hv₀, ← hx0]
      exact (hd.differentiableAt (by simp)).hasFDerivAt
    have h3 := (EuclideanSpace.proj (Fin.last 0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt u₀ (h2.comp_hasDerivAt u₀ h1)
    have h4 := h3.log (by
      change F (Space.coord (n := 0) (linePoint u₀)) (Fin.last 0) ≠ 0
      rw [hc, ← hv₀, ← hx0, hFx]
      exact hpos.ne')
    refine (h4 : HasDerivAt G _ u₀).congr_deriv ?_
    simp only [hg_def, Function.comp_apply, PiLp.proj_apply, hc, ← hv₀, ← hx0, hFx]
  have hg : K⁻¹ ≤ |g| ∧ |g| ≤ K := by
    have h := hv v₀
    have hnorm : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ = |w (Fin.last 0)| := fun w => by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
      rfl
    have h1 : Space.tangentNorm (φ x) v₀ = 1 := by
      rw [Space.tangentNorm_eq, hnorm, hxh, ← hx0, hxh, abs_of_pos (Real.exp_pos _),
        div_self (Real.exp_ne_zero _)]
    rw [h1, mul_one, mul_one, Space.tangentNorm_eq, hnorm] at h
    rw [hg_def, abs_div, abs_of_pos hpos]
    exact h
  have hK'0 : 0 < K' := hK.trans hK'
  have hinv : K'⁻¹ < K⁻¹ := inv_strictAnti₀ hK hK'
  set δ := min (K' - K) (K⁻¹ - K'⁻¹)
  have hδ : 0 < δ := lt_min (sub_pos.2 hK') (sub_pos.2 hinv)
  have hlin : ∀ᶠ u in 𝓝 u₀,
      |G u - G u₀| ≤ K' * |u - u₀| ∧ |u - u₀| ≤ K' * |G u - G u₀| := by
    filter_upwards [hdG.isLittleO.def hδ] with u hu
    simp only [smul_eq_mul, Real.norm_eq_abs] at hu
    have h1 := abs_sub_abs_le_abs_sub (G u - G u₀) ((u - u₀) * g)
    have h2 := abs_sub_abs_le_abs_sub ((u - u₀) * g) (G u - G u₀)
    rw [abs_sub_comm ((u - u₀) * g)] at h2
    rw [abs_mul] at h1 h2
    have ha := abs_nonneg (u - u₀)
    have hd1 : δ ≤ K' - K := min_le_left _ _
    have hd2 : δ ≤ K⁻¹ - K'⁻¹ := min_le_right _ _
    refine ⟨by nlinarith [hg.2], ?_⟩
    have h3 : K'⁻¹ * |u - u₀| ≤ |G u - G u₀| := by nlinarith [hg.1]
    rwa [inv_mul_le_iff₀ hK'0] at h3
  obtain ⟨W₁, hW₁, hW₁s, hd₁⟩ := S.exists_mem_nhds_pathEDist_eq hφ hx
  obtain ⟨W₂, hW₂, hW₂s, hd₂⟩ := T.exists_mem_nhds_pathEDist_eq hψ hfx
  filter_upwards [hW₁, hf.preimage_mem_nhds hW₂,
    ((isometry_logHeight.continuous.tendsto _).comp (φ.continuousAt hx)).eventually hlin]
    with y hy₁ hy₂ hy
  rw [hd₁ _ (mem_of_mem_nhds hW₁) _ hy₁, hd₂ _ (mem_of_mem_nhds hW₂) _ hy₂]
  rw [show edist (ψ (f x)) (ψ (f y)) = edist (logHeight (ψ (f x))) (logHeight (ψ (f y))) from
      GeodesicCircle.edist_eq (ψ (f x)) (ψ (f y)),
    show edist (φ x) (φ y) = edist (logHeight (φ x)) (logHeight (φ y)) from
      GeodesicCircle.edist_eq (φ x) (φ y)]
  simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul hK'0.le]
  rw [← hG x hx, ← hG y (hW₁s hy₁), abs_sub_comm (G _), abs_sub_comm (logHeight (φ x))]
  exact ⟨ENNReal.ofReal_le_ofReal hy.1, ENNReal.ofReal_le_ofReal hy.2⟩

namespace GeodesicCircle

variable {L L' : ℝ}

/-- A map of the line that moves nearby points apart by at most the factor `C` moves all points
apart by at most the factor `C`. -/
theorem edist_le_of_eventually {X : Type*} [PseudoEMetricSpace X] {f : ℝ → X} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, ∀ᶠ v in 𝓝 u, edist (f u) (f v) ≤ ENNReal.ofReal C * edist u v) {a b : ℝ}
    (hab : a ≤ b) : edist (f a) (f b) ≤ ENNReal.ofReal (C * (b - a)) := by
  refine IsClosed.mem_of_ge_of_forall_exists_gt
    (s := {t | edist (f a) (f t) ≤ ENNReal.ofReal (C * (t - a))}) ?_ (by simp) hab ?_
  · exact IsClosed.inter (isClosed_le (continuous_const.edist hf)
      (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.sub continuous_const))))
      isClosed_Icc
  · rintro t ⟨ht, hta, htb⟩
    have hev : ∀ᶠ v in 𝓝[>] t, edist (f t) (f v) ≤ ENNReal.ofReal C * edist t v ∧
        v ∈ Ioc t b :=
      Filter.Eventually.and (nhdsWithin_le_nhds (h t)) (Ioc_mem_nhdsGT htb)
    obtain ⟨v, hv, hvt⟩ := hev.exists
    refine ⟨v, ?_, hvt⟩
    calc edist (f a) (f v) ≤ edist (f a) (f t) + edist (f t) (f v) := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (C * (t - a)) + ENNReal.ofReal C * edist t v := add_le_add ht hv
      _ = ENNReal.ofReal (C * (v - a)) := by
        rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hvt.1.le),
          ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add
            (mul_nonneg hC (sub_nonneg.2 hta)) (mul_nonneg hC (sub_nonneg.2 hvt.1.le))]
        congr 1
        ring

/-- A homeomorphism from the circle of length `L` onto that of length `L'` that moves nearby
points apart by at most about the factor `K` shows `L' ≤ K L`. -/
theorem length_le (hL : 0 < L) (hL' : 0 < L') {K : ℝ} (hK : 0 < K)
    (h : QuotientManifold (group L) ≃ₜ QuotientManifold (group L'))
    (hh : ∀ x, ∀ K' > K, ∀ᶠ y in 𝓝 x, (hypStructure hL').pathEDist (h x) (h y) ≤
      ENNReal.ofReal K' * (hypStructure hL).pathEDist x y) :
    L' ≤ K * L := by
  by_contra hlt
  set K' := (K + L' / L) / 2
  have hq : K < L' / L := (lt_div_iff₀ hL).2 (not_le.1 hlt)
  have hK' : K < K' := by simp only [K']; linarith
  have hK'L : K' * L < L' := (lt_div_iff₀ hL).1 (by simp only [K']; linarith)
  set T := hypStructure hL'
  let f : ℝ → T.Metrized := fun u => h (proj L (u * L))
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    unfold ContinuousAt
    rw [T.nhds_metrized_eq]
    exact (h.continuous.comp (continuous_proj.comp (continuous_id.mul continuous_const))).tendsto u
  have hloc : ∀ u, ∀ᶠ v in 𝓝 u, edist (f u) (f v) ≤ ENNReal.ofReal (K' * L) * edist u v := by
    intro u
    have hcu : Tendsto (fun v => v * L) (𝓝 u) (𝓝 (u * L)) :=
      (continuous_id.mul continuous_const).tendsto u
    have hp : Tendsto (fun v => proj L (v * L)) (𝓝 u) (𝓝 (proj L (u * L))) :=
      (continuous_proj.tendsto _).comp hcu
    filter_upwards [hp.eventually (hh _ K' hK'),
      hcu.eventually (eventually_pathEDist_proj hL (u * L))] with v h1 h2
    refine h1.trans (le_of_eq ?_)
    rw [h2, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul,
      abs_of_pos hL, ← ENNReal.ofReal_mul (hK.trans hK').le,
      ← ENNReal.ofReal_mul (mul_pos (hK.trans hK') hL).le]
    congr 1
    ring
  have hK'0 : 0 ≤ K' * L := (mul_pos (hK.trans hK') hL).le
  have h0 : proj L (0 * L) = proj L 0 := by rw [zero_mul]
  have h1 : proj L (1 * L) = proj L 0 := proj_eq_proj_iff.2 ⟨1, by simp⟩
  let γ : Path (proj L 0) (proj L 0) :=
    ⟨⟨fun t => proj L ((t : ℝ) * L),
      continuous_proj.comp (continuous_subtype_val.mul continuous_const)⟩, h0, h1⟩
  have hγ : ¬ γ.Homotopic (Path.refl _) := fun hc => by
    have hcov := (QuotientManifold.isQuotientCoveringMap_mk (free (L := L))
      (finite_setOf hL)).isCoveringMap
    have hend := hcov.liftPath_apply_one_eq_of_homotopicRel hc (linePoint 0) γ.source
      (Path.refl _).source
    have e1 := (hcov.eq_liftPath_iff' γ.source
        (Γ := ⟨fun t => linePoint ((t : ℝ) * L), isometry_linePoint.continuous.comp
          (continuous_subtype_val.mul continuous_const)⟩)).2
        ⟨rfl, by simp⟩
    have e2 := (hcov.eq_liftPath_iff' (Path.refl (proj L 0)).source
        (Γ := ContinuousMap.const I (linePoint 0))).2 ⟨rfl, rfl⟩
    have := congrArg logHeight ((congrArg (· 1) e1).trans
      (hend.trans (congrArg (· 1) e2).symm))
    simp [logHeight_linePoint] at this
    exact hL.ne' this
  have hγ' : ¬ (γ.map h.continuous).Homotopic (Path.refl _) := fun hc => hγ <| by
    obtain ⟨F⟩ := hc
    exact ⟨{
      toFun := fun p => h.symm (F p)
      continuous_toFun := h.symm.continuous.comp F.continuous
      map_zero_left := fun t => (congrArg h.symm (F.map_zero_left t)).trans (h.symm_apply_apply _)
      map_one_left := fun t => (congrArg h.symm (F.map_one_left t)).trans (h.symm_apply_apply _)
      prop' := fun s t ht => (congrArg h.symm (F.prop' s t ht)).trans (h.symm_apply_apply _) }⟩
  have hlen : T.pathLength (γ.map h.continuous) ≤ ENNReal.ofReal (K' * L) := by
    calc T.pathLength (γ.map h.continuous)
        ≤ eVariationOn (fun t : I => K' * L * (t : ℝ)) univ := by
          refine iSup_le fun p => le_iSup_of_le p (Finset.sum_le_sum fun j _ => ?_)
          have hp : (p.2.1 j : ℝ) ≤ (p.2.1 (j + 1) : ℝ) := p.2.2.1 (Nat.le_succ j)
          refine (edist_comm _ _).trans_le ((edist_le_of_eventually hfc hK'0 hloc hp).trans
            (le_of_eq ?_))
          rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hK'0,
            abs_of_nonneg (sub_nonneg.2 hp)]
      _ ≤ ENNReal.ofReal (K' * L) := by
          have hm : MonotoneOn (fun t : I => K' * L * (t : ℝ)) univ :=
            fun s _ t _ hst => mul_le_mul_of_nonneg_left (α := ℝ) hst hK'0
          have := hm.eVariationOn_eq (a := (0 : I)) (b := 1) (mem_univ _) (mem_univ _)
          have hu : (univ : Set I) ∩ Icc 0 1 = univ := by
            ext t
            simp [unitInterval.le_one']
          rw [hu] at this
          exact le_of_eq (by simpa using this)
  have hthick : h (proj L 0) ∈ T.thickPart L' := by
    rw [thickPart_eq_univ hL' le_rfl]
    trivial
  have hle := (hthick _ hγ').trans hlen
  rw [ENNReal.ofReal_le_ofReal_iff hK'0] at hle
  linarith

/-- Two circles are `(ε, K)`-near exactly when both are shorter than `ε`, or neither is shorter
and each length is at most `K` times the other. -/
theorem isNear_iff (hL : 0 < L) (hL' : 0 < L') {ε K : ℝ} (hK : 0 < K) :
    ManifoldStructure.IsNear ε K (hypStructure hL) (hypStructure hL') ↔
      (L < ε ∧ L' < ε) ∨ (ε ≤ L ∧ ε ≤ L' ∧ L ≤ K * L' ∧ L' ≤ K * L) := by
  constructor
  · rintro ⟨e, hsrc, himg, -, -, hbl⟩
    rcases lt_or_ge L ε with hε | hε
    · refine Or.inl ⟨hε, not_le.1 fun hε' => ?_⟩
      rw [thickPart_eq_empty hL hε, image_empty, thickPart_eq_univ hL' hε'] at himg
      have h0 : proj L' 0 ∈ (∅ : Set (QuotientManifold (group L'))) := himg ▸ mem_univ _
      exact h0
    · rw [thickPart_eq_univ hL hε] at hsrc himg hbl
      have hε' : ε ≤ L' := not_lt.1 fun hlt => by
        rw [thickPart_eq_empty hL' hlt] at himg
        have h0 : e (proj L 0) ∈ (∅ : Set (QuotientManifold (group L'))) :=
          himg ▸ mem_image_of_mem e (mem_univ _)
        exact h0
      rw [thickPart_eq_univ hL' hε'] at himg
      have hs : e.source = univ := univ_subset_iff.1 hsrc
      have ht : e.target = univ := univ_subset_iff.1 fun y hy => by
        obtain ⟨x, -, rfl⟩ := himg.symm.subset hy
        exact e.map_source (hs ▸ mem_univ x)
      let h := e.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
      have key := fun x K' (hK' : K < K') => (hbl x (mem_univ x)).eventually_pathEDist_le
        (e.continuousAt (hs ▸ mem_univ x)) hK hK' 
      refine Or.inr ⟨hε, hε', ?_, length_le hL hL' hK h fun x K' hK' =>
        (key x K' hK').mono fun y hy => hy.1⟩
      refine length_le hL' hL hK h.symm fun y K' hK' => ?_
      have hev := (h.symm.continuous.tendsto y).eventually
        ((key (h.symm y) K' hK').mono fun z hz => hz.2)
      filter_upwards [hev] with z hz
      have e1 : e (h.symm z) = z := h.apply_symm_apply z
      have e2 : e (h.symm y) = y := h.apply_symm_apply y
      rwa [e1, e2] at hz
  · intro hcase
    refine ⟨(stretchHomeomorph hL.ne' hL'.ne').toOpenPartialHomeomorph, subset_univ _, ?_, ?_,
      ?_, ?_⟩
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, -, -⟩
      · rw [thickPart_eq_empty hL h1, image_empty, thickPart_eq_empty hL' h2]
      · rw [thickPart_eq_univ hL h1, thickPart_eq_univ hL' h2]
        exact image_univ_of_surjective (stretchHomeomorph hL.ne' hL'.ne').surjective
    · intro x _
      obtain ⟨φ, hφ, ψ, hψ, hx, hfx, hd, -⟩ := exists_charts_readIn_stretch hL hL' x
      exact ⟨φ, hφ, ψ, hψ, hx, hfx, hd⟩
    · intro y _
      obtain ⟨φ, hφ, ψ, hψ, hy, hfy, hd, -⟩ := exists_charts_readIn_stretch hL' hL y
      exact ⟨φ, hφ, ψ, hψ, hy, hfy, hd⟩
    · intro x hx
      rcases hcase with ⟨h1, -⟩ | ⟨-, -, h3, h4⟩
      · rw [thickPart_eq_empty hL h1] at hx
        exact hx.elim
      · obtain ⟨φ, hφ, ψ, hψ, hxs, hfx, hd, hv⟩ := exists_charts_readIn_stretch hL hL' x
        refine ⟨φ, hφ, ψ, hψ, hxs, hfx, hd, fun v => ?_⟩
        have hn : 0 ≤ Space.tangentNorm (φ x) v := Real.sqrt_nonneg _
        change _ ≤ Space.tangentNorm (ψ (stretch hL.ne' L' x))
          (fderiv ℝ (ManifoldStructure.readIn φ ψ (stretch hL.ne' L'))
            (Space.coord (φ x)) v) ∧ Space.tangentNorm (ψ (stretch hL.ne' L' x))
          (fderiv ℝ (ManifoldStructure.readIn φ ψ (stretch hL.ne' L'))
            (Space.coord (φ x)) v) ≤ _
        rw [hv v]
        refine ⟨mul_le_mul_of_nonneg_right ?_ hn, mul_le_mul_of_nonneg_right ?_ hn⟩
        · rw [le_div_iff₀ hL, inv_mul_le_iff₀ hK]
          exact h3
        · rw [div_le_iff₀ hL]
          exact h4

end GeodesicCircle

end Hyperbolic

end
