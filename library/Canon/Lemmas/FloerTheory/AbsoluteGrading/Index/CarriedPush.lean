/-
A push of a surface carried through an open embedding of it into another.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Transport
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.MovedSection
import Canon.Lemmas.FloerAnalysis.IND.Push
import Mathlib.Topology.UrysohnsLemma

/-!
# The carried push

A smooth open embedding of a piece of a surface carries a push to a push of the other surface
that agrees with it near a compact set: the time is multiplied by a bump supported in the piece,
and outside the image nothing moves.  The carried push moves along the image of the field.

## Main results

* `FloerTheory.AbsoluteGrading.exists_carriedPush`: the carried push.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology

namespace FloerTheory.AbsoluteGrading

variable {X : Type*}

open Classical in
/-- The quotient of differences of a map along a moving segment, filled in by the derivative where
the segment is a point, is continuous where the map is continuously differentiable. -/
theorem tendsto_segmentQuotient {g : ℂ → ℂ} {w v₀ : ℂ} {l : Filter X} {x v : X → ℂ} {t : X → ℝ}
    (hg : ContDiffAt ℝ 1 g w) (hx : Tendsto x l (𝓝 w)) (hv : Tendsto v l (𝓝 v₀))
    (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun z => if t z = 0 then fderiv ℝ g (x z) (v z)
      else (t z)⁻¹ • (g (x z + t z • v z) - g (x z))) l (𝓝 (fderiv ℝ g w v₀)) := by
  set L := fderiv ℝ g w
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε / (2 * (‖v₀‖ + 1))
  have hη : 0 < η := by positivity
  have hpair : Tendsto (fun z => (x z + t z • v z, x z)) l (𝓝 (w, w)) := by
    have h := (hx.add (ht.smul hv)).prodMk_nhds hx
    simpa using h
  have h1 := hpair.eventually ((hg.hasStrictFDerivAt one_ne_zero).isLittleO.def hη)
  have h2 := hx.eventually (Metric.tendsto_nhds.1 (hg.continuousAt_fderiv one_ne_zero) η hη)
  have h3 := hv.eventually (Metric.ball_mem_nhds v₀ one_pos)
  have h4 := Metric.tendsto_nhds.1 ((L.continuous.tendsto v₀).comp hv) (ε / 2) (half_pos hε)
  filter_upwards [h1, h2, h3, h4] with z e1 e2 e3 e4
  refine (dist_triangle _ (L (v z)) _).trans_lt ?_
  have hvz : η * ‖v z‖ ≤ ε / 2 := by
    have hle : ‖v z‖ ≤ ‖v₀‖ + 1 := by
      have := norm_sub_norm_le (v z) v₀
      rw [dist_eq_norm] at e3
      linarith
    refine (mul_le_mul_of_nonneg_left hle hη.le).trans (le_of_eq ?_)
    simp only [η]
    field_simp
  have hmain : dist (if t z = 0 then fderiv ℝ g (x z) (v z)
      else (t z)⁻¹ • (g (x z + t z • v z) - g (x z))) (L (v z)) ≤ η * ‖v z‖ := by
    rw [dist_eq_norm]
    split_ifs with h0
    · rw [← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (dist_eq_norm (fderiv ℝ g (x z)) L ▸ e2.le) (norm_nonneg _))
    · simp only [add_sub_cancel_left, map_smul] at e1
      rw [← inv_smul_smul₀ h0 (L (v z)), ← smul_sub, norm_smul, norm_inv]
      rw [norm_smul] at e1
      exact (inv_mul_le_iff₀ (norm_pos_iff.2 h0)).2 (by linarith)
  linarith [show dist (L (v z)) (L v₀) < ε / 2 from e4]

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {Φ : ℝ → S → S} {V : S → ℂ}

/-- **A push is carried through an open embedding**, near a compact set. -/
theorem exists_carriedPush (f : OpenPartialHomeomorph S T)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source) (hΦ : IsPush Φ V) {C : Set S}
    (hC : IsCompact C) (hCs : C ⊆ f.source) :
    ∃ Φ' V', IsPush Φ' V' ∧ (∃ ε > (0 : ℝ), ∀ t, |t| ≤ ε → ∀ p ∈ C,
        Φ t p ∈ f.source ∧ Φ' t (f p) = f (Φ t p)) ∧
      ∀ p ∈ C, V' (f p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) (V p) := by
  classical
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨K, hK, hCK, hKs⟩ := exists_compact_between hC f.open_source hCs
  obtain ⟨χ, hχ1, hχ0, -, hχI⟩ := exists_continuous_one_zero_of_isCompact hC
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hCK)
  have hoff : ∀ p, p ∉ K → χ p = 0 := fun p hp => hχ0 fun h => hp (interior_subset h)
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > (0 : ℝ), ∀ t, |t| ≤ ε → ∀ p ∈ K, Φ t p ∈ f.source := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ K, Φ t p ∈ f.source :=
      hK.eventually_forall_of_forall_eventually fun p hp =>
        (hΦ.continuous.continuousAt (x := ((0 : ℝ), p))).eventually_mem (f.open_source.mem_nhds
          (show Φ 0 p ∈ f.source by rw [hΦ.apply_zero]; exact hKs hp))
    obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨δ / 2, half_pos hδ, fun t ht p hp => hδK (by
      rw [Real.dist_eq, sub_zero]; exact ht.trans_lt (half_lt_self hδ)) p hp⟩
  -- the time at a point
  set τ : ℝ → S → ℝ := fun t p => max (-ε) (min ε (χ p * t))
  have hτ : ∀ t p, |τ t p| ≤ ε := fun t p =>
    abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self hε.le) (min_le_left _ _)⟩
  have hτK : ∀ t p, p ∉ K → τ t p = 0 := fun t p hp => by
    simp [τ, hoff p hp, hε.le]
  have hτs : ∀ t p, p ∈ f.source → Φ (τ t p) p ∈ f.source := fun t p hp => by
    by_cases hpK : p ∈ K
    · exact hεK _ (hτ t p) p hpK
    · rwa [hτK t p hpK, hΦ.apply_zero]
  have hτsmall : ∀ t p, |χ p * t| ≤ ε → τ t p = χ p * t := fun t p h => by
    rw [abs_le] at h
    simp [τ, h.1, h.2]
  set Φ' : ℝ → T → T := fun t q =>
    if q ∈ f '' K then f (Φ (τ t (f.symm q)) (f.symm q)) else q
  set df : S → ℂ →L[ℝ] ℂ := fun p => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) with hdf
  set V' : T → ℂ := fun q =>
    if q ∈ f '' K then df (f.symm q) ((χ (f.symm q) : ℂ) * V (f.symm q)) else 0
  have hfK : IsClosed (f '' K) := (hK.image_of_continuousOn (f.continuousOn.mono hKs)).isClosed
  have hmap : ∀ t p, p ∈ f.source → Φ' t (f p) = f (Φ (τ t p) p) := fun t p hp => by
    by_cases hpK : p ∈ K
    · simp only [Φ', if_pos (mem_image_of_mem f hpK), f.left_inv hp]
    · have : f p ∉ f '' K := fun ⟨p', hp', e⟩ => hpK (f.injOn (hKs hp') hp e ▸ hp')
      simp only [Φ', if_neg this, hτK t p hpK, hΦ.apply_zero]
  have hVmap : ∀ p, p ∈ f.source → V' (f p) = df p ((χ p : ℂ) * V p) := fun p hp => by
    by_cases hpK : p ∈ K
    · simp only [V', if_pos (mem_image_of_mem f hpK), f.left_inv hp]
    · have : f p ∉ f '' K := fun ⟨p', hp', e⟩ => hpK (f.injOn (hKs hp') hp e ▸ hp')
      simp only [V', if_neg this, hoff p hpK, Complex.ofReal_zero, zero_mul, map_zero]
  have hout : ∀ x : ℝ × T, x.2 ∉ f '' K → ∀ᶠ y in 𝓝 x, Φ' y.1 y.2 = y.2 := fun x hx => by
    filter_upwards [continuous_snd.continuousAt.eventually_mem (hfK.isOpen_compl.mem_nhds hx)]
      with y hy using if_neg hy
  have hzero : ∀ q, Φ' 0 q = q := fun q => by
    by_cases hq : q ∈ f '' K
    · obtain ⟨p, hp, rfl⟩ := hq
      rw [hmap 0 p (hKs hp), hτsmall 0 p (by simp [hε.le]), mul_zero, hΦ.apply_zero]
    · exact if_neg hq
  have hsymm : ∀ x : ℝ × T, x.2 ∈ f.target →
      ContinuousAt (fun y : ℝ × T => f.symm y.2) x := fun x hx =>
    (f.continuousAt_symm hx).comp continuous_snd.continuousAt
  have hcont : Continuous fun x : ℝ × T => Φ' x.1 x.2 := continuous_iff_continuousAt.2 fun x => by
    by_cases hq : x.2 ∈ f '' K
    · obtain ⟨p, hp, he⟩ := hq
      have hx : x.2 ∈ f.target := he ▸ f.map_source (hKs hp)
      have hc : ContinuousAt (fun y : ℝ × T => Φ (τ y.1 (f.symm y.2)) (f.symm y.2)) x :=
        ContinuousAt.comp (g := fun z : ℝ × S => Φ z.1 z.2)
          (f := fun y : ℝ × T => (τ y.1 (f.symm y.2), f.symm y.2)) hΦ.continuous.continuousAt
          ((((continuous_const.max (continuous_const.min continuous_id) :
            Continuous fun r : ℝ => max (-ε) (min ε r)).continuousAt).comp
              (f := fun y : ℝ × T => χ (f.symm y.2) * y.1)
              ((χ.continuous.continuousAt.comp (hsymm x hx)).mul continuous_fst.continuousAt)).prodMk
            (hsymm x hx))
      refine (ContinuousAt.comp (x := x) (g := f)
        (f := fun y : ℝ × T => Φ (τ y.1 (f.symm y.2)) (f.symm y.2))
        (f.continuousAt (hτs _ _ (f.map_target hx))) hc).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem (f.open_target.mem_nhds hx)]
        with y hy
      rw [Function.comp_apply, ← hmap _ _ (f.map_target hy), f.right_inv hy]
    · exact continuous_snd.continuousAt.congr ((hout x hq).mono fun y hy => hy.symm)
  refine ⟨Φ', V', ⟨hcont, hzero, fun ψ hψ => ?_⟩, ⟨ε, hε, fun t ht p hp =>
    ⟨hεK t ht p (interior_subset (hCK hp)), ?_⟩⟩, fun p hp => ?_⟩
  swap
  · have h1 : χ p = 1 := hχ1 hp
    rw [hmap t p (hCs hp), hτsmall t p (by rwa [h1, one_mul]), h1, one_mul]
  swap
  · have h1 : χ p = 1 := hχ1 hp
    rw [hVmap p (hCs hp), h1, Complex.ofReal_one, one_mul]
    rfl
  -- the quotient in a chart
  set H : ℝ × T → ℂ := fun x =>
    if x.1 = 0 then component V' ψ x.2 else x.1⁻¹ • (ψ (Φ' x.1 x.2) - ψ x.2) with hH
  refine ⟨{x | x.2 ∈ ψ.source ∧ Φ' x.1 x.2 ∈ ψ.source}, H,
    (ψ.open_source.preimage continuous_snd).inter (ψ.open_source.preimage hcont),
    fun q hq => ⟨hq, by simpa [hzero] using hq⟩, fun x hx => hx, fun x hx => ?_,
    fun x hx => ?_, fun q _ => by simp [hH]⟩
  swap
  · simp only [hH]
    split_ifs with h0
    · rw [h0, hzero, sub_self, zero_smul]
    · rw [smul_inv_smul₀ h0]
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : x.1 = 0
  swap
  · refine ((continuous_fst.continuousAt.inv₀ h0).smul
      ((ContinuousAt.comp (x := x) (g := ψ) (f := fun y : ℝ × T => Φ' y.1 y.2)
        (ψ.continuousAt hx.2) hcont.continuousAt).sub (ContinuousAt.comp (x := x) (g := ψ)
          (f := Prod.snd) (ψ.continuousAt hx.1) continuous_snd.continuousAt))).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually_ne h0] with y hy
    simp [hH, hy]
  by_cases hq : x.2 ∈ f '' K
  swap
  · refine ((continuousAt_const (y := (0 : ℂ))).congr ?_)
    filter_upwards [hout x hq,
      continuous_snd.continuousAt.eventually_mem (hfK.isOpen_compl.mem_nhds hq)] with y hy hy'
    have hv : V' y.2 = 0 := if_neg hy'
    simp [hH, hy, component, hv]
  obtain ⟨p, hp, he⟩ := hq
  have hps : p ∈ f.source := hKs hp
  set φ := chartAt ℂ p
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas p
  have hpφ : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨W₀, H₀, hW₀, h0₀, hm₀, hH₀, he₀, hv₀⟩ := hΦ.exists_quotient φ hφ
  set g := ψ ∘ f ∘ φ.symm
  have hq' : f p ∈ ψ.source := he ▸ hx.1
  have hat : ∀ p' ∈ f.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f p' := fun p' hp' =>
    hf.contMDiffAt (f.open_source.mem_nhds hp')
  have hg : ContDiffAt ℝ 1 g (φ p) := by
    obtain ⟨-, h⟩ := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) (mem_maximalAtlas_real hφ)) (IsManifold.maximalAtlas_subset_of_le (by simp)
      (mem_maximalAtlas_real hψ)) hpφ hq').1 (hat p hps)
    simpa [g, Function.comp_def, contDiffWithinAt_univ] using h
  have hxt : x.2 ∈ f.target := he ▸ f.map_source hps
  have hxp : f.symm x.2 = p := by rw [← he, f.left_inv hps]
  have hs := hsymm x hxt
  set u : ℝ × T → ℝ := fun y => χ (f.symm y.2) * y.1
  have hu : ContinuousAt u x :=
    (χ.continuous.continuousAt.comp hs).mul continuous_fst.continuousAt
  have hu0 : u x = 0 := by simp [u, h0]
  have hW : ∀ᶠ y in 𝓝 x, (u y, f.symm y.2) ∈ W₀ :=
    (hu.prodMk hs).eventually_mem (hW₀.mem_nhds (by rw [hu0, hxp]; exact h0₀ p hpφ))
  have hv : ContinuousAt (fun y => χ (f.symm y.2) • H₀ (u y, f.symm y.2)) x :=
    (χ.continuous.continuousAt.comp hs).smul (ContinuousAt.comp
      (f := fun y => (u y, f.symm y.2)) (hH₀.continuousAt (hW₀.mem_nhds (by
        rw [hu0, hxp]; exact h0₀ p hpφ))) (hu.prodMk hs))
  have hφs : ContinuousAt (fun y : ℝ × T => φ (f.symm y.2)) x :=
    ContinuousAt.comp (g := φ) (φ.continuousAt (by rwa [hxp])) hs
  have key := tendsto_segmentQuotient hg (l := 𝓝 x) (x := fun y => φ (f.symm y.2))
    (v := fun y => χ (f.symm y.2) • H₀ (u y, f.symm y.2)) (t := Prod.fst)
    (v₀ := χ (f.symm x.2) • H₀ (u x, f.symm x.2))
    (by simpa [hxp] using hφs.tendsto) hv.tendsto
    (by simpa [h0] using (continuous_fst.tendsto x : Tendsto Prod.fst (𝓝 x) (𝓝 x.1)))
  -- the quotient is that of the map in the charts
  have hev : ∀ᶠ y in 𝓝 x, H y = if y.1 = 0 then
      fderiv ℝ g (φ (f.symm y.2)) (χ (f.symm y.2) • H₀ (u y, f.symm y.2))
      else y.1⁻¹ • (g (φ (f.symm y.2) + y.1 • χ (f.symm y.2) • H₀ (u y, f.symm y.2)) -
        g (φ (f.symm y.2))) := by
    have habs : ∀ᶠ y in 𝓝 x, |u y| ≤ ε :=
      (hu.abs.eventually_lt (g := fun _ => ε) continuousAt_const
        (by simpa [hu0] using hε)).mono fun y hy => hy.le
    filter_upwards [hW, habs,
      continuous_snd.continuousAt.eventually_mem (ψ.open_source.mem_nhds hx.1),
      continuous_snd.continuousAt.eventually_mem (f.open_target.mem_nhds hxt),
      hs.eventually_mem (φ.open_source.mem_nhds (show f.symm x.2 ∈ φ.source by rwa [hxp]))]
      with y hyW hyε hyψ hyt hyφ
    set p' := f.symm y.2
    have hp' : p' ∈ f.source := f.map_target hyt
    have hfy : f p' = y.2 := f.right_inv hyt
    simp only [hH]
    split_ifs with hy0
    · have hχy : u y = 0 := by simp [u, hy0]
      rw [hχy, hv₀ p' hyφ, component, component, ← hfy, hVmap p' hp']
      have hc := fderiv_chart_change (hat p' hp') (IsManifold.chart_mem_maximalAtlas p') hφ
        (IsManifold.chart_mem_maximalAtlas (f p')) hψ (mem_chart_source ℂ p') hyφ
        (mem_chart_source ℂ (f p')) (hfy ▸ hyψ)
      have hd : HasFDerivAt (chartAt ℂ (f p') ∘ f ∘ (chartAt ℂ p').symm) (df p')
          (chartAt ℂ p' p') := hasFDerivAt_inCharts ((hat p' hp').mdifferentiableAt one_ne_zero)
      rw [show g = ψ ∘ f ∘ φ.symm from rfl, hc, hd.fderiv]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.mul_apply', chartSlope_self, Complex.real_smul]
      congr 2
      rw [mul_left_comm, ← mul_assoc (deriv _ _) (deriv _ _),
        ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas p') hφ
          (IsManifold.chart_mem_maximalAtlas p') (mem_chart_source ℂ p') hyφ
          (mem_chart_source ℂ p'),
        ChartChange.deriv_self (mem_chart_source ℂ p'), one_mul]
    · have e := he₀ _ hyW
      simp only at e
      rw [smul_comm y.1, ← mul_smul, show χ p' * y.1 = u y from rfl, ← e, add_sub_cancel]
      simp only [g, Function.comp_apply, φ.left_inv (hm₀ _ hyW).1, φ.left_inv (hm₀ _ hyW).2]
      rw [show u y = τ y.1 p' from (hτsmall _ _ hyε).symm, ← hmap _ _ hp', hfy]
  have hx0 := hev.self_of_nhds
  rw [if_pos h0, hxp] at hx0
  rw [hxp] at key
  exact ContinuousAt.congr
    (by rw [ContinuousAt, if_pos h0, hxp]; exact key) (hev.mono fun y hy => hy.symm)

end FloerTheory.AbsoluteGrading

end
