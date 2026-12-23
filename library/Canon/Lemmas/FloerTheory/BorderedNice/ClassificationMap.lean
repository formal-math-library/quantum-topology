/-
The map of the open disc of a cell to the strip given by a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Immersion
import Canon.Lemmas.FloerTheory.BorderedNice.Classification
import Canon.Lemmas.RiemannSurface.Similarity.InjectiveImmersion

/-!
# The curve as a map of the cell

An injective curve is immersed, so the surface projection of a curve of a cell is a diffeomorphism
from the interior over the cell onto the open disc, and the projection to the strip, read on the
disc, is a smooth map that solves the equation of the structure at its real part.  Over the cell
it takes every value of the strip at most as often as there are corners at one end.

## Main results

* `FloerTheory.BorderedNice.Cell.bijective_fderiv`: the projection is immersed over the open disc.
* `FloerTheory.BorderedNice.Cell.exists_map`: the map of the open disc.
* `FloerTheory.BorderedNice.Cell.ncard_fibre`: the degree.
-/

open Set Filter Metric HeegaardFloer BorderedFloer StripCover DiscBranchedCover
open scoped Real Topology Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedNice.Cell

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}
  (C : Cell H x y ρs n) {J : H.StructureFamily} {V : Set H.Surface} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include C h hn hJ

/-- **The projection is immersed over the open disc**: read in a chart of the source and the
chart at the value its derivative is bijective. -/
theorem bijective_fderiv {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ}
    (hz : 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target)
    (hW : u (DiscBranchedCover.param e z) ∈ C.param '' ball 0 1) :
    Function.Bijective (fderiv ℝ
      (chartAt ℂ (u (DiscBranchedCover.param e z)) ∘ (u ∘ DiscBranchedCover.param e)) z) := by
  have hcurve := (Strips.isSimpleCurve_of_isCurve h).isSurfaceCurveOn_param hJ he
  have hc := CauchyTransform.isCurveAt_chart hcurve hz
  set φ := chartAt ℂ (u (DiscBranchedCover.param e z))
  set F := φ ∘ (u ∘ DiscBranchedCover.param e)
  have hzh : z ∈ half e := ⟨hz.1.le, hz.2⟩
  have hpc : ContinuousAt (DiscBranchedCover.param e) z :=
    (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hz.2)
  have hU : {w | w ∈ half e ∧ u (DiscBranchedCover.param e w) ∈ φ.source ∧
      u (DiscBranchedCover.param e w) ∈ C.param '' ball 0 1} ∈ 𝓝 z := by
    have huc : ContinuousAt (fun w => u (DiscBranchedCover.param e w)) z :=
      h.continuous.1.continuousAt.comp hpc
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show (0 : ℝ) < z.im from hz.1), (isOpen_preimage_target e).mem_nhds hz.2,
      huc.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _)),
      huc.eventually_mem (C.isOpen_image.mem_nhds hW)] with w h1 h2 h3 h4
    exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  have h1 : fderiv ℝ F z 1 ≠ 0 := CauchyTransform.fderiv_ne_zero_of_injOn hc hU
    fun a ha b hb hab => by
      have hab' : DiscBranchedCover.param e a = DiscBranchedCover.param e b :=
        (C.bijOn_interior h hn hJ).injOn ha.2.2 hb.2.2 (φ.injOn ha.2.1 hb.2.1 hab)
      rw [← coord_param e ha.1, hab', coord_param e hb.1]
  have hinj : Function.Injective (fderiv ℝ F z) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc0 => ?_
    set w := fderiv ℝ F z 1
    obtain ⟨T, hT, hI⟩ : ∃ T : ℂ →L[ℝ] ℂ, (∀ a ≠ 0, 0 < (conj a * T a).im) ∧
        fderiv ℝ F z Complex.I = T w := ⟨_, hc.positive, hc.equation.self_of_nhds⟩
    have hsplit : fderiv ℝ F z c = c.re • w + c.im • fderiv ℝ F z Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (by simp [Complex.re_add_im])
    rw [hc0, hI] at hsplit
    have hpos := hT w h1
    have him := congrArg (fun a => (conj w * a).im) hsplit.symm
    simp only [mul_add, Complex.add_im, mul_smul_comm, Complex.smul_im, mul_zero, Complex.zero_im,
      smul_eq_mul] at him
    rw [show (conj w * w).im = 0 by simp [mul_comm], mul_zero, zero_add,
      mul_eq_zero_iff_right hpos.ne'] at him
    rw [him, zero_smul, add_zero] at hsplit
    exact Complex.ext ((smul_eq_zero.1 hsplit.symm).resolve_right h1) him
  exact ⟨hinj, (fderiv ℝ F z).toLinearMap.injective_iff_surjective.1 hinj⟩

/-- **The map of the open disc**: the projection to the strip read on the open disc is smooth, has
its real part strictly between zero and one, and solves the equation of the structure at it. -/
theorem exists_map : ∃ f : H.Surface → ℂ,
    (∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (C.param '' ball 0 1) ∧
    ∀ a ∈ C.param '' ball 0 1, (f a).re ∈ Ioo (0 : ℝ) 1 ∧
      let d : ℂ → ℂ := fun η => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a η
      ∀ ξ : ℂ, d (J (f a).re a ξ) = Complex.I * d ξ := by
  obtain ⟨q₁, -⟩ : (Pm ∩ u ⁻¹' (C.param '' closedBall 0 1)).Nonempty := by
    obtain ⟨q, hq, -⟩ := (C.bijOn_punctures h).1.surjOn
      (C.bot_eq ▸ mem_image_of_mem _ (mem_Iio.2 C.sides_pos))
    exact ⟨q, hq⟩
  have : Nonempty X := ⟨q₁⟩
  set W := C.param '' ball 0 1
  have hW := C.bijOn_interior h hn hJ
  set g := Function.invFunOn u (u ⁻¹' W)
  have hgl : LeftInvOn g u (u ⁻¹' W) := hW.injOn.leftInvOn_invFunOn
  have hfu : ∀ q, u q ∈ W → v (g (u q)) = v q := fun q hq => by rw [hgl hq]
  refine ⟨fun a => v (g a), hfu, ?_⟩
  -- at each point, in a chart of the source at its preimage
  have main : ∀ a ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun b => v (g b)) a ∧
      (v (g a)).re ∈ Ioo (0 : ℝ) 1 ∧
      let d : ℂ → ℂ := fun η => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun b => v (g b)) a η
      ∀ ξ : ℂ, d (J (v (g a)).re a ξ) = Complex.I * d ξ := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := hW.surjOn ha
    obtain ⟨hqD, hqb⟩ := (C.mem_disc_iff h hn hJ).1 hq
    set e := chartAt (EuclideanHalfSpace 2) q
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
    have hqe : q ∈ e.source := mem_chart_source _ _
    set z₀ := coord e q
    have hpz : DiscBranchedCover.param e z₀ = q := param_coord e hqe
    set s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    have hz₀ : z₀ ∈ s := ⟨lt_of_le_of_ne (coord_im_nonneg e q) fun h0 =>
      hqb ((coord_im_eq_zero_iff he hqe).1 h0.symm), (coord_mem_half e hqe).2⟩
    have hcurve := (Strips.isSimpleCurve_of_isCurve h).isSurfaceCurveOn_param hJ he
    have hcv : CauchyTransform.IsSurfaceCurveOn J (u ∘ DiscBranchedCover.param e)
        (v ∘ DiscBranchedCover.param e) s := hcurve
    have hso : s ∈ 𝓝 z₀ := hcv.isOpen.mem_nhds hz₀
    set U : ℂ → H.Surface := u ∘ DiscBranchedCover.param e
    have hUz : U z₀ = u q := congrArg u hpz
    set φ := chartAt ℂ (u q)
    have hφs : u q ∈ φ.source := mem_chart_source ℂ _
    have hUd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z₀ := hcv.smooth.contMDiffAt hso
    have hφd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (U z₀) := by
      rw [hUz]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hφs
    have hF : ContDiffAt ℝ ∞ (φ ∘ U) z₀ := contMDiffAt_iff_contDiffAt.1 (hφd.comp z₀ hUd)
    have hbij : Function.Bijective (fderiv ℝ (φ ∘ U) z₀) := by
      have := C.bijective_fderiv h hn hJ he hz₀
        (by rw [hpz]; exact hq)
      rwa [show u (DiscBranchedCover.param e z₀) = u q from hUz] at this
    set L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ (φ ∘ U) z₀)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
    have hL : HasFDerivAt (φ ∘ U) (L : ℂ →L[ℝ] ℂ) z₀ :=
      (hF.differentiableAt (by simp)).hasFDerivAt
    set Ψ := hF.localInverse hL (by simp)
    have hΨd : ContDiffAt ℝ ∞ Ψ (φ (u q)) := by
      have := hF.to_localInverse hL (by simp)
      rwa [Function.comp_apply, hUz] at this
    have hΨ0 : Ψ (φ (u q)) = z₀ := by
      have := hF.localInverse_apply_image hL (by simp)
      rwa [Function.comp_apply, hUz] at this
    have hright : ∀ᶠ w in 𝓝 (φ (u q)), φ (U (Ψ w)) = w := by
      have := (hF.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse
      rwa [Function.comp_apply, hUz] at this
    have hVd : ContDiffAt ℝ ∞ (v ∘ DiscBranchedCover.param e) z₀ :=
      (hcv.holomorphic.analyticAt hso).contDiffAt.restrict_scalars ℝ
    have hUc : ∀ᶠ w in 𝓝 z₀, w ∈ s ∧ U w ∈ φ.source ∧ U w ∈ W :=
      (eventually_mem_set.2 hso).and
        ((hUd.continuousAt.eventually_mem (φ.open_source.mem_nhds (hUz ▸ hφs))).and
          (hUd.continuousAt.eventually_mem (C.isOpen_image.mem_nhds (hUz ▸ hq))))
    have hφc : ContinuousAt φ (u q) := φ.continuousAt hφs
    have heq : (fun b => v (g b)) =ᶠ[𝓝 (u q)]
        fun b => (v ∘ DiscBranchedCover.param e) (Ψ (φ b)) := by
      have hΨc : Tendsto (fun b => Ψ (φ b)) (𝓝 (u q)) (𝓝 z₀) := by
        have := hΨd.continuousAt.tendsto.comp hφc.tendsto
        rwa [hΨ0] at this
      filter_upwards [φ.open_source.mem_nhds hφs, hφc.eventually hright, hΨc.eventually hUc]
        with b hb hbr hbU
      have hUb : U (Ψ (φ b)) = b := φ.injOn hbU.2.1 hb hbr
      show v (g b) = v (DiscBranchedCover.param e (Ψ (φ b)))
      have := hfu (DiscBranchedCover.param e (Ψ (φ b))) hbU.2.2
      rwa [show u (DiscBranchedCover.param e (Ψ (φ b))) = b from hUb] at this
    have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun b => v (g b)) (u q) := by
      refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((v ∘ DiscBranchedCover.param e) ∘ Ψ) (φ (u q)) :=
        contMDiffAt_iff_contDiffAt.2 ((hΨ0.symm ▸ hVd).comp _ hΨd)
      exact h1.comp (u q)
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hφs)
    have hre : (v (g (u q))).re ∈ Ioo (0 : ℝ) 1 := by
      rw [hfu q hq]
      exact (CurveProjection.isStripMap h).re_mem_Ioo hqb
    refine ⟨hsm, hre, ?_⟩
    -- the derivative of the composite with the curve
    rw [← hUz] at hsm hre ⊢
    set T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun b => v (g b)) (U z₀)
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z₀
    set Jl : ℂ →L[ℝ] ℂ := J (v (g (U z₀))).re (U z₀)
    have hTD : ∀ c : ℂ, T (D c) = c * deriv (v ∘ DiscBranchedCover.param e) z₀ := fun c => by
      have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((fun b => v (g b)) ∘ U) z₀ : ℂ →L[ℝ] ℂ) = T.comp D :=
        mfderiv_comp z₀ (hsm.mdifferentiableAt (by simp)) (hUd.mdifferentiableAt (by simp))
      have h2 : (fun b => v (g b)) ∘ U =ᶠ[𝓝 z₀] v ∘ DiscBranchedCover.param e :=
        hUc.mono fun w hw => hfu (DiscBranchedCover.param e w) hw.2.2
      have h3 := ((hcv.holomorphic.differentiableAt hso).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      rw [h2.mfderiv_eq, mfderiv_eq_fderiv, h3.fderiv] at h1
      refine (DFunLike.congr_fun h1 c).symm.trans ?_
      show c • deriv (v ∘ DiscBranchedCover.param e) z₀ = _
      rw [smul_eq_mul]
    have hvg : v (g (U z₀)) = (v ∘ DiscBranchedCover.param e) z₀ :=
      hfu (DiscBranchedCover.param e z₀) (hUz ▸ hq : U z₀ ∈ W)
    have hJI : D Complex.I = Jl (D 1) := by
      show _ = J (v (g (U z₀))).re (U z₀) (D 1)
      rw [hvg]
      exact hcv.equation z₀ hz₀
    intro d ξ
    obtain ⟨c, hc⟩ : ∃ c : ℂ, D c = ξ := by
      obtain ⟨c, hc⟩ := hbij.2 ξ
      refine ⟨c, ?_⟩
      rw [← hc]
      show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z₀ c : ℂ) = fderiv ℝ (chartAt ℂ (u q) ∘ U) z₀ c
      rw [Strips.Adjunction.mfderiv_eq_fderiv_chart (hUd.mdifferentiableAt (by simp)) c, hUz]
    have hJc : Jl (D c) = D (Complex.I * c) := by
      have hsq : Jl (Jl (D 1)) = -D 1 :=
        hJ.1.1 (v (g (U z₀))).re (Ioo_subset_Icc_self hre) (U z₀) (D 1)
      have e1 : ∀ a : ℂ, D a = a.re • D 1 + a.im • D Complex.I := fun a => by
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg D (by simp [Complex.re_add_im] : a = a.re • (1 : ℂ) + a.im • Complex.I)
      rw [e1 c, map_add, map_smul, map_smul, ← hJI, e1 (Complex.I * c)]
      rw [hJI, hsq]
      simp [add_comm]
    rw [← hc]
    show T (Jl (D c)) = Complex.I * T (D c)
    rw [hJc, hTD, hTD, mul_assoc]
  exact ⟨fun a ha => (main a ha).1.contMDiffWithinAt,
    fun a ha => ⟨(main a ha).2.1, (main a ha).2.2⟩⟩

/-- **The degree over the cell**: every value in the closed strip is taken there at most as often
as there are corners at one end, and exactly so often away from finitely many values. -/
theorem ncard_fibre :
    ∃ B : Set ℂ, B.Finite ∧ ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      let S := {q | q ∉ Pm ∪ Pp ∧ v q = w ∧ u q ∈ C.param '' closedBall 0 1}
      S.Finite ∧ S.ncard ≤ C.sides ∧ (w ∉ B → S.ncard = C.sides) := by
  have hv := CurveProjection.isStripMap h
  have hf := hv.isDiscMap
  have hnc := hv.isNowhereConstant
  set X₁ := u ⁻¹' (C.param '' closedBall 0 1)
  obtain ⟨d, hd⟩ := hf.exists_degree_on hnc (C.isClopen_preimage h hn hJ)
  have hd1 : d = C.sides := by
    rw [← (hd 1 (by simp)).2 fun q _ hq => hf.isSimplePoint_of_mem_boundary hnc
        (hf.mem_boundary_of_norm_eq_one hnc (by rw [hq, norm_one])),
      show completion v Pm Pp ⁻¹' {1} ∩ X₁ = Pm ∩ X₁ from
        Set.ext fun q => by simp [hv.completion_eq_one_iff],
      (C.bijOn_punctures h).1.ncard_eq, ← C.bot_eq, C.injOn_bot.1.ncard_image, ← Finset.coe_Iio,
      ncard_coe_finset, Nat.card_Iio]
  subst hd1
  refine ⟨v '' {q | ¬ IsSimplePoint (completion v Pm Pp) q},
    (hf.finite_not_isSimplePoint hnc).image v, fun w hw => ?_⟩
  set S := {q | q ∉ Pm ∪ Pp ∧ v q = w ∧ u q ∈ C.param '' closedBall 0 1}
  have hS : S = completion v Pm Pp ⁻¹' {toDisc w} ∩ X₁ := by
    rw [hv.completion_fibre hw]
    exact Set.ext fun q => ⟨fun h' => ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩, fun h' => ⟨h'.1.1, h'.1.2, h'.2⟩⟩
  rw [hS]
  refine ⟨(hf.finite_fibre hnc _).inter_of_left _, (hd _ (norm_toDisc_le hw)).1, fun hwB => ?_⟩
  refine (hd _ (norm_toDisc_le hw)).2 fun q _ hq => by_contra fun hns => hwB ?_
  exact ⟨q, hns, ((hv.completion_fibre hw).subset hq).2⟩

end FloerTheory.BorderedNice.Cell
