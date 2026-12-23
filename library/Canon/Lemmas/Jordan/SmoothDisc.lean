/-
Compact smooth curves of the plane and the smooth discs that their circles bound.
-/
import Canon.Lemmas.Jordan.DefiningFunction
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold.HalfPlaneAtlas
import Canon.Lemmas.Surface.DiscParametrisation
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Topology.Algebra.Order.Field

/-!
# Compact smooth curves and smooth discs of the plane

A compact subset of the plane that is a smooth regular curve near each of its points
(`PlaneCurve.IsCurveAt`) consists of finitely many disjoint Jordan curves, each of which is again
such a curve.  The closed cell of a Jordan curve of this kind is the image of the closed unit disc
under a smooth map of the plane that embeds a neighbourhood of the disc.

## Main results

* `PlaneCurve.exists_circles`: the circles of a compact smooth curve.
* `PlaneCurve.exists_smoothDisc`: the smooth disc bounded by a smooth Jordan curve.
-/

open Set Filter Topology Metric Function
open scoped ContDiff Manifold

noncomputable section

namespace PlaneCurve

/-- A pair of a non-zero functional on the plane and its turn is a linear coordinate system. -/
theorem exists_coordinates {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ A : ℂ ≃L[ℝ] ℝ × ℝ, ∀ v, A v = (L v, L (Complex.I * v)) := by
  set B : ℂ →L[ℝ] ℝ × ℝ := L.prod (L.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I))
  have hinj : Injective B := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have h1 : L w = 0 := congrArg Prod.fst hw
    have h2 : L (Complex.I * w) = 0 := congrArg Prod.snd hw
    refine hL (ContinuousLinearMap.ext fun z => ?_)
    have hz : z = (z / w).re • w + (z / w).im • (Complex.I * w) := by
      conv_lhs => rw [← div_mul_cancel₀ z hw0, ← Complex.re_add_im (z / w)]
      simp only [Complex.real_smul]
      ring
    rw [hz, map_add, map_smul, map_smul, h1, h2]
    simp
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap)
      (by rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self])).1 hinj)),
    fun v => rfl⟩

/-- Near a point where the differential of a smooth function is not zero, the function is the
first coordinate of a chart of the plane which is smooth with smooth inverse. -/
theorem exists_chart {U : Set ℂ} {f : ℂ → ℝ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hdf : fderiv ℝ f p ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), p ∈ e.source ∧ e.source ⊆ U ∧
      (∀ z ∈ e.source, (e z).1 = f z) ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨A, hA⟩ := exists_coordinates hdf
  set Φ : ℂ → ℝ × ℝ := fun z => (f z, (A z).2) with hΦ
  have hAs : ContDiff ℝ ∞ fun z => (A z).2 := A.contDiff.snd
  have hΦs : ∀ z ∈ U, ContDiffAt ℝ ∞ Φ z := fun z hz =>
    (hf.contDiffAt (hU.mem_nhds hz)).prodMk hAs.contDiffAt
  have hd : HasFDerivAt Φ (A : ℂ →L[ℝ] ℝ × ℝ) p := by
    have h1 := ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => (A z).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (A : ℂ →L[ℝ] ℝ × ℝ)) p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (A : ℂ →L[ℝ] ℝ × ℝ)).hasFDerivAt
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
    · show fderiv ℝ f p v = (A v).1
      rw [hA]
    · rfl
  set e₀ := (hΦs p hp).toOpenPartialHomeomorph Φ hd (by simp)
  have hopen : IsOpen (U ∩ fderiv ℝ Φ ⁻¹'
      range ((↑) : (ℂ ≃L[ℝ] ℝ × ℝ) → ℂ →L[ℝ] ℝ × ℝ)) :=
    ((ContDiffOn.continuousOn_fderiv_of_isOpen (fun z hz => (hΦs z hz).contDiffWithinAt) hU
      (by simp))).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  set e := e₀.restrOpen _ hopen
  have hsub : e.source ⊆ U := fun z hz => hz.2.1
  refine ⟨e, ⟨(hΦs p hp).mem_toOpenPartialHomeomorph_source hd (by simp), hp,
    A, hd.fderiv.symm⟩, hsub, fun z _ => rfl,
    fun z hz => (hΦs z (hsub hz)).contDiffWithinAt, fun y hy => ?_⟩
  obtain ⟨hyU, A', hA'⟩ := (e.map_target hy).2
  refine (e.contDiffAt_symm (f₀' := A') hy ?_ (hΦs _ hyU)).contDiffWithinAt
  rw [hA']
  exact ((hΦs _ hyU).differentiableAt (by simp)).hasFDerivAt

/-- A smooth curve is an open arc near each of its points. -/
theorem IsCurveAt.exists_arc {X : Set ℂ} {p : ℂ} (h : IsCurveAt X p) (hp : p ∈ X) :
    ∃ g : ℝ → X, IsOpenEmbedding g ∧ (⟨p, hp⟩ : X) ∈ range g := by
  obtain ⟨U, f, hU, hpU, hf, hdf, hX⟩ := h
  obtain ⟨e, hpe, heU, hef, -, -⟩ := exists_chart hU hpU hf hdf
  have hXe : ∀ z ∈ e.source, (z ∈ X ↔ (e z).1 = 0) := fun z hz => by
    have := Set.ext_iff.1 hX z
    simp only [mem_inter_iff, heU hz, and_true, mem_ofPred_eq] at this
    rw [hef z hz]
    exact this
  have hep : e p = (0, (e p).2) := Prod.ext ((hXe p hpe).1 hp) rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hpe)
  set φ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  set k : ℝ → ℝ := fun t => (e p).2 + ε * (φ t : ℝ)
  have hk : IsOpenEmbedding k :=
    ((Homeomorph.mulLeft₀ ε hε.ne').trans (Homeomorph.addLeft (e p).2)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding)
  have hkr : ∀ t, |k t - (e p).2| < ε := fun t => by
    have h1 : |(φ t : ℝ)| < 1 := abs_lt.2 (φ t).2
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε h1
  have hkt : ∀ t, ((0 : ℝ), k t) ∈ e.target := fun t => hball (by
    rw [mem_ball, hep, dist_prod_same_left, Real.dist_eq]
    exact hkr t)
  have hmem : ∀ t, e.symm (0, k t) ∈ X := fun t =>
    (hXe _ (e.map_target (hkt t))).2 (by rw [e.right_inv (hkt t)])
  set g : ℝ → X := fun t => ⟨e.symm (0, k t), hmem t⟩
  refine ⟨g, .of_continuous_injective_isOpenMap ?_ ?_ ?_, φ.symm ⟨0, by norm_num⟩, ?_⟩
  · exact (e.continuousOn_symm.comp_continuous (continuous_const.prodMk hk.continuous) hkt
      ).subtype_mk _
  · exact fun s t hst => hk.injective (congrArg Prod.snd
      (e.symm.injOn (hkt s) (hkt t) (congrArg Subtype.val hst)))
  · intro S hS
    set Q : Set (ℝ × ℝ) := e.target ∩ (univ ×ˢ (k '' S))
    have hQ : IsOpen (e.symm '' Q) := e.symm.isOpen_image_of_subset_source
      (e.open_target.inter (isOpen_univ.prod (hk.isOpenMap S hS))) inter_subset_left
    convert hQ.preimage continuous_subtype_val using 1
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨t, ht, he⟩
      exact ⟨(0, k t), ⟨hkt t, trivial, mem_image_of_mem k ht⟩, congrArg Subtype.val he⟩
    · rintro ⟨q, ⟨hq, -, t, ht, hqt⟩, rfl : e.symm q = z⟩
      have h0 : q.1 = 0 := by
        have := (hXe _ (e.map_target hq)).1 hz
        rwa [e.right_inv hq] at this
      exact ⟨t, ht, Subtype.ext (congrArg e.symm (Prod.ext h0.symm hqt))⟩
  · refine Subtype.ext ?_
    simp [g, k, ← hep, e.left_inv hpe]

/-- A compact smooth curve of the plane consists of finitely many disjoint smooth Jordan
curves. -/
theorem exists_circles {X : Set ℂ} (hX : IsCompact X) (h : ∀ p ∈ X, IsCurveAt X p) :
    ∃ 𝒞 : Set (Set ℂ), 𝒞.Finite ∧ ⋃₀ 𝒞 = X ∧ 𝒞.PairwiseDisjoint id ∧
      ∀ C ∈ 𝒞, (∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = C) ∧
        ∀ p ∈ C, IsCurveAt C p := by
  have := isCompact_iff_compactSpace.1 hX
  choose g hg hgx using fun x : X => (h x x.2).exists_arc x.2
  have hcomp : ∀ x y : X, y ∈ connectedComponent x → range (g y) ⊆ connectedComponent x :=
    fun x y hy => by
      rw [connectedComponent_eq hy]
      exact (isPreconnected_range (hg y).continuous).subset_connectedComponent (hgx y)
  have hopen : ∀ x : X, IsOpen (connectedComponent x) := fun x =>
    isOpen_iff_forall_mem_open.2 fun y hy =>
      ⟨range (g y), hcomp x y hy, (hg y).isOpen_range, hgx y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => connectedComponent x) hopen
    fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine ⟨range fun x : X => Subtype.val '' connectedComponent x, ?_, ?_, ?_, ?_⟩
  · refine ((t.finite_toSet.image fun x => Subtype.val '' connectedComponent x)).subset ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨x, hx, by dsimp only; rw [connectedComponent_eq hxy]⟩
  · refine Subset.antisymm (sUnion_subset ?_) fun z hz =>
      ⟨_, ⟨⟨z, hz⟩, rfl⟩, ⟨z, hz⟩, mem_connectedComponent, rfl⟩
    rintro _ ⟨y, rfl⟩
    exact (image_subset_range _ _).trans_eq Subtype.range_coe
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hux, rfl⟩ ⟨v, hvy, huv⟩
    rw [Subtype.ext huv] at hvy
    exact hne (by dsimp only; rw [connectedComponent_eq hux, connectedComponent_eq hvy])
  · rintro _ ⟨x, rfl⟩
    set K := connectedComponent x
    have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace K := Subtype.connectedSpace isConnected_connectedComponent
    have harcs : ∀ y : K, ∃ g' : ℝ → K, IsOpenEmbedding g' ∧ y ∈ range g' := fun y => by
      have hr : ∀ t, g y.1 t ∈ K := fun t => hcomp x y.1 y.2 (mem_range_self t)
      obtain ⟨t, ht⟩ := hgx y.1
      exact ⟨fun t => ⟨g y.1 t, hr t⟩, IsOpenEmbedding.of_comp _
        (hopen x).isOpenEmbedding_subtypeVal (hg y.1), t, Subtype.ext ht⟩
    rcases OpenArc.nonempty_homeomorph_real_or_circle harcs with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact (not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℝ)) e.compactSpace).elim
    refine ⟨⟨fun ζ => ((e.symm ζ : X) : ℂ),
      continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous),
      fun a b hab => e.symm.injective (Subtype.ext (Subtype.ext hab)), ?_⟩, ?_⟩
    · ext z
      constructor
      · rintro ⟨ζ, rfl⟩
        exact mem_image_of_mem _ (e.symm ζ).2
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e ⟨y, hy⟩, by simp⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.1 (hopen x)
      refine (h y y.2).of_inter_eq hV (hVK.ge hy) ?_
      ext z
      exact ⟨fun hz => ⟨⟨⟨z, hz.1⟩, hVK.le hz.2, rfl⟩, hz.2⟩,
        fun hz => ⟨by obtain ⟨w, -, rfl⟩ := hz.1; exact w.2, hz.2⟩⟩

/-- **A smooth Jordan curve bounds a smooth disc.**  The closed cell of the curve is the image of
the closed unit disc under a smooth map of the plane which embeds a neighbourhood of the disc and
carries the unit circle onto the curve and the open disc onto the inside. -/
theorem exists_smoothDisc {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    (hsm : ∀ p ∈ range γ, IsCurveAt (range γ) p) :
    ∃ (β : ℂ → ℂ) (O : Set ℂ), ContDiff ℝ ∞ β ∧ IsOpen O ∧ closedBall 0 1 ⊆ O ∧ InjOn β O ∧
      (∀ z ∈ O, Injective (fderiv ℝ β z)) ∧ β '' sphere 0 1 = range γ ∧
      β '' ball 0 1 = Jordan.inside (range γ) ∧ β '' closedBall 0 1 = Jordan.cell (range γ) := by
  set J := range γ
  obtain ⟨W, f, hW, hJW, hf, hzero, hneg, hpos, hdf⟩ := exists_definingFunction hγ hinj hsm
  set F := Jordan.cell J
  have hFW : ∀ z ∈ W, (z ∈ F ↔ f z ≤ 0) := fun z hz => by
    constructor
    · rintro (hz' | hz')
      exacts [(hneg z hz').le, ((hzero z hz).2 hz').le]
    · intro hle
      by_cases hz' : z ∈ Jordan.inside J
      · exact Or.inl hz'
      · exact Or.inr ((hzero z hz).1 (le_antisymm hle (hpos z hz hz')))
  -- flattening charts
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set M : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.equivRealProdCLM.symm.trans L
  have hM : ∀ q, M q 0 = q.1 := fun q => by simp [M, L]
  set ι := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hcharts : ∀ x : F, ∃ d : Manifold.HalfPlaneChart ι ι F x,
      (ι (d.toFlat x) 0 = 0 ↔ (x : ℂ) ∈ J) := by
    rintro ⟨x, hx⟩
    by_cases hxJ : x ∈ J
    · obtain ⟨e, hxe, heW, hef, he, hes⟩ :=
        exists_chart (f := fun z => -f z) hW (hJW (Or.inr hxJ)) hf.neg.contDiffOn
          (by rw [fderiv_fun_neg]; exact neg_ne_zero.2 (hdf x hxJ))
      refine ⟨⟨e.transHomeomorph M.toHomeomorph, hxe,
        M.contDiff.comp_contDiffOn he, hes.comp M.symm.contDiff.contDiffOn fun y hy => hy,
        fun u => rfl, ?_⟩, ?_⟩
      · ext y
        constructor
        · rintro ⟨z, ⟨hz, hzF⟩, rfl⟩
          refine ⟨(e.transHomeomorph M.toHomeomorph).map_source hz, rfl, ?_⟩
          show 0 ≤ M (e z) 0
          rw [hM, hef z hz]
          exact neg_nonneg.2 ((hFW z (heW hz)).1 hzF)
        · rintro ⟨hy, -, hy0⟩
          refine ⟨(e.transHomeomorph M.toHomeomorph).symm y,
            ⟨(e.transHomeomorph M.toHomeomorph).map_target hy, ?_⟩,
            (e.transHomeomorph M.toHomeomorph).right_inv hy⟩
          have hys : M.symm y ∈ e.target := hy
          show e.symm (M.symm y) ∈ F
          rw [hFW _ (heW (e.map_target hys))]
          have h1 := hM (M.symm y)
          rw [M.apply_symm_apply] at h1
          have h2 := hef _ (e.map_target hys)
          rw [e.right_inv hys] at h2
          have : 0 ≤ y 0 := hy0
          linarith
      · show M (e x) 0 = 0 ↔ x ∈ J
        rw [hM, hef x hxe]
        simp [hxJ, (hzero x (hJW (Or.inr hxJ))).2 hxJ]
    · have hxi : x ∈ Jordan.inside J := hx.resolve_right hxJ
      set T := ((Homeomorph.addRight (-x)).trans L.toHomeomorph).trans
        (Homeomorph.addRight (EuclideanSpace.single 0 1))
      have hT : ∀ z, T z 0 = (z - x).re + 1 := fun z => by simp [T, L, sub_eq_add_neg]
      set d := T.toOpenPartialHomeomorph.restrOpen (ball x (1 / 2) ∩ Jordan.inside J)
        (isOpen_ball.inter (Jordan.isOpen_inside (isCompact_range hγ).isClosed))
      have hsrc : ∀ z, z ∈ d.source ↔ z ∈ ball x (1 / 2) ∩ Jordan.inside J := fun z =>
        ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
      have hpos : ∀ z ∈ d.source, 0 < T z 0 := fun z hz => by
        have h1 := mem_ball_iff_norm.1 ((hsrc z).1 hz).1
        have h2 := abs_le.1 (Complex.abs_re_le_norm (z - x))
        rw [hT]
        linarith
      refine ⟨⟨d, (hsrc x).2 ⟨mem_ball_self (by norm_num), hxi⟩, ?_, ?_, fun u => rfl, ?_⟩, ?_⟩
      · exact ((L.contDiff.comp (contDiff_id.add contDiff_const)).add contDiff_const).contDiffOn
      · exact ((L.symm.contDiff.comp (contDiff_id.add contDiff_const)).add
          contDiff_const).contDiffOn
      · ext y
        constructor
        · rintro ⟨z, ⟨hz, -⟩, rfl⟩
          exact ⟨d.map_source hz, rfl, (hpos z hz).le⟩
        · rintro ⟨hy, -⟩
          exact ⟨d.symm y, ⟨d.map_target hy, Or.inl ((hsrc _).1 (d.map_target hy)).2⟩,
            d.right_inv hy⟩
      · exact iff_of_false (hpos x ((hsrc x).2 ⟨mem_ball_self (by norm_num), hxi⟩)).ne' hxJ
  obtain ⟨cs, hman, hdom, hder, hbdry⟩ := Manifold.exists_chartedSpace_of_halfPlaneChart hcharts
  let _ := cs
  have := hman
  obtain ⟨φ, hφ, -, hφr⟩ := Jordan.exists_isEmbedding_closedBall hγ hinj
  have htype : Surface.IsOfType F 0 1 0 := Surface.isOfType_closedBall_complex.of_homeomorph
    (hφ.toHomeomorph.trans (Homeomorph.setCongr hφr))
  obtain ⟨β, hβ, hβinj, hβd, hβr, hβb⟩ := Surface.exists_param_closedBall htype hdom.contMDiff
    Subtype.val_injective hder
  rw [Subtype.range_coe] at hβr
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, (‖z‖ = 1 ↔ β z ∈ J) := fun z hz => by
    rw [hβb z hz, hbdry, Subtype.image_preimage_coe]
    exact ⟨fun h => h.2, fun h => ⟨hβr ▸ mem_image_of_mem β hz, h⟩⟩
  have hsph : β '' sphere 0 1 = J := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hb z (sphere_subset_closedBall hz)).1 (mem_sphere_zero_iff_norm.1 hz)
    · obtain ⟨z, hz, rfl⟩ := hβr.ge (show y ∈ F from Or.inr hy)
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((hb z hz).2 hy), rfl⟩
  have hball : β '' ball 0 1 = Jordan.inside J := by
    rw [← closedBall_sdiff_sphere, hβinj.image_sdiff_subset sphere_subset_closedBall, hsph, hβr]
    refine Subset.antisymm (fun y hy => hy.1.resolve_right hy.2) fun y hy =>
      ⟨Or.inl hy, disjoint_left.1 (Jordan.disjoint_inside J) hy⟩
  -- a neighbourhood
  have hstrict : ∀ z, HasStrictFDerivAt β (fderiv ℝ β z) z := fun z =>
    hβ.contDiffAt.hasStrictFDerivAt (by simp)
  have hdet : IsOpen {z : ℂ | Injective (fderiv ℝ β z)} := by
    have : {z : ℂ | Injective (fderiv ℝ β z)} = {z | (fderiv ℝ β z).det ≠ 0} := by
      ext z
      show Injective (fderiv ℝ β z).toLinearMap ↔ LinearMap.det (fderiv ℝ β z).toLinearMap ≠ 0
      rw [← LinearMap.ker_eq_bot, ← not_iff_not, not_not, LinearMap.det_eq_zero_iff_ker_ne_bot]
    rw [this]
    exact isOpen_ne_fun
      (ContinuousLinearMap.continuous_det.comp (hβ.continuous_fderiv (by simp))) continuous_const
  obtain ⟨s, hs, hsinj⟩ := hβinj.exists_mem_nhdsSet (isCompact_closedBall 0 1)
    (fun z _ => hβ.continuous.continuousAt) fun z hz => by
      have he : ((LinearEquiv.ofInjectiveEndo (fderiv ℝ β z).toLinearMap
          (hβd z hz)).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) = fderiv ℝ β z := ContinuousLinearMap.ext fun _ => rfl
      have h1 := hstrict z
      rw [← he] at h1
      refine ⟨_, (h1.toOpenPartialHomeomorph β).open_source.mem_nhds
        h1.mem_toOpenPartialHomeomorph_source, ?_⟩
      have := (h1.toOpenPartialHomeomorph β).injOn
      rwa [h1.toOpenPartialHomeomorph_coe] at this
  obtain ⟨O, hO, hBO, hOs⟩ := mem_nhdsSet_iff_exists.1 hs
  exact ⟨β, O ∩ {z : ℂ | Injective (fderiv ℝ β z)}, hβ, hO.inter hdet, subset_inter hBO hβd,
    hsinj.mono (inter_subset_left.trans hOs), fun z hz => hz.2, hsph, hball, hβr⟩

end PlaneCurve
