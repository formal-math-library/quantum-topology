/-
A Seifert surface of a knot of Euclidean space pushed into the 4-ball.
-/
import Canon.Lemmas.Knot.AlexanderOne.PushEdge
import Canon.Lemmas.Knot.AlexanderOne.PushFlat
import Canon.Lemmas.Knot.SeifertCollar
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Knot.SeifertSphere
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# A Seifert surface pushed into the 4-ball

A Seifert surface `F` of a knot `k` of `ℝ³` goes by the inverse stereographic projection to a
surface `G` of the 3-sphere bounded by `k.toSphere`.  A unit normal field gives a two-sided collar
of `G` off the knot, and the collar coordinate of the knot in `F` gives a depth.  So the pushed
surface is a proper locally flat surface in the ball, meeting the sphere in the knot, whose
complement is path connected with infinite cyclic fundamental group counted by the crossings of
the trace.  The depth may be taken constant near any compact set of `F` off the knot.

## Main results

* `Knot.AlexanderOne.isCompact_stereoInv_image`,
  `Knot.AlexanderOne.isPathConnected_stereoInv_image_diff`: the surface in the sphere.
* `Knot.AlexanderOne.exists_push_data`: depth and collar, with the properties above.
* `Knot.AlexanderOne.setOf_norm_eq_one_pushedSurface`: the boundary of the pushed surface.
-/

open scoped Manifold ContDiff Topology
open Set Metric TopManifold

noncomputable section

namespace Knot.AlexanderOne

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The image of a Seifert surface in the sphere is compact. -/
theorem isCompact_stereoInv_image (hF : IsSeifertSurface k F) : IsCompact (stereoInv '' F) :=
  hF.isCompact.image continuous_stereoInv

/-- Off the knot the image of a Seifert surface in the sphere is path connected. -/
theorem isPathConnected_stereoInv_image_diff (hF : IsSeifertSurface k F) :
    IsPathConnected (stereoInv '' F \ k.toSphere.carrier) := by
  rw [Link.toSphere, Link.carrier_map, ← image_sdiff stereoInv_injective]
  exact (isPathConnected_diff_of_isSurfaceWithEdgeAt hF.isConnected hF.2.1 hF.2.2).image
    continuous_stereoInv

/-- The knot lies on the image of its Seifert surface. -/
theorem carrier_toSphere_subset (hF : IsSeifertSurface k F) :
    k.toSphere.carrier ⊆ stereoInv '' F := by
  rw [Link.toSphere, Link.carrier_map]
  refine image_mono fun p hp => ?_
  obtain ⟨φ, -, hpφ, hF', hC⟩ := hF.2.2 p hp
  have h : φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC ▸ mem_image_of_mem φ ⟨hpφ, hp⟩
  exact (mem_iff_of_image_source_inter_eq φ hF' hpφ).2 ⟨h.2.1, h.2.2.ge⟩

/-- The chart `φ` of `ℝ³` with its coordinates shifted cyclically, read on the sphere. -/
def cycleChart (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) :=
  stereoChart.trans (φ.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm).toHomeomorph.toOpenPartialHomeomorph)

/-- **The pushed Seifert surface.**  For a Seifert surface `F` of a knot of `ℝ³` with a unit
normal field `ν` and a compact part `A` of `F` off the knot there are a depth and a collar of the
surface in the sphere such that the pushed surface is a proper surface of the ball, the depth is
a constant on `F` near `A` and nowhere greater, and the collar runs from each point along `ν`, to the side of the
sign of the height. -/
theorem exists_push_data (hF : IsSeifertSurface k F)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A) (hAF : A ⊆ F \ k.carrier) :
    ∃ (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ)
      (Φ : ↥(stereoInv '' F \ k.toSphere.carrier) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (c : ℝ), 0 < c ∧ c < 1 ∧
      IsPushDepth (stereoInv '' F) k.toSphere.carrier d ∧
      IsSideCollar (stereoInv '' F) k.toSphere.carrier Φ ∧
      IsProperSubmanifold 4 2 (pushedSurface (stereoInv '' F) d) ∧
      (∃ O, IsOpen O ∧ A ⊆ O ∧ ∀ x ∈ F ∩ O, d (stereoInv x) = c) ∧
      (∀ x ∈ F, d (stereoInv x) ≤ c) ∧
      ∀ (b : ↥(stereoInv '' F \ k.toSphere.carrier)) (s : ℝ),
        ∃ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), x ∈ F \ k.carrier ∧ stereoInv x = b.1 ∧
          (0 < r ↔ 0 < s) ∧ (r = 0 ↔ s = 0) ∧ Φ (b, s) = stereoInv (x + r • ν x) := by
  obtain ⟨e, hec, he0, hezero, hechart⟩ := exists_depthProfile hF.2.2
  have hcar : k.toSphere.carrier = stereoInv '' k.carrier := by rw [Link.toSphere, Link.carrier_map]
  -- the constant
  obtain ⟨c, hc, hc1, hcA⟩ : ∃ c, 0 < c ∧ c < 1 ∧ ∀ x ∈ A, c < e x := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun x hx => hx.elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn hne (hec.mono fun x hx => (hAF hx).1)
    have hpos : 0 < e x₀ := lt_of_le_of_ne (he0 _ (hAF hx₀).1) fun h =>
      (hAF hx₀).2 ((hezero _ (hAF hx₀).1).1 h.symm)
    refine ⟨min (e x₀ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun x hx => ?_⟩
    have := hmin hx
    simp only [mem_ofPred_eq] at this
    linarith [min_le_left (e x₀ / 2) (1 / 2)]
  let d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun y => min (e (stereoProj (y : EuclideanSpace ℝ (Fin 4)))) c
  have hdS : ∀ x, d (stereoInv x) = min (e x) c := fun x => by simp [d, stereoProj_stereoInv]
  have hd : IsPushDepth (stereoInv '' F) k.toSphere.carrier d := by
    refine ⟨carrier_toSphere_subset hF, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · refine continuous_min.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const)
      refine hec.comp ?_ ?_
      · rintro _ ⟨x, -, rfl⟩
        exact ((differentiableAt_stereoProj (stereoInv_apply_three_ne_one x)).continuousAt.comp
          continuous_subtype_val.continuousAt).continuousWithinAt
      · rintro _ ⟨x, hx, rfl⟩
        change stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4)) ∈ F
        rwa [stereoProj_stereoInv]
    · rw [hcar] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hxF : x ∈ F := by
        obtain ⟨z, hz, hzx⟩ := carrier_toSphere_subset hF (hcar ▸ mem_image_of_mem _ hx)
        exact stereoInv_injective hzx ▸ hz
      rw [hdS, (hezero _ hxF).2 hx, min_eq_left hc.le]
    · obtain ⟨⟨x, hx, rfl⟩, hxC⟩ := hy
      rw [hdS, lt_min_iff]
      refine ⟨lt_of_le_of_ne (he0 x hx) fun h => hxC ?_, hc⟩
      rw [hcar]
      exact mem_image_of_mem _ ((hezero x hx).1 h.symm)
    · exact (min_le_right _ _).trans_lt hc1
  -- the collar
  obtain ⟨w, -, hw, Φ₀, hΦ₀, hΦ₀eq⟩ :=
    exists_bicollar k.isClosed_carrier hF.2.1 hν hunit ho one_pos
  have hdiff : stereoInv '' (F \ k.carrier) = stereoInv '' F \ k.toSphere.carrier := by
    rw [hcar, image_sdiff stereoInv_injective]
  let ι : ↥(F \ k.carrier) ≃ₜ ↥(stereoInv '' F \ k.toSphere.carrier) :=
    (isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hdiff)
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let Φ : ↥(stereoInv '' F \ k.toSphere.carrier) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => stereoInv (Φ₀ (ι.symm z.1, σ z.2) : EuclideanSpace ℝ (Fin 3))
  have hσ00 : (σ 0 : ℝ) = 0 := by
    have h : ∀ x : ℝ, ((orderIsoIooNegOneOne ℝ) x : ℝ) = x / (1 + |x|) := fun x => by
      simp only [orderIsoIooNegOneOne, StrictMono.orderIsoOfRightInverse]
      rfl
    exact (h 0).trans (by simp)
  have hσpos : ∀ s, 0 < (σ s : ℝ) ↔ 0 < s := fun s => by
    have h := (orderIsoIooNegOneOne ℝ).lt_iff_lt (x := 0) (y := s)
    rw [← Subtype.coe_lt_coe] at h
    rw [show ((orderIsoIooNegOneOne ℝ) 0 : ℝ) = 0 from hσ00] at h
    exact h
  have hσ0 : ∀ s, (σ s : ℝ) = 0 ↔ s = 0 := fun s => by
    conv_lhs => rw [← hσ00, Subtype.coe_inj, σ.injective.eq_iff]
  have hιs : ∀ b, stereoInv ((ι.symm b : ↥(F \ k.carrier)) : EuclideanSpace ℝ (Fin 3)) = b.1 :=
    fun b => by
      conv_rhs => rw [← ι.apply_symm_apply b]
      rfl
  have hΦ : IsSideCollar (stereoInv '' F) k.toSphere.carrier Φ := by
    refine ⟨?_, fun b => ?_, fun z => ?_⟩
    · exact (isOpenEmbedding_stereoInv.comp
        (k.isClosed_carrier.isOpen_compl.isOpenEmbedding_subtypeVal.comp hΦ₀)).comp
        (ι.symm.prodCongr σ).isOpenEmbedding
    · simp only [Φ, hΦ₀eq, (hσ0 0).2 rfl, zero_mul, zero_smul, add_zero, hιs]
    · rw [hcar]
      rintro ⟨x, hx, hxz⟩
      exact (Φ₀ (ι.symm z.1, σ z.2)).2 (stereoInv_injective hxz ▸ hx)
  refine ⟨d, Φ, c, hc, hc1, hd, hΦ, ?_, ?_,
    fun x _ => (hdS x).trans_le (min_le_right _ _), fun b s => ?_⟩
  · refine isProperSubmanifold_pushedSurface hd (isCompact_stereoInv_image hF) ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxC⟩
      have hxk : x ∉ k.carrier := fun h => hxC (hcar ▸ mem_image_of_mem _ h)
      obtain ⟨φ, -, hxφ, hφF⟩ := hF.2.1 x ⟨hx, hxk⟩
      refine ⟨cycleChart φ, ?_, fun y hy => ?_⟩
      · simp [cycleChart, hxφ, stereoInv_mem_stereoChart_source]
      obtain ⟨hys, hyφ⟩ : y ∈ stereoChart.source ∧ stereoChart y ∈ φ.source := by
        simpa [cycleChart] using hy
      have hyx : stereoInv (stereoChart y) = y := stereoChart.left_inv hys
      rw [← hyx, stereoInv_injective.mem_set_image]
      rw [mem_iff_of_image_source_inter_eq φ hφF hyφ]
      simp [cycleChart, stereoChart_stereoInv]
    · intro y hy
      rw [hcar] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨ψ, hxψ, hψF, hψe⟩ := hechart x hx
      have hxF : x ∈ F := by
        obtain ⟨z, hz, hzx⟩ := carrier_toSphere_subset hF (hcar ▸ mem_image_of_mem _ hx)
        exact stereoInv_injective hzx ▸ hz
      let ψ' := ψ.restrOpen (ψ.source ∩ ψ ⁻¹' {w | w 0 < c})
        (ψ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const))
      have hxψ' : x ∈ ψ'.source := by
        refine ⟨hxψ, hxψ, ?_⟩
        rw [mem_preimage, mem_ofPred_eq, ← hψe x hxψ hxF, (hezero x hxF).2 hx]
        exact hc
      have htr : ∀ y ∈ (stereoChart.trans ψ').source,
          y ∈ stereoChart.source ∧ stereoChart y ∈ ψ'.source := fun y hy => by
        simpa [OpenPartialHomeomorph.trans_source] using hy
      refine ⟨stereoChart.trans ψ', ?_, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨stereoInv_mem_stereoChart_source x, by
          rw [mem_preimage, stereoChart_stereoInv]; exact hxψ'⟩
      · intro y hy
        obtain ⟨hys, hyψ⟩ := htr y hy
        have hyx : stereoInv (stereoChart y) = y := stereoChart.left_inv hys
        rw [← hyx, stereoInv_injective.mem_set_image, hyx]
        exact hψF _ hyψ.1
      · intro y hy hyG
        obtain ⟨hys, hyψ⟩ := htr y hy
        have hyx : stereoInv (stereoChart y) = y := stereoChart.left_inv hys
        rw [← hyx, stereoInv_injective.mem_set_image] at hyG
        have hlt : ψ (stereoChart y) 0 < c := hyψ.2.2
        rw [← hyx, hdS, hψe _ hyψ.1 hyG, min_eq_left hlt.le, hyx]
        rfl
  · obtain ⟨O, hO, hOe⟩ := (_root_.continuousOn_iff'.1 hec) (Ioi c) isOpen_Ioi
    refine ⟨O, hO, fun x hx => ?_, fun x hx => ?_⟩
    · exact ((Set.ext_iff.1 hOe x).1 ⟨hcA x hx, (hAF hx).1⟩).1
    · rw [hdS, min_eq_right (le_of_lt ((Set.ext_iff.1 hOe x).2 ⟨hx.2, hx.1⟩).1)]
  · refine ⟨ι.symm b, σ s * w (ι.symm b), (ι.symm b).2, hιs b, ?_, ?_, by simp only [Φ, hΦ₀eq]⟩
    · rw [mul_pos_iff_of_pos_right (hw _).1, hσpos]
    · rw [mul_eq_zero, or_iff_left (hw _).1.ne', hσ0]

/-- The pushed Seifert surface meets the sphere in the knot. -/
theorem setOf_norm_eq_one_pushedSurface {d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hd : IsPushDepth (stereoInv '' F) k.toSphere.carrier d) :
    {p | p ∈ pushedSurface (stereoInv '' F) d ∧ ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1} =
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ k.toSphere.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨_, (norm_eq_one_iff_of_mem_pushedSurface hd hp).1 hn, ?_⟩
    have := norm_smul_pushDir (p : EuclideanSpace ℝ (Fin 4))
    rwa [hn, one_smul] at this
  · rintro ⟨q, hq, hqp⟩
    refine ⟨⟨q, hd.subset hq, ?_⟩, by rw [← hqp, norm_eq_of_mem_sphere]⟩
    rw [hd.eq_zero q hq, sub_zero, one_smul, hqp]

end Knot.AlexanderOne
