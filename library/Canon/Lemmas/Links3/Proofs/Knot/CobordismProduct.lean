import Canon.Lemmas.Links3.Proofs.Knot.CobordismSlice
import Canon.Lemmas.Links3.Proofs.Knot.LinkCobordism
import Canon.Published3.LinkCobordism.Composition
import Canon.Published3.LinkCobordism.ProductAt

/-!
# Products and composites of link cobordisms

Some proofs stack link cobordisms that are surfaces in the slab `ℝ³ × [0, 1]`. The parts in the slab
of the official identity cobordisms and composites are their products and stacks. There a surface is
a product at a time as soon as its slice and its tangent planes at this time are those of a product.
This holds at all times near a given one exactly when the official cobordism is a product near it.

## Main results

* `Published3.Links.CobordismProduct.toSlab_identity`: the product of a link with the interval.
* `Published3.Links.CobordismProduct.exists_toSlab_comp_eq`: stacks of collared cobordisms.
* `Published3.Links.CobordismProduct.isProductAt_iff`: products near a time.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Published3.Links.CobordismProduct

variable {n n₀ n₁ n₂ : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- **The identity cobordism.** Its part in the slab is the product of the link with the interval.
-/
theorem toSlab_identity
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.identity L).toSlab = Canon.LinkCobordism.product L.toPeriodOne :=
  Knot.LinkCobordism.toSlab_cylinder L

/-- **Composition.** Two cobordisms in the slab with product collars come from official ones, and
their stack is the part in the slab of the composite. -/
theorem exists_toSlab_comp_eq {T : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne}
    {T' : Canon.LinkCobordism L₁.toPeriodOne L₂.toPeriodOne} (hT : T.IsCollared)
    (hT' : T'.IsCollared) : ∃ (S : Knot.LinkCobordism L₀ L₁) (S' : Knot.LinkCobordism L₁ L₂),
      S.toSlab = T ∧ S'.toSlab = T' ∧ (LinkCobordism.comp S S').toSlab = T.stack T' hT hT' := by
  obtain ⟨S, rfl⟩ := LinkCobordism.exists_toSlab_eq T hT
  obtain ⟨S', rfl⟩ := LinkCobordism.exists_toSlab_eq T' hT'
  exact ⟨S, S', rfl, rfl, S.toSlab_stack S'⟩

/-- Over a collar the slices of a cobordism are the same link at all times. -/
theorem isSliceAt_of_isCollarOn {S : Knot.LinkCobordism L₀ L₁} {I : Set ℝ}
    (h : Knot.IsCollarOn S.carrier S.coframe I L₂) (hI : IsOpen I) {t u : ℝ} (ht : t ∈ I)
    (hu : u ∈ I) (hL : LinkCobordism.IsSliceAt S t L) : LinkCobordism.IsSliceAt S u L := by
  let J : Set ℝ := I ∩ (fun r => r + (t - u)) ⁻¹' I
  have hJ : IsOpen J := hI.inter (hI.preimage (by fun_prop))
  have hS : Knot.IsPieceOn S.carrier S.coframe J S 1 (t - u) := fun r hr x => by
    rw [one_mul]
    refine ⟨((h r hr.1).1 x).trans ((h _ hr.2).1 x).symm, fun hx => ?_⟩
    obtain ⟨j, s, rfl⟩ := Knot.Link.mem_carrier.1 (((h r hr.1).1 x).1 hx)
    rw [(h r hr.1).2, (h _ hr.2).2, Knot.rescaleCoframe_collarCoframe one_ne_zero]
  refine ⟨fun x => ((h u hu).1 x).trans (((h t ht).1 x).symm.trans (hL.1 x)), fun i s => ?_⟩
  obtain ⟨V, φ, hφ, q, hq, hqp, hx, hy⟩ := hL.2 i s
  have hV : IsOpen (V ∩ φ ⁻¹' {p | (p.2 - (t - u)) / 1 ∈ J}) :=
    hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen (hJ.preimage (by fun_prop))
  have hd : ∀ w, fderiv ℝ ((Knot.timeAffine 1 (t - u) one_ne_zero).symm ∘ φ) q w =
      fderiv ℝ φ q w := fun w => by
    rw [fderiv_comp q ((Knot.contDiff_timeAffine_symm 1 (t - u) one_ne_zero).differentiable
      (by simp) _) (hφ.differentiableAt hq), Knot.fderiv_timeAffine_symm]
    simp
  refine ⟨_, _, hS.isPositiveChart hJ one_pos (hφ.mono inter_subset_left hV) fun q hq => hq.2, q,
    ⟨hq, ?_⟩, ?_, (hd _).trans hx, ?_⟩
  · rw [mem_preimage, hqp]
    refine ⟨?_, ?_⟩ <;> simpa
  · change ((φ q).1, ((φ q).2 - (t - u)) / 1) = _
    simp [hqp]
  · rw [hd]
    exact hy

/-- Where a surface in the slab is a product at a time, the link is its slice. -/
theorem isSliceAt_of_isProductAt {M₀ M₁ M : Canon.Link} {T : Canon.LinkCobordism M₀ M₁} {t : ℝ}
    (h : T.IsProductAt M t) : T.IsSliceAt t M := by
  refine ⟨Set.ext h.mem_iff, fun i s => ⟨(0, 1), one_pos,
    (h.pos_iff _ _ _).2 ⟨M.mem_image_curve i s, ?_, ?_, ?_⟩⟩⟩
  · exact (h.mem_span_iff _ (M.mem_image_curve i s) _).2 ⟨0, by simp⟩
  · exact (h.mem_span_iff _ (M.mem_image_curve i s) _).2 ⟨1, by rw [M.velocityAt_curve, one_smul]⟩
  · rw [Canon.LinkCobordism.Product.form_apply, M.velocityAt_curve]
    simp [M.deriv_ne_zero i s]

/-- **Products near a time.** An official cobordism is a product near a time between `0` and `1`
exactly when its part in the slab is a product, to first order, at all times near it. -/
theorem isProductAt_iff (S : Knot.LinkCobordism L₀ L₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinkCobordism.IsProductAt S t L ↔
      ∀ᶠ u in 𝓝[Icc 0 1] t, S.toSlab.IsProductAt L.toPeriodOne u := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1,
      (LinkCobordism.IsSliceAt S u L ↔ S.toSlab.IsSliceAt u L.toPeriodOne) := fun u hu => by
    rw [← isSliceAt_iff S hu L.toPeriodOne (Equiv.refl _), L.ofPeriodOne_toPeriodOne]
    rfl
  constructor
  · intro h
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff_ball.1 h
    filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Metric.ball_mem_nhds t hε)] with u hu
    refine S.toSlab.isProductAt_of_open (U := Metric.ball t ε) Metric.isOpen_ball
      ((convex_Icc (0 : ℝ) 1).inter (convex_ball t ε)).isPreconnected (fun r hr => ⟨hr.2, hr.1⟩)
      (fun x r hr => ?_) ⟨ht, Metric.mem_ball_self hε⟩
      ((key t ht).1 (hs t (Metric.mem_ball_self hε))) hu
    rw [L.image_toPeriodOne]
    exact (and_iff_left hr.2).trans ((hs r hr.1).1 x)
  · intro h
    have hs : ∀ᶠ u in 𝓝[Icc 0 1] t, LinkCobordism.IsSliceAt S u L :=
      (h.and self_mem_nhdsWithin).mono fun u hu => (key u hu.2).2 (isSliceAt_of_isProductAt hu.1)
    rcases ht.1.eq_or_lt with rfl | h0
    · obtain ⟨ε, hε, hb⟩ := S.bottom'
      filter_upwards [Iio_mem_nhds hε] with u hu
      exact isSliceAt_of_isCollarOn (I := Iio ε) hb isOpen_Iio hε hu (hs.self_of_nhdsWithin ht)
    rcases ht.2.eq_or_lt with rfl | h1
    · obtain ⟨ε, hε, hb⟩ := S.top'
      have h1 : 1 - ε < 1 := sub_lt_self 1 hε
      filter_upwards [Ioi_mem_nhds h1] with u hu
      exact isSliceAt_of_isCollarOn (I := Ioi (1 - ε)) hb isOpen_Ioi h1 hu
        (hs.self_of_nhdsWithin ht)
    · rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds h0 h1)] at hs

end Published3.Links.CobordismProduct
