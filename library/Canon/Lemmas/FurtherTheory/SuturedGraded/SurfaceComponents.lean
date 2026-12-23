/-
The components of the surface of a balanced diagram are those of the manifold.
-/
import Canon.Lemmas.FloerTheory.SuturedFamily.ConnectedSurface
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece

/-!
# Components of the surface of a balanced diagram

A height flow restricts to every open part that its orbits do not leave.  On a component of the
manifold the middle level of the flow of a balanced diagram is connected, as on a connected
manifold.  So two points of the surface lie in one component of it as soon as they lie in one
component of the manifold.

## Main results

* `FurtherTheory.SuturedGraded.isHeightFlow_opens`: the flow on an open part.
* `FurtherTheory.SuturedGraded.mem_connectedComponent_of_inclusion`: the components.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function TopologicalSpace Sutured

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **A height flow restricts** to an open part that its orbits do not leave. -/
theorem isHeightFlow_opens {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
    (h : IsHeightFlow v g Θ) (U : Opens M) (hU : ∀ t, ∀ q ∈ U, Θ t q ∈ U) :
    IsHeightFlow (M := U) (fun q => v q) (fun q => g q) fun t q => ⟨Θ t q, hU t q q.2⟩ := by
  have hval : ∀ q : U, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : U → M) q := fun q =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine
    { contMDiff_field := Manifold.contMDiff_opens_vectorField h.contMDiff_field
      contMDiff_height := h.contMDiff_height.comp contMDiff_subtype_val
      continuous_flow := ?_
      map_zero := fun q => Subtype.ext (h.map_zero q)
      map_add := fun s t q => Subtype.ext (h.map_add s t q)
      isMIntegralCurve := fun q t => ?_
      field_eq_zero := fun q => h.field_eq_zero q
      mfderiv_pos := fun q hq => ?_
      abs_lt_one := fun q hq => h.abs_lt_one q hq }
  · exact (h.continuous_flow.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · have h1 := h.isMIntegralCurve q t
    exact ⟨h1.1.codRestrict fun t => hU t q q.2, h1.2⟩
  · rw [show (fun q : U => g q) = g ∘ Subtype.val from rfl,
      mfderiv_comp q (h.contMDiff_height.mdifferentiable (by simp) q) (hval q),
      Manifold.mfderiv_opens_subtype_val]
    exact h.mfderiv_pos q hq

variable [CompactSpace M] [T2Space M]

/-- **Few orbits miss the middle level** from above: on each level those that come from a zero. -/
theorem finite_orbits_above {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
    {Θ : ℝ → M → M} (h : IsHeightFlow v g Θ) {d : ℕ} {b : Fin d → M}
    (hb : ∀ j, v (b j) = 0 ∧ ∃ k Φ, IsSaddleChart (fun q => -v q) (b j) k Φ)
    (hz : ∀ q, v q = 0 → 0 ≤ g q → g q < 1 → q ∈ range b) {c : ℝ} (hc : 0 ≤ c) :
    {q | v q ≠ 0 ∧ g q = c ∧ ¬ ∃ t, g (Θ t q) = 0}.Finite := by
  have hB : ∀ j, {q | -v q ≠ 0 ∧ -g q = -c ∧
      Tendsto (fun t => Θ (-t) q) atTop (𝓝 (b j))}.Finite := fun j => by
    obtain ⟨h0, k, Φ, hΦ⟩ := hb j
    exact (hΦ.finite_descending_level h.neg (neg_eq_zero.2 h0) (-c)).1
  refine (finite_iUnion hB).subset ?_
  rintro q ⟨hq, rfl, hno⟩
  have hq1 := (abs_lt.1 (h.abs_lt_one_of_ne hq)).2
  obtain ⟨p, hp, hpI, hlim⟩ := (h.exists_time_or_tendsto_atBot hq hc
    ((finite_range b).subset fun p hp => hz p hp.1 hp.2.1 (hp.2.2.trans_lt hq1))).resolve_left hno
  obtain ⟨j, rfl⟩ := hz p hp hpI.1 (hpI.2.trans_lt hq1)
  exact mem_iUnion.2 ⟨j, neg_ne_zero.2 hq, rfl, hlim.comp tendsto_neg_atTop_atBot⟩

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- The height of a balanced diagram has a flow with no zero on the surface, finitely many zeros
inside and, on each level, finitely many orbits that miss the surface. -/
theorem exists_heightFlow_of_diagram (D : BalancedDiagram γ) :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M), IsHeightFlow v D.height Θ ∧
      {q | q ∈ (𝓡∂ 3).interior M ∧ v q = 0}.Finite ∧
      (∀ q ∈ (𝓡∂ 3).interior M, D.height q = 0 → v q ≠ 0) ∧
      ∀ c, {q | v q ≠ 0 ∧ D.height q = c ∧ ¬ ∃ t, D.height (Θ t q) = 0}.Finite := by
  have hgl := D.isGradientLike
  obtain ⟨-, hf, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  have hlt : ∀ q, D.field q = 0 → |D.height q| < 1 := fun q hq => hgl.abs_lt_one_of_zero hq
  have hZ : {q | D.field q = 0}.Finite :=
    ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => (hzero q).1 hq
  obtain ⟨s, ⟨hs0, hsz⟩, hs1⟩ :
      ∃ s : ℝ, (0 < s ∧ ∀ q, D.field q = 0 → |D.height q| < s) ∧ s < 1 :=
    ((((eventually_gt_nhds one_pos).and (hZ.eventually_all.2 fun q hq =>
      eventually_gt_nhds (hlt q hq))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (1 : ℝ), _).exists
  obtain ⟨v, Θ, h, hvw, hv0⟩ := hgl.exists_heightFlow D.tori_eq_empty hs0.le hs1 hlt
  have hband : IsOpen {q | |D.height q| < s} := isOpen_lt hf.continuous.abs continuous_const
  have hzw : ∀ q, v q = 0 → |D.height q| < 1 → D.field q = 0 := fun q hq hq1 =>
    ((hv0 q).1 hq).resolve_left (not_le.2 hq1)
  have hl0 : ∀ i, D.field (D.lowerZero i) = 0 := fun i => (hzero _).2 (Or.inl ⟨i, rfl⟩)
  have hu0 : ∀ j, D.field (D.upperZero j) = 0 := fun j => (hzero _).2 (Or.inr ⟨j, rfl⟩)
  refine ⟨v, Θ, h, hZ.subset fun q hq => hzw q hq.2 (h.abs_lt_one q hq.1), fun q hq hq0 hv => ?_,
    fun c => ?_⟩
  · rcases (hzero q).1 (hzw q hv (h.abs_lt_one q hq)) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hlz i).2.ne hq0, (huz j).2.ne' hq0]
  · rcases le_total 0 c with hc | hc
    · refine finite_orbits_above h (b := D.upperZero) (fun j => ⟨(hv0 _).2 (Or.inr (hu0 j)), ?_⟩)
        (fun q hq hq0 hq1 => ?_) hc
      · obtain ⟨Φ, hΦ, -⟩ := (huz j).1.exists_isSaddleChart_neg (v := fun q => -v q) hband
          (hsz _ (hu0 j)) fun q hq => congrArg Neg.neg (hvw q (le_of_lt hq))
        exact ⟨2, Φ, hΦ⟩
      · exact ((hzero q).1 (hzw q hq (abs_lt.2 ⟨by linarith, hq1⟩))).resolve_left
          fun ⟨i, hi⟩ => (hlz i).2.not_ge (hi ▸ hq0)
    · refine (finite_orbits_above h.neg (b := D.lowerZero) (c := -c)
        (fun i => ⟨neg_eq_zero.2 ((hv0 _).2 (Or.inr (hl0 i))), ?_⟩)
        (fun q hq hq0 hq1 => ?_) (neg_nonneg.2 hc)).subset ?_
      · obtain ⟨Φ, hΦ, -⟩ := (hlz i).1.exists_isSaddleChart (v := fun q => -(-v q)) hband
          (hsz _ (hl0 i)) fun q hq => (neg_neg _).trans (hvw q (le_of_lt hq))
        exact ⟨0, Φ, hΦ⟩
      · exact ((hzero q).1 (hzw q (neg_eq_zero.1 hq) (abs_lt.2 ⟨by linarith, by linarith⟩))).resolve_right
          fun ⟨j, hj⟩ => (huz j).2.not_ge (hj ▸ neg_nonneg.1 hq0)
      · rintro q ⟨hq, rfl, hno⟩
        exact ⟨neg_ne_zero.2 hq, rfl, fun ⟨t, ht⟩ => hno ⟨-t, neg_eq_zero.1 ht⟩⟩

/-- **Components of the surface.**  Points of the surface in one component of the manifold lie in
one component of the surface. -/
theorem mem_connectedComponent_of_inclusion (D : BalancedDiagram γ) {x y : D.Surface}
    (hxy : D.inclusion y ∈ connectedComponent (D.inclusion x)) : y ∈ connectedComponent x := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  let U : Opens M := ⟨connectedComponent (D.inclusion x), isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨v, Θ, h, hZ, h0, hfin⟩ := exists_heightFlow_of_diagram D
  have hU : ∀ t, ∀ q ∈ U, Θ t q ∈ U := fun t q hq => by
    have h1 : Θ t q ∈ connectedComponent (Θ 0 q) :=
      (isPreconnected_range (h.continuous_orbit q)).subset_connectedComponent (mem_range_self 0)
        (mem_range_self t)
    rw [h.map_zero, connectedComponent_eq_iff_mem.2 hq] at h1
    exact h1
  have hval : Injective (Subtype.val : U → M) := Subtype.val_injective
  have hconn := (isHeightFlow_opens h U hU).isConnected_middle_level
    (hZ.preimage hval.injOn) (fun q hq => h0 q hq)
    fun c => ((hfin c).preimage hval.injOn).subset fun q hq => hq.2
  have himg : D.inclusion '' (D.inclusion ⁻¹' U) =
      Subtype.val '' {q : U | q ∈ (𝓡∂ 3).interior U ∧ D.height q = 0} := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨D.inclusion z, hz⟩, D.range_inclusion.subset (mem_range_self z), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz⟩ := D.range_inclusion.superset hq
      exact ⟨z, show D.inclusion z ∈ U from hz ▸ q.2, hz⟩
  have hpre : IsPreconnected (D.inclusion ⁻¹' U) := by
    rw [← D.isEmbedding.isInducing.isPreconnected_image, himg]
    exact hconn.isPreconnected.image _ continuous_subtype_val.continuousOn
  exact hpre.subset_connectedComponent mem_connectedComponent hxy

end FurtherTheory.SuturedGraded

end
