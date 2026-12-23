/-
The boundary punctures of a marked surface: the marked points and the official charts.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.BoundaryArc
import Canon.Other.Proofs.Lemmas.Skein.HomotopicArcs
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Homotopic

/-!
# Corners at marked points

Let `S` be a marked surface of the proofs.  The boundary punctures of the surface without its marked
points are the marked points of the boundary.  The arcs that the proofs call parallel to the corner
arc at a marked point, up to homotopy with the ends moving in the boundary, are the arcs that cut
off this puncture officially (`Skein.IsCornerCurveAt`), for simple arcs that are not trivial.

## Main results

* `Published2.Links.StatedTangle.exists_isParallelToCorner`: an arc that cuts off a boundary
  puncture is parallel to the corner arc at a marked point.
* `Published2.Links.StatedTangle.exists_forall_isParallelToCorner`: the arcs parallel to the corner
  arc at one marked point cut off one boundary puncture.
-/

open Set Topology Filter Skein Canon.Skein Skein.PuncturedHalfPlane
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published2.Links.StatedTangle

variable {S : Canon.MarkedSurface} {o : Manifold.Orientation (𝓡∂ 2) S.punctured}

/-- **A boundary puncture is a marked point.**  A chart of the surface without its marked points at
a boundary puncture tends to a marked point of the boundary. -/
theorem exists_tendsto_marked {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : Skein.IsCornerChart (𝓡∂ 2) ψ) :
    ∃ p ∈ S.marked, p ∈ S.boundary ∧ Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
  obtain ⟨V, hV, hVd⟩ := S.marked.finite_toSet.t2_separation
  -- near the puncture the chart is near the marked points
  have hout : ∀ U : Set S.carrier, IsOpen U → (S.marked : Set S.carrier) ⊆ U →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
        (ψ x : S.carrier) ∈ U := by
    intro U hU hPU
    have hK : IsCompact (Subtype.val ⁻¹' Uᶜ : Set S.punctured) :=
      IsInducing.subtypeVal.isCompact_preimage' hU.isClosed_compl.isCompact fun y hy => by
        rw [Subtype.range_coe]
        exact fun h => hy (hPU h)
    obtain ⟨δ, hδ, -, h⟩ := exists_pos_forall_notMem hψ hK
    exact ⟨δ, hδ, fun x hx h0 h1 => by simpa using h x hx h0 h1⟩
  obtain ⟨δ, hδ, hin⟩ := hout (⋃ q ∈ (S.marked : Set S.carrier), V q)
    (isOpen_biUnion fun q _ => (hV q).2) fun q hq => mem_biUnion hq (hV q).1
  set Q := {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} with hQ
  have hb0 : bd (δ / 2) ∈ Q := by
    refine ⟨bd_ne_zero (half_pos hδ).ne', by simpa [bd] using hδ, ?_⟩
    simp only [bd, pt_val_one, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hc : ContinuousOn (fun x => (ψ x : S.carrier)) {0}ᶜ :=
    continuous_subtype_val.comp_continuousOn hψ.1
  have hpre : IsPreconnected ((fun x => (ψ x : S.carrier)) '' Q) :=
    (isPreconnected_puncturedSquare hδ).image _ (hc.mono fun x hx => hx.1)
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ (S.marked : Set S.carrier), (ψ (bd (δ / 2)) : S.carrier) ∈ V p := by
    have := hin _ hb0.1 hb0.2.1 hb0.2.2
    simpa only [mem_iUnion, exists_prop] using this
  -- the punctured square goes into the neighbourhood of one marked point
  have hsub : (fun x => (ψ x : S.carrier)) '' Q ⊆ V p := by
    refine hpre.subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q (_ : q ∈ (S.marked : Set S.carrier) \ {p}) => (hV q).2) ?_ ?_
      ⟨_, mem_image_of_mem _ hb0, hp0⟩
    · refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨q, ⟨hq, hqp⟩, hyq⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hVd hp hq (Ne.symm hqp)) hy hyq
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hin x hx.1 hx.2.1 hx.2.2)
      by_cases hqp : q = p
      · exact Or.inl (hqp ▸ hxq)
      · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ hxq)
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2),
      x ≠ 0 ∧ x.1 0 < ε ∧ |x.1 1| < ε := by
    intro ε hε
    have hx (k : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 k :=
      (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
    have h : {x : EuclideanHalfSpace 2 | x.1 0 < ε ∧ |x.1 1| < ε} ∈
        𝓝 (0 : EuclideanHalfSpace 2) :=
      ((isOpen_lt (hx 0) continuous_const).inter
        (isOpen_lt (hx 1).abs continuous_const)).mem_nhds
          ⟨hε, (abs_zero (α := ℝ)).trans_lt hε⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with x hx hx'
    exact ⟨hx, hx'.1, hx'.2⟩
  have htend : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
    refine (nhds_basis_opens p).tendsto_right_iff.2 ?_
    rintro W ⟨hpW, hW⟩
    obtain ⟨ε, hε, hinW⟩ := hout (W ∪ ⋃ q ∈ (S.marked : Set S.carrier) \ {p}, V q)
      (hW.union (isOpen_biUnion fun q _ => (hV q).2)) (fun q hq => by
        by_cases hqp : q = p
        · exact Or.inl (hqp ▸ hpW)
        · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ (hV q).1))
    filter_upwards [hev δ hδ, hev ε hε] with x hx hx'
    rcases hinW x hx'.1 hx'.2.1 hx'.2.2 with h | h
    · exact h
    · obtain ⟨q, ⟨hq, hqp⟩, hxq⟩ := mem_iUnion₂.1 h
      exact absurd hxq (disjoint_left.1 (hVd hp hq (Ne.symm hqp)) (hsub ⟨x, hx, rfl⟩))
  refine ⟨p, hp, ?_, htend⟩
  have hb : Tendsto bd (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : EuclideanHalfSpace 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => bd_ne_zero hs⟩
    have h0 : bd 0 = (0 : EuclideanHalfSpace 2) :=
      ext_val (by simp [bd]; rfl) (by simp [bd]; rfl)
    rw [← h0]
    exact continuous_bd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)).mem_of_tendsto
    (htend.comp hb) (eventually_nhdsWithin_of_forall fun s hs =>
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        ((hψ.2.2 _ (bd_ne_zero hs)).2 (by simp [bd])))

/-- **Charts at a marked point.**  A chart of the proofs at a marked point of the boundary is, away
from the origin, an official chart of the surface without its marked points at a boundary
puncture. -/
theorem exists_isCornerChart {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
    (hψ : Canon.Skein.IsCornerChart S p ψ) :
    ∃ ψ₀ : EuclideanHalfSpace 2 → S.punctured, Skein.IsCornerChart (𝓡∂ 2) ψ₀ ∧
      ∀ x ≠ 0, (ψ₀ x : S.carrier) = ψ x := by
  classical
  have h0 : halfPlanePoint 0 = 0 := Subtype.ext (by
    ext i; fin_cases i <;> simp [halfPlanePoint] <;> rfl)
  have hne {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : ψ x ∈ S.punctured := fun h =>
    hx (hψ.chart.1.injective ((hψ.isolated x h).trans (by rw [← h0, hψ.origin])))
  have hb1 : bd 1 ≠ 0 := bd_ne_zero one_ne_zero
  set ψ₀ : EuclideanHalfSpace 2 → S.punctured :=
    fun x => if hx : x = 0 then ⟨_, hne hb1⟩ else ⟨_, hne hx⟩ with hψ₀
  have hval {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : (ψ₀ x : S.carrier) = ψ x := by
    simp only [hψ₀, dif_neg hx]
  have hemb : IsEmbedding (Subtype.val ∘ (standardHalfDisc \ {0}).domRestrict ψ₀) := by
    rw [show Subtype.val ∘ (standardHalfDisc \ {0}).domRestrict ψ₀ =
      ψ ∘ Subtype.val from funext fun x => hval x.2.2]
    exact hψ.chart.1.isEmbedding.comp IsEmbedding.subtypeVal
  have hcont : ContinuousOn ψ₀ {0}ᶜ :=
    IsInducing.subtypeVal.continuousOn_iff.2
      (hψ.chart.1.continuous.continuousOn.congr fun x hx => hval hx)
  refine ⟨ψ₀, ⟨hcont, ⟨.of_comp ?_ continuous_subtype_val hemb, ?_⟩, fun x hx => ?_⟩,
    fun x => hval⟩
  · exact (hcont.mono fun x hx => hx.2).domRestrict
  · have : range ((standardHalfDisc \ {0}).domRestrict ψ₀) =
        Subtype.val ⁻¹' (ψ '' standardHalfDisc) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2.1, (hval x.2.2).symm⟩
      · rintro ⟨x, hx, hxy⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          refine y.2 ?_
          rw [← hxy, ← h0, hψ.origin]
          exact hψ.mem
        exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((hval hx0).trans hxy)⟩
    rw [this]
    exact ((TwoPunctures.isCompact_standardHalfDisc.image
      hψ.chart.1.continuous).isClosed).preimage continuous_subtype_val
  · exact ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).trans
      (by rw [hval hx]; exact hψ.chart.isBoundaryPoint_iff.trans (isBoundaryPoint_halfPlane x))

/-- **The corner arcs of the proofs.**  The projection of the corner arc of the proofs in a chart at
a marked point is parallel to the standard curve in this chart. -/
theorem isParallel_cornerArc {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
    (hψ : Canon.Skein.IsCornerChart S p ψ) {ψ₀ : EuclideanHalfSpace 2 → S.punctured}
    (hψ₀ : Skein.IsCornerChart (𝓡∂ 2) ψ₀) (h : ∀ x ≠ 0, (ψ₀ x : S.carrier) = ψ x) (ε ε' : ℤˣ) :
    IsParallel (fun t => ((hψ.cornerArc ε ε').arc (0 : Fin 1) t).proj.1)
      fun t => ψ₀ (standardCurve t) := by
  have hsin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * t) / 2 :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)) zero_le_two
  set g : ℝ → EuclideanHalfSpace 2 := fun t => (cornerBand t).proj.1 with hg
  have hg0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (g t).1 0 = Real.sin (Real.pi * t) / 2 :=
    planeCoords_zero (hsin ht)
  have hg1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (g t).1 1 = -Real.cos (Real.pi * t) / 2 :=
    planeCoords_one (hsin ht)
  have hgc : ContinuousOn g (Icc 0 1) := (contMDiffOn_planeCoords (P := ℝ)
    (u := fun t => Real.sin (Real.pi * t) / 2) (v := fun t => -Real.cos (Real.pi * t) / 2)
    (by fun_prop) (by fun_prop) fun t => hsin).continuousOn
  have hgne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ≠ 0 := by
    intro e
    have e0 : Real.sin (Real.pi * t) / 2 = 0 :=
      (hg0 ht).symm.trans (congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) e)
    have e1 : -Real.cos (Real.pi * t) / 2 = 0 :=
      (hg1 ht).symm.trans (congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) e)
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  refine (isParallel_comp hψ₀ hgc standardCurve_spec.1.continuousOn (fun t ht => ?_)
    (fun b => ⟨?_, (standardCurve_spec.2.2 b).1, ?_⟩) standardCurve_spec.2.1).congr
      (fun t ht => Subtype.ext ?_) fun _ _ => rfl
  · rw [hg0 (Ioo_subset_Icc_self ht)]
    exact half_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (mul_lt_of_lt_one_right Real.pi_pos ht.2))
  · rw [hg0 (endTime_mem b)]
    cases b <;> simp [endTime]
  · rw [hg1 (endTime_mem b), (standardCurve_spec.2.2 b).2]
    cases b <;> norm_num [endTime]
  · rw [h _ (hgne ht)]
    show (insertPoint ψ (1 / 2) (1 / 2) (cornerBand (projIcc 0 1 zero_le_one t))).proj.1 = _
    rw [projIcc_of_mem _ ht]
    rfl

/-- **Corner curves are parallel to corners.**  If the projection of an arc of a tangle is parallel
to a simple arc that cuts off a boundary puncture, then the arc is parallel, in the sense of the
proofs, to the corner arc at a marked point. -/
theorem exists_isParallelToCorner {T : Tangle S.punctured} {i : Fin T.numArcs}
    {γ : ℝ → S.punctured} (hγ : IsSimpleArc γ) (hi : IsParallel (fun t => (T.arc i t).proj.1) γ)
    (h : ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1)) : ∃ p, T.IsParallelToCorner i p := by
  obtain ⟨-, ψ, hψ, -, himg⟩ := h
  obtain ⟨p, hp, hb, hlim⟩ := exists_tendsto_marked hψ
  obtain ⟨φ, hφ⟩ := Canon.Skein.exists_isCornerChart hp hb
  obtain ⟨φ₀, hφ₀, hval⟩ := exists_isCornerChart hφ
  have h0 : φ 0 = p := by
    rw [← hφ.origin]
    exact congrArg φ (Subtype.ext (by ext i; fin_cases i <;> simp [halfPlanePoint] <;> rfl))
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), ψ x ∈ φ₀ '' (standardHalfDisc \ {0}) := by
    have hU : φ '' standardHalfDisc ∈ 𝓝 p := by
      rw [← h0]
      exact hφ.chart.1.isOpenMap.image_mem_nhds HalfPlaneBoundary.standardHalfDisc_mem_nhds_zero
    filter_upwards [hlim hU] with x ⟨z, hz, hzx⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact (ψ x).2 (show (ψ x : S.carrier) ∈ (S.marked : Set S.carrier) from
        (show p = ψ x from h0.symm.trans hzx) ▸ hp)
    exact ⟨z, ⟨hz, hz0⟩, Subtype.ext ((hval z hz0).trans hzx)⟩
  have hψγ : IsParallel γ fun t => ψ (standardCurve t) :=
    hγ.isParallel_of_image_eq (isSimpleArc_standardCurve hψ) (by
      rw [← himg, TwoPunctures.cornerCurve_eq_image_arch, image_image])
  exact ⟨p, 1, 1, _, _, hφ.isCornerArc 1 1, areHomotopicArcs_iff.2 (hi.trans (hψγ.trans
    ((isParallel_of_eventually_mem hφ₀ hψ hnear).trans
      (isParallel_cornerArc hφ hφ₀ hval 1 1).symm)))⟩

/-- A point whose corner arc is parallel to an arc of a tangle is a marked point of the boundary. -/
theorem mem_marked_of_isParallelToCorner {p : S.carrier} {T : Tangle S.punctured}
    {i : Fin T.numArcs} (h : T.IsParallelToCorner i p) : p ∈ S.marked ∧ p ∈ S.boundary := by
  obtain ⟨-, -, -, -, ⟨hp, ψ, hψ, rfl, -⟩, -⟩ := h
  exact ⟨hp, hψ.isBoundaryPoint_iff.2 ((isBoundaryPoint_halfPlane _).2 (by simp [halfPlanePoint]))⟩

/-- **Arcs parallel to a corner.**  At every marked point of the boundary there is a chart at a
boundary puncture with the following property.  Let an arc of a tangle be parallel, in the sense of
the proofs, to the corner arc at this point, and its projection be parallel to a simple arc that is
not trivial.  Then this simple arc cuts off the puncture. -/
theorem exists_forall_isParallelToCorner (hS : Surface.IsPuncturedBordered o) {p : S.carrier}
    (hp : p ∈ S.marked) (hb : p ∈ S.boundary) :
    ∃ ψ : EuclideanHalfSpace 2 → S.punctured, Skein.IsCornerChart (𝓡∂ 2) ψ ∧
      ∀ (T : Tangle S.punctured) (i : Fin T.numArcs) (γ : ℝ → S.punctured), IsSimpleArc γ →
        ¬ Skein.IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) →
        IsParallel (fun t => (T.arc i t).proj.1) γ → T.IsParallelToCorner i p →
          IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1) := by
  obtain ⟨φ, hφ⟩ := Canon.Skein.exists_isCornerChart hp hb
  obtain ⟨φ₀, hφ₀, hval⟩ := exists_isCornerChart hφ
  obtain ⟨ψ, hψ, h⟩ := exists_forall_isCornerCurveAt hS hφ₀
  refine ⟨ψ, hψ, fun T i γ hγ hn hi ⟨ε, ε', β, j, hβ, hj⟩ => h _ hγ hn (hi.symm.trans ?_)⟩
  exact (areHomotopicArcs_iff.1 (hj.trans (hβ.areHomotopicArcs (hφ.isCornerArc 1 1) j 0))).trans
    (isParallel_cornerArc hφ hφ₀ hval 1 1)

end Published2.Links.StatedTangle
