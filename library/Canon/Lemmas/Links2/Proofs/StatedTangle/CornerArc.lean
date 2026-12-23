/-
Corner arcs: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Checks.CornerArcHomotopy
import Canon.Lemmas.Links2.Proofs.StatedTangle.CornerClass
import Canon.Lemmas.Links2.Proofs.StatedTangle.CornerHomotopy
import Canon.Lemmas.Links2.Proofs.StatedTangle.TrivialComponents
import Canon.Lemmas.Skein.CornerEnd
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Homotopic

/-!
# Corner arcs

At a marked boundary point of a surface the proofs have corner arcs, stated tangles of one framed
arc around the point.  Officially the marked points are taken out, and a corner arc is a stated
tangle of one band around a boundary puncture which cuts off no half-disc.  On a punctured bordered
surface the corner arcs which are not trivial represent the official corner arcs with the same
states at the same puncture.

## Main results

* `Published2.Links.StatedTangle.isOrientedCorner_puncturedChart_iff`: a chart at a marked point is
  an official one when its corner arc is not trivial.
* `Published2.Links.StatedTangle.isCornerArc_puncturedChart_iff`: the corner arc of a chart.
* `Published2.Links.StatedTangle.exists_isCornerArc_iff`: corner arcs.
* `Published2.Links.StatedTangle.exists_isBadArc_iff`: bad arcs.
-/

noncomputable section

open Set Filter Canon Canon.Skein Skein Skein.HalfPlaneBoundary
open Published2.Links.MarkedSurface (puncturedOrientation preserves_val)
open scoped Manifold ContDiff Topology unitInterval

namespace Published2.Links.StatedTangle

section Trivial

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F} {i : Fin T.numArcs} {j : Fin T'.numArcs}

/-- The projection of an arc to the surface, as a path. -/
def arcPath (T : Tangle F) (i : Fin T.numArcs) : Path (T.arc i 0).proj.1 (T.arc i 1).proj.1 where
  toFun t := (T.arc i t).proj.1
  continuous_toFun := (contMDiff_shadow.comp_contMDiffOn
    (T.isTangleBand.smooth i)).continuousOn.comp_continuous continuous_subtype_val Subtype.prop
  source' := rfl
  target' := rfl

/-- The only arc of a tangle is trivial when its projection can be moved into the boundary. -/
theorem isTrivialArc_iff_movesInto (h0 : otherShadow T i = ∅) :
    T.IsTrivialArc i ↔ MovesInto ((𝓡∂ 2).boundary F) (arcPath T i) := by
  rw [isTrivialArc_iff, h0]
  constructor
  · rintro ⟨a, b, p, q, hp, hpq, c, hc⟩
    exact MovesInto.congr (γ := p.map continuous_subtype_val)
      ⟨q.map continuous_subtype_val, fun t => connectedComponentIn_subset _ _ (hc t),
        hpq.map ⟨_, continuous_subtype_val⟩⟩ hp
  · rintro ⟨ρ, hρ, h⟩
    have he : Continuous fun z : F => (⟨z, id⟩ : ↥(∅ : Set F)ᶜ) := continuous_id.subtype_mk _
    exact ⟨_, _, (arcPath T i).map he, ρ.map he, fun t => rfl, h.map ⟨_, he⟩, _, fun t =>
      (isPreconnected_range ρ.continuous).subset_connectedComponentIn ⟨0, ρ.source⟩
        (range_subset_iff.2 hρ) ⟨t, rfl⟩⟩

/-- An arc homotopic to a trivial one, the ends moving in the boundary, is trivial, when there are
no other components. -/
theorem IsTrivialArc.of_areHomotopicArcs (hj : T'.IsTrivialArc j) (h : T.AreHomotopicArcs i T' j)
    (h0 : otherShadow T i = ∅) (h0' : otherShadow T' j = ∅) : T.IsTrivialArc i := by
  rw [isTrivialArc_iff_movesInto h0'] at hj
  rw [isTrivialArc_iff_movesInto h0]
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  let K : C(I × I, F) := ⟨fun q => H (q.1, q.2),
    hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩⟩
  have hl (s : I) : K (s, 0) ∈ (𝓡∂ 2).boundary F := hb false s s.2
  have hr (s : I) : K (s, 1) ∈ (𝓡∂ 2).boundary F := hb true s s.2
  cases r
  · exact hj.of_square K (fun t => h₀ t t.2) (fun t => h₁ t t.2) hl hr
  · exact hj.symm.of_square K (fun t => h₀ t t.2) (fun t => h₁ t t.2) hl hr

end Trivial

variable {S : MarkedSurface} {p : S.carrier} {χ : EuclideanHalfSpace 2 → S.carrier}

/-- A corner arc has no other components. -/
theorem otherShadow_cornerArc (h : IsCornerChart S p χ) (ε ε' : ℤˣ) :
    otherShadow (h.cornerArc ε ε').toTangle (0 : Fin 1) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  rcases hz with ⟨j, -⟩ | ⟨j, hj, -⟩
  exacts [j.elim0, hj (Subsingleton.elim (α := Fin 1) _ _)]

/-- The chart at a puncture is an embedding of the half-plane without the origin. -/
theorem isEmbedding_puncturedChart (h : IsCornerChart S p χ) :
    Topology.IsEmbedding fun x : puncturedHalfPlane => puncturedChart h x := by
  have hc : Continuous fun x : puncturedHalfPlane => puncturedChart h x :=
    (contMDiffOn_puncturedChart h).continuousOn.domRestrict
  refine .of_comp hc continuous_subtype_val ?_
  have e : Subtype.val ∘ (fun x : puncturedHalfPlane => puncturedChart h x) = χ ∘ Subtype.val :=
    funext fun x => coe_puncturedChart h x.2
  rw [e]
  exact h.chart.1.isEmbedding.comp .subtypeVal

/-- The projection of a corner arc, read in the chart. -/
theorem exists_arcPath_eq (h : IsCornerChart S p χ) (ε ε' : ℤˣ) :
    ∃ (x y : puncturedHalfPlane) (γ : Path x y),
      (∀ t, arcPath (h.cornerArc ε ε').toTangle (0 : Fin 1) t = puncturedChart h (γ t)) ∧
        x.1 = bpt (-(1 / 2)) ∧ y.1 = bpt (1 / 2) := by
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (cornerBand t).proj.1 ≠ 0 ∧
      (((h.cornerArc ε ε').arc (0 : Fin 1) t).proj.1 : S.carrier) = χ (cornerBand t).proj.1 := by
    have e : (((h.cornerArc ε ε').arc (0 : Fin 1) t).proj.1 : S.carrier) =
        χ (cornerBand t).proj.1 := by
      show χ (cornerBand (projIcc 0 1 zero_le_one t)).proj.1 = _
      rw [projIcc_of_mem _ ht]
    refine ⟨fun h0 => ((h.cornerArc ε ε').arc (0 : Fin 1) t).proj.1.2 ?_, e⟩
    rw [e, h0, cornerChart_zero h]
    exact h.mem
  have hc : Continuous fun t : I => (cornerBand t).proj.1 :=
    (contMDiff_shadow.comp_contMDiffOn
      (isTangleBand_cornerBand.smooth 0)).continuousOn.comp_continuous continuous_subtype_val
        Subtype.prop
  refine ⟨_, _, ⟨⟨fun t => ⟨_, (hv t t.2).1⟩, hc.subtype_mk _⟩, rfl, rfl⟩, fun t =>
    Subtype.ext ((hv t t.2).2.trans (coe_puncturedChart h (hv t t.2).1).symm), ?_, ?_⟩
  all_goals
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [cornerBand, verticalPoint, bpt, halfPlanePoint, neg_div]

/-- The points of the arc of parabola at depth `c`. -/
theorem curve_nonneg_and_ne_zero {c : ℝ} (hc : 0 < c) (t : I) :
    0 ≤ CornerDepth.curve c t 0 ∧ CornerDepth.curve c t ≠ 0 := by
  rw [CornerDepth.curve_apply_zero]
  refine ⟨mul_nonneg hc.le (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)), fun e => ?_⟩
  have h0 := CornerDepth.curve_apply_zero c t
  have h1 := CornerDepth.curve_apply_one c t
  rw [e] at h0 h1
  have h1' := (mul_eq_zero.1 h1.symm).resolve_left hc.ne'
  have h0' := (mul_eq_zero.1 h0.symm).resolve_left hc.ne'
  nlinarith

/-- The arc of parabola around the origin of the half-plane at depth `c`, as a path. -/
def curvePath {c : ℝ} (hc : 0 < c) :
    Path (⟨bpt (-c), bpt_ne_zero (neg_ne_zero.2 hc.ne')⟩ : puncturedHalfPlane)
      ⟨bpt c, bpt_ne_zero hc.ne'⟩ where
  toFun t := ⟨⟨CornerDepth.curve c t, (curve_nonneg_and_ne_zero hc t).1⟩, fun h =>
    (curve_nonneg_and_ne_zero hc t).2 (congrArg Subtype.val h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold CornerDepth.curve Surface.bezierArc
    fun_prop
  source' := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    · simp [CornerDepth.curve_apply_zero, bpt]
    · simp [CornerDepth.curve_apply_one, bpt]
  target' := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    · simp [CornerDepth.curve_apply_zero, bpt]
    · simp [CornerDepth.curve_apply_one, bpt]
      norm_num

/-- At depth `1` this is the standard curve. -/
theorem coe_curvePath_one (t : I) : (curvePath one_pos t).1 = arch (fun t => 2 * t - 1) t := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · have h0 : 0 ≤ (t * (1 - t) : ℝ) := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    exact (CornerDepth.curve_apply_zero 1 t).trans ((one_mul _).trans (max_eq_left h0).symm)
  · exact (CornerDepth.curve_apply_one 1 t).trans (one_mul _)

/-- A chart at a puncture is continuous away from the origin. -/
theorem continuous_chart {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ) : Continuous fun x : puncturedHalfPlane => ψ x :=
  hψ.continuousOn.domRestrict

/-- The corner arc of a chart is trivial exactly when the standard curve around the puncture can be
moved into the boundary. -/
theorem isTrivialArc_cornerArc_iff (h : IsCornerChart S p χ) (ε ε' : ℤˣ) :
    (h.cornerArc ε ε').toTangle.IsTrivialArc (0 : Fin 1) ↔
      MovesInto ((𝓡∂ 2).boundary S.punctured)
        ((curvePath one_pos).map (continuous_chart (contMDiffOn_puncturedChart h))) := by
  have hB (x : puncturedHalfPlane) (hx : x.1.1 0 = 0) :
      puncturedChart h x ∈ (𝓡∂ 2).boundary S.punctured :=
    (puncturedChart_mem_boundary_iff h x.2).2 hx
  rw [isTrivialArc_iff_movesInto (otherShadow_cornerArc h ε ε')]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, γ, hγ, rfl, rfl⟩ := exists_arcPath_eq h ε ε'
  have hγ' (t : I) : arcPath (h.cornerArc ε ε').toTangle (0 : Fin 1) t =
      γ.map (continuous_chart (contMDiffOn_puncturedChart h)) t := hγ t
  constructor
  · intro h'
    refine (h'.congr hγ').of_corner _ hB ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [bpt]
  · intro h'
    refine (h'.of_corner _ hB (γ := γ) ?_ ?_ ?_ ?_ ?_ ?_).congr fun t => (hγ' t).symm
    all_goals simp [bpt]

/-- **Every chart at a puncture decides whether the arcs around it are trivial.** -/
theorem movesInto_of_puncturedChart (h : IsCornerChart S p χ)
    {ψ : EuclideanHalfSpace 2 → S.punctured} (hψ : IsOrientedCorner (puncturedOrientation S) ψ)
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p))
    (hm : MovesInto ((𝓡∂ 2).boundary S.punctured)
      ((curvePath one_pos).map (continuous_chart (contMDiffOn_puncturedChart h)))) :
    MovesInto ((𝓡∂ 2).boundary S.punctured)
      ((curvePath one_pos).map (continuous_chart hψ.1)) := by
  obtain ⟨δ, hδ, hG⟩ := exists_pos_forall_eq_puncturedChart h hψ hp
  have hc : 0 < δ / 2 := half_pos hδ
  have hw (t : I) : ‖(curvePath hc t).1.1‖ < δ :=
    (CornerDepth.norm_curve_le hc t.2).trans_lt (half_lt_self hδ)
  choose y hy hyψ hys using fun t : I => hG _ (curvePath hc t).2 (hw t)
  have hyc : Continuous fun t : I => (⟨y t, (hy t).1⟩ : puncturedHalfPlane) := by
    rw [(isEmbedding_puncturedChart h).continuous_iff]
    exact ((continuous_chart hψ.1).comp (curvePath hc).continuous).congr fun t => (hyψ t).symm
  let γ : Path (⟨y 0, (hy 0).1⟩ : puncturedHalfPlane) ⟨y 1, (hy 1).1⟩ := ⟨⟨_, hyc⟩, rfl, rfl⟩
  have hB (x : puncturedHalfPlane) (hx : x.1.1 0 = 0) :
      puncturedChart h x ∈ (𝓡∂ 2).boundary S.punctured :=
    (puncturedChart_mem_boundary_iff h x.2).2 hx
  have hB' (x : puncturedHalfPlane) (hx : x.1.1 0 = 0) : ψ x ∈ (𝓡∂ 2).boundary S.punctured :=
    (hψ.2.2.2.1 _ x.2).2 hx
  have hy0 (t : I) (ht : (curvePath hc t).1.1 0 = 0) : (y t).1 0 = 0 := by
    rw [← puncturedChart_mem_boundary_iff h (hy t).1, hyψ]
    exact hB' _ ht
  have e0 : curvePath hc 0 = _ := (curvePath hc).source
  have e1 : curvePath hc 1 = _ := (curvePath hc).target
  have b0 : (curvePath hc 0).1.1 0 = 0 := by rw [e0]; exact bpt_val_zero _
  have b1 : (curvePath hc 1).1.1 0 = 0 := by rw [e1]; exact bpt_val_zero _
  have h0 := hys 0 b0
  have h1 := hys 1 b1
  rw [e0, bpt_val_one] at h0
  rw [e1, bpt_val_one] at h1
  have h0' : (y 0).1 1 < 0 := (neg_iff_neg_of_mul_pos h0).1 (neg_neg_of_pos hc)
  have h1' : 0 < (y 1).1 1 := (pos_iff_pos_of_mul_pos h1).1 hc
  have hγ : MovesInto ((𝓡∂ 2).boundary S.punctured)
      (γ.map (continuous_chart (contMDiffOn_puncturedChart h))) := by
    refine hm.of_corner _ hB (hy0 0 b0) (hy0 1 b1) (bpt_val_zero _) (bpt_val_zero _) ?_ ?_
    · rw [bpt_val_one]
      linarith
    · rw [bpt_val_one]
      linarith
  refine (hγ.congr (γ' := (curvePath hc).map (continuous_chart hψ.1)) hyψ).of_corner _ hB'
    (bpt_val_zero _) (bpt_val_zero _) (bpt_val_zero _) (bpt_val_zero _) ?_ ?_
  · rw [bpt_val_one, bpt_val_one]
    linarith
  · rw [bpt_val_one, bpt_val_one]
    linarith

/-- A marked surface which is punctured bordered in the sense of the proofs is so officially. -/
theorem isPuncturedBordered (hS : S.IsPuncturedBordered) :
    Surface.IsPuncturedBordered (puncturedOrientation S) :=
  ⟨S.carrier, _, _, S.isManifold, .ofOther S.orientation, S.marked, S.punctured,
    Diffeomorph.refl _ _ _, inferInstance, inferInstance, S.marked.finite_toSet, hS.1,
    fun y hy => (hS.2 y hy).imp fun _ h => ⟨h.2, h.1⟩, rfl, preserves_val⟩

/-- On a punctured bordered surface no standard curve around a boundary puncture can be moved into
the boundary. -/
theorem not_movesInto_curvePath (hS : S.IsPuncturedBordered)
    {ψ : EuclideanHalfSpace 2 → S.punctured} (hψ : IsOrientedCorner (puncturedOrientation S) ψ) :
    ¬ MovesInto ((𝓡∂ 2).boundary S.punctured)
      ((curvePath one_pos).map (continuous_chart hψ.1)) := by
  have := MullerBigon.secondCountableTopology_halfPlane
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  refine not_movesInto_of_isOrientedCorner (isPuncturedBordered hS) (fun x hx => ?_) hψ
    fun t => congrArg ψ (coe_curvePath_one t)
  obtain ⟨q, hq, h⟩ := hS.2 x (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)
  exact Export.not_isCompact_edge (puncturedOrientation S) hx ⟨q, h, fun h => h hq⟩

/-- A chart at a marked boundary point is an official chart at a boundary puncture exactly when its
corner arc is not trivial. -/
theorem isOrientedCorner_puncturedChart_iff (hS : S.IsPuncturedBordered) (h : IsCornerChart S p χ)
    (ε ε' : ℤˣ) : IsOrientedCorner (puncturedOrientation S) (puncturedChart h) ↔
      ¬ (h.cornerArc ε ε').toTangle.IsTrivialArc (0 : Fin 1) := by
  rw [isTrivialArc_cornerArc_iff]
  refine ⟨fun hψ => not_movesInto_curvePath hS hψ, fun hm => ?_⟩
  have hb {s : ℝ} (hs : s ≠ 0) : puncturedChart h (bpt s) ∈ (𝓡∂ 2).boundary S.punctured :=
    (puncturedChart_mem_boundary_iff h (bpt_ne_zero hs)).2 (bpt_val_zero s)
  exact Checks.isOrientedCorner_of_not_homotopic (contMDiffOn_puncturedChart h)
    (fun _ => preservesAt_puncturedChart h) (isClosedEmbedding_puncturedChart h)
    (fun _ => puncturedChart_mem_boundary_iff h) (hb (neg_ne_zero.2 one_ne_zero)) (hb one_ne_zero) _
    (range_eq_image_cornerCurve fun t => congrArg (puncturedChart h) (coe_curvePath_one t)) hm

/-- **The corner arc of a chart.**  Let the stated tangle `T` represent the corner arc of a chart at
a marked point.  Then `T` is an official corner arc of this chart, with the same states, exactly
when the arc is not trivial. -/
theorem isCornerArc_puncturedChart_iff (hS : S.IsPuncturedBordered) (h : IsCornerChart S p χ)
    {ε ε' : ℤˣ} {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hT : Represents (h.cornerArc ε ε') T) :
    StatedSkein.IsCornerArc (puncturedOrientation S) (puncturedChart h) ε ε' T ↔
      ¬ (h.cornerArc ε ε').toTangle.IsTrivialArc (0 : Fin 1) := by
  rw [← isOrientedCorner_puncturedChart_iff hS h ε ε']
  exact ⟨fun hc => hc.1, fun hψ => (isCornerArc_iff_class hψ).2 (Quot.sound
    (((represents_cornerArc h ε ε').isIsotopic_iff S.puncturedOrientation hT).1 (.refl _)))⟩

/-- An official boundary puncture is a marked boundary point. -/
theorem exists_tendsto_marked_boundary {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsOrientedCorner (puncturedOrientation S) ψ) : ∃ p ∈ S.marked, p ∈ S.boundary ∧
      Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
  have hm : (range (Subtype.val : S.punctured → S.carrier))ᶜ = S.marked := by
    rw [Subtype.range_coe]
    exact compl_compl _
  have hb : Subtype.val '' (𝓡∂ 2).boundary S.punctured ⊆ S.boundary := by
    rintro _ ⟨x, hx, rfl⟩
    exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hx
  obtain ⟨p, hp, hpc, h⟩ := hψ.exists_tendsto_marked (i := Subtype.val) .subtypeVal
    (hm ▸ S.marked.finite_toSet)
  exact ⟨p, hm.le hp,
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).closure_subset_iff.2 hb hpc, h⟩

/-- **Corner arcs.**  On a punctured bordered surface let the stated tangle `T` represent `α`.  Then
`α` is isotopic to a corner arc of the proofs which is not trivial exactly when `T` is an official
corner arc with the same states at the same puncture. -/
theorem exists_isCornerArc_iff (hS : S.IsPuncturedBordered)
    {α : Canon.Skein.StatedTangle S.punctured} {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (h : Represents α T) (p : S.carrier) (ε ε' : ℤˣ) :
    (∃ β, IsCornerArc S p ε ε' β ∧ (∀ i, ¬ β.toTangle.IsTrivialArc i) ∧ β.IsIsotopic α) ↔
      ∃ ψ, StatedSkein.IsCornerArc (puncturedOrientation S) ψ ε ε' T ∧
        Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
  constructor
  · rintro ⟨β, hβ, hn, hi⟩
    obtain ⟨χ, hχ, hiso⟩ := hβ.exists_isIsotopic_cornerArc
    obtain ⟨hl, ha⟩ := hβ.numLoops_eq_zero_and_numArcs_eq_one
    refine ⟨puncturedChart hχ, (isCornerArc_puncturedChart_iff hS hχ
      (h.of_isotopic ((hiso.symm _ _).trans _ _ _ hi) (.refl _))).2 fun ht => ?_, ?_⟩
    · refine hn ⟨0, by omega⟩ (IsTrivialArc.of_areHomotopicArcs ht
        (hβ.areHomotopicArcs (hχ.isCornerArc ε ε') _ (0 : Fin 1))
        (eq_empty_of_forall_notMem fun z hz => ?_) (otherShadow_cornerArc hχ ε ε'))
      rcases hz with ⟨j, -⟩ | ⟨j, hj, -⟩
      exacts [absurd j.2 (by omega), hj (Fin.ext (by have := j.2; omega))]
    · have hc : Tendsto χ (𝓝[≠] 0) (𝓝 (χ 0)) :=
        (hχ.chart.1.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      rw [cornerChart_zero hχ] at hc
      exact hc.congr' (eventually_nhdsWithin_of_forall fun x hx => (coe_puncturedChart hχ hx).symm)
  · rintro ⟨ψ, hT, hp⟩
    obtain ⟨q, hq, hqb, hq'⟩ := exists_tendsto_marked_boundary hT.1
    have := tendsto_bpt.neBot
    obtain rfl := tendsto_nhds_unique hp hq'
    obtain ⟨χ, hχ⟩ := exists_isCornerChart hq hqb
    refine ⟨hχ.cornerArc ε ε', hχ.isCornerArc ε ε', fun i hi => ?_, ?_⟩
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact not_movesInto_curvePath hS hT.1 (movesInto_of_puncturedChart hχ hT.1 hp
        ((isTrivialArc_cornerArc_iff hχ ε ε').1 hi))
    · exact ((represents_cornerArc hχ ε ε').isIsotopic_iff S.puncturedOrientation h).2
        (KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact
          ((class_arcTangle_eq hχ hT.1 hp ε ε').symm.trans ((isCornerArc_iff_class hT.1).1 hT))))

/-- **Bad arcs.**  On a punctured bordered surface let the stated tangle `T` represent `α`.  Then
`α` is isotopic to a bad arc of the proofs exactly when `T` is an official bad arc. -/
theorem exists_isBadArc_iff (hS : S.IsPuncturedBordered)
    {α : Canon.Skein.StatedTangle S.punctured} {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (h : Represents α T) :
    (∃ β, IsBadArc S β ∧ β.IsIsotopic α) ↔
      StatedTangle.IsBadArc (puncturedOrientation S) T := by
  constructor
  · rintro ⟨β, ⟨⟨p, hp⟩, hn⟩, hi⟩
    obtain ⟨ψ, ⟨hψ, f, T₀, hf, h1, h2, hq⟩, -⟩ :=
      (exists_isCornerArc_iff hS h p (-1) 1).1 ⟨β, hp, hn, hi⟩
    exact ⟨T₀, ⟨ψ, f, hψ, hf, h1, h2⟩, hq⟩
  · rintro ⟨T₀, ⟨ψ, f, hψ, hf, h1, h2⟩, hq⟩
    obtain ⟨p, -, -, hp⟩ := exists_tendsto_marked_boundary hψ
    obtain ⟨β, hβ, hn, hi⟩ := (exists_isCornerArc_iff hS h p (-1) 1).2
      ⟨ψ, ⟨hψ, f, T₀, hf, h1, h2, hq⟩, hp⟩
    exact ⟨β, ⟨⟨p, hβ⟩, hn⟩, hi⟩

end Published2.Links.StatedTangle
