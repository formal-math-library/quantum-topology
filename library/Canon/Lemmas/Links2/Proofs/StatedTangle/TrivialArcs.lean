/-
Trivial arcs at the boundary: framed curves and bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.HalfPlaneCharts
import Canon.Lemmas.Links2.Proofs.StatedTangle.ReturnArc
import Canon.Lemmas.Links2.Proofs.StatedTangle.TrivialLoops
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Published2.StatedSkein.Pictures

/-!
# Trivial arcs at the boundary

A stated tangle of framed curves with a trivial arc at the boundary is represented by bands with a
trivial arc, and the other way round.

## Main definitions and results

* `Published2.Links.StatedTangle.arcRoom`: the room of a trivial arc.
* `Published2.Links.StatedTangle.exists_isTrivialArcUnion`,
  `Published2.Links.StatedTangle.exists_isCapExtension`: the two relations agree.
* `Published2.Links.StatedTangle.isCapExtension_iff`: the same up to isotopy.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanHalfSpace 2 → F} {h : ℝ → ℝ}

/-- The room of the trivial arc given by the chart `ψ` and the change of heights `h`: the half-ball
of the chart, and the boundary component of the chart at the heights of the arc. -/
def arcRoom (ψ : EuclideanHalfSpace 2 → F) (h : ℝ → ℝ) : Set (F × ℝ) :=
  Prod.map ψ h '' standardHalfBall ∪
    connectedComponentIn ((𝓡∂ 2).boundary F) (ψ 0) ×ˢ Icc (h (-1 / 4)) (h (5 / 4))

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- The room of a trivial arc is closed. -/
theorem isClosed_arcRoom [T2Space F] (hψ : Continuous ψ) (hh : Continuous h) :
    IsClosed (arcRoom ψ h) :=
  ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
    (hψ.prodMap hh)).isClosed.union ((Surface.HalfPlanes.isClosed_connectedComponentIn
      (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) _).prod isClosed_Icc)

/-- The boundary points of a chart lie on one boundary component. -/
theorem connectedComponentIn_halfDisc (hψ : IsOrientedHalfDisc o ψ) {x : EuclideanHalfSpace 2}
    (hx : ψ x ∈ (𝓡∂ 2).boundary F) : connectedComponentIn ((𝓡∂ 2).boundary F) (ψ x) =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ 0) := by
  have hb : ψ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ⊆ (𝓡∂ 2).boundary F := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hψ.2.2.2 y).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff y).1 hy)
  refine (connectedComponentIn_eq ((isPreconnected_boundary_halfPlane.image _
    hψ.1.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _
      ((Manifold.mem_boundary_euclideanHalfSpace_iff 0).2 rfl)) hb (mem_image_of_mem _ ?_))).symm
  exact (Manifold.mem_boundary_euclideanHalfSpace_iff x).2 ((hψ.2.2.2 x).1 hx)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A set misses the room of a trivial arc when it misses the half-ball and has no boundary point
between the two ends of the arc. -/
theorem disjoint_arcRoom_iff (hh : IsHeightChange h) {B : Set (F × ℝ)} :
    Disjoint B (arcRoom ψ h) ↔ Disjoint (Prod.map ψ h '' standardHalfBall) B ∧
      NoEndBetween (𝓡∂ 2) B (ψ 0) (Prod.map ψ h '' lowerEnd) (Prod.map ψ h '' upperEnd) := by
  have hm := (strictMono_of_deriv_pos hh.2).monotone
  rw [arcRoom, disjoint_union_right, disjoint_comm]
  refine and_congr_right fun _ => ⟨?_, fun hno => disjoint_left.2 fun p hp ⟨hpc, hph⟩ => ?_⟩
  · rintro hd p hp hpb hpc _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hpuv
    refine disjoint_left.1 hd hp ⟨hpc ▸ mem_connectedComponentIn hpb, ?_, ?_⟩
    · exact (hm (by linarith [(abs_le.1 hu.2.2).1])).trans hpuv.1
    · exact hpuv.2.trans (hm (by linarith [(abs_le.1 hv.2.2).2]))
  · exact hno p hp (connectedComponentIn_subset _ _ hpc) (connectedComponentIn_eq hpc).symm _
      (mem_image_of_mem (Prod.map ψ h) (show (HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ)) ∈ lowerEnd from
        ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1, by norm_num [abs_le]⟩))
      _ (mem_image_of_mem (Prod.map ψ h) (show (HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ)) ∈ upperEnd
        from ⟨HalfPlaneBoundary.bpt_val_zero (-1), HalfPlaneBoundary.bpt_val_one (-1),
          by norm_num [abs_le]⟩)) hph

/-- A boundary point at the height of an end of a trivial arc on the same boundary component lies in
the room of the arc. -/
theorem mem_arcRoom_of_end (hψ : IsOrientedHalfDisc o ψ) (hh : IsHeightChange h) {p q : F × ℝ}
    (hq : q ∈ Prod.map ψ h '' returnArc) (hqb : q.1 ∈ (𝓡∂ 2).boundary F)
    (hpb : p.1 ∈ (𝓡∂ 2).boundary F) (hpq : connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary F) q.1) (he : p.2 = q.2) : p ∈ arcRoom ψ h := by
  have hm := (strictMono_of_deriv_pos hh.2).monotone
  obtain ⟨⟨x, s⟩, hx, rfl⟩ := hq
  have hs := (abs_le_of_mem_returnArc hx).2
  refine .inr ⟨?_, ?_⟩
  · rw [← connectedComponentIn_halfDisc hψ hqb]
    exact hpq ▸ mem_connectedComponentIn hpb
  · rw [he]
    exact ⟨hm hs.1, hm hs.2⟩

variable {β : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F} {c r : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The trivial arc lies in its room. -/
theorem image_returnArc_subset_arcRoom : Prod.map ψ h '' returnArc ⊆ arcRoom ψ h :=
  (image_mono returnArc_subset_standardHalfBall).trans subset_union_left

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The states of the ends of a tangle with a trivial arc. -/
theorem union_bandEnds_returnBand (e : ℤˣ → Set (F × ℝ)) (μ ν : ℤˣ) :
    (fun l => e l ∪ bandEnds (fun _ : Fin 1 => returnBand ψ h) (fun _ b => bif b then ν else μ) l) =
      addEnds e (Prod.map ψ h '' upperEnd) (Prod.map ψ h '' lowerEnd) μ ν := by
  rw [bandEnds_returnBand]
  exact funext fun l => by simp only [addEnds, empty_union, union_assoc]

/-- A trivial arc may be added to a tangle which misses its room. -/
theorem exists_union_returnArc (hψ : IsOrientedHalfDisc o ψ) (hh : IsHeightChange h)
    (hd : Disjoint T.1.1 (arcRoom ψ h)) (μ ν : ℤˣ) : ∃ T' : StatedSurfaceTangle (𝓡∂ 2) F,
      T'.1 = (T.1.1 ∪ Prod.map ψ h '' returnArc,
        addEnds T.1.2 (Prod.map ψ h '' upperEnd) (Prod.map ψ h '' lowerEnd) μ ν) := by
  obtain ⟨n, m, b, a, σ, hp, hB, he⟩ := T.2
  rw [hB] at hd
  refine ⟨StatedTangle.ofParam (TangleStack.isTangleParam_append_of_ends hp
    (isTangleParam_returnBand hψ hh) ?_ fun p hp q hq hpb hqb hpq hpq' => ?_)
      (Fin.append σ fun _ b => bif b then ν else μ), ?_⟩
  · rw [bandSystemSet_returnBand]
    exact hd.mono_right image_returnArc_subset_arcRoom
  · rw [bandSystemSet_returnBand] at hq
    exact disjoint_left.1 hd hp (mem_arcRoom_of_end hψ hh hq
      (TangleStack.mem_boundary_prod_real_iff.1 hqb) (TangleStack.mem_boundary_prod_real_iff.1 hpb)
      hpq hpq')
  · rw [StatedTangle.ofParam_val, TangleStack.bandSystemSet_append, bandSystemSet_returnBand, hB,
      ← union_bandEnds_returnBand, he]
    exact Prod.ext rfl (funext fun l => TangleStack.bandEnds_append _ _ _ _ l)

/-- Framed curves lie in the bands along them. -/
theorem IsBandsOf.image_subset (hβ : IsBandsOf β T) : β.image ⊆ T.1.1 := by
  obtain ⟨b, a, -, hT, hl, ha⟩ := hβ
  rw [hT]
  rintro _ ⟨x, hx | hx, rfl⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact .inl ⟨i, t, 0, by simp, (hl i t).1.symm⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, zero_le_one⟩, (ha j t ht).1.symm⟩)

variable {o : ManifoldOrientation (𝓡∂ 2) F}

/-- A free column contains the rooms of trivial arcs. -/
theorem disjoint_arcRoom_of_isFreeColumn (hf : IsFreeColumn o ψ c r β) (hh : IsHeightChange h)
    (h0 : c - r < h (-3)) (h1 : h 3 < c + r) : Disjoint β.image (arcRoom ψ h) := by
  have hm := strictMono_of_deriv_pos hh.2
  have hz {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) : h s ∈ Ioo (c - r) (c + r) :=
    ⟨h0.trans_le (hm.monotone hs.1), (hm.monotone hs.2).trans_lt h1⟩
  refine disjoint_left.2 fun p hp hp' => ?_
  rcases hp' with ⟨⟨x, s⟩, hx, rfl⟩ | ⟨hpc, hph⟩
  · exact hf.free x _ (hz hx.2) hp
  · obtain ⟨k, hk, rfl⟩ := hp
    refine hf.gap k hk ?_ ⟨(hz (by norm_num)).1.trans_le hph.1, hph.2.trans_lt (hz (by norm_num)).2⟩
    rwa [halfPlanePoint_zero]

/-- The room of a trivial arc contains a free column. -/
theorem isFreeColumn_of_disjoint_arcRoom
    (hψ : IsOrientedHalfDisc (Manifold.Orientation.ofOther o) ψ) (hh : IsHeightChange h)
    (h0 : 0 ≤ h (-1 / 4)) (h1 : h (5 / 4) ≤ 1) (hβ : Disjoint β.image (arcRoom ψ h)) :
    IsFreeColumn o (ψ ∘ halfDiscCompress) ((h (5 / 4) + h (-1 / 4)) / 2)
      ((h (5 / 4) - h (-1 / 4)) / 2) β := by
  have hm := strictMono_of_deriv_pos hh.2
  have hlt : h (-1 / 4) < h (5 / 4) := hm (by norm_num)
  refine ⟨isPositiveHalfPlaneChart_comp_halfDiscCompress hψ, by linarith, by linarith, by linarith,
    fun p z hz hp => ?_, fun k hk hc hz => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4)
      hh.1.continuous.continuousOn (show z ∈ Icc (h (-1 / 4)) (h (5 / 4)) from
        ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact disjoint_left.1 hβ hp (.inl ⟨(halfDiscCompress p, s),
      ⟨halfDiscCompress_mem_standardHalfDisc p, by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)
  · have e : (ψ ∘ halfDiscCompress) (halfPlanePoint 0) = ψ 0 := by
      rw [halfPlanePoint_zero, comp_apply,
        halfDiscCompress_of_abs_le fun i => (abs_zero (α := ℝ)).trans_le two_pos.le]
    rw [e] at hc
    exact disjoint_left.1 hβ (mem_image_of_mem _ hk) (.inr ⟨hc, by
      show h (-1 / 4) ≤ k.height
      linarith [hz.1], by
      show k.height ≤ h (5 / 4)
      linarith [hz.2]⟩)

/-- **A small arc at the boundary is a half circle in a free column.** -/
theorem exists_isFreeColumn_of_isCapExtension [T2Space F] {α : Canon.Skein.StatedTangle F}
    {ε ε' : ℤˣ} (h : IsCapExtension o ε ε' β α) : ∃ φ c r, ∃ hf : IsFreeColumn o φ c r β,
      α.IsIsotopic (hf.insert (capStated ε ε')) := by
  obtain ⟨ψ, c, r, hψ, hk, hgap, hα⟩ := h
  have hf : IsFreeColumn o (ψ ∘ shrinkHalf) c r β := by
    refine ⟨hψ.comp isPositiveHalfPlaneChart_shrinkHalf, hk.1, hk.2.1, hk.2.2.1,
      fun p z hz hp => disjoint_left.1 hk.2.2.2 hp ?_, ?_⟩
    · set v := (shrinkHalf p).1
      have hv : ‖v‖ ^ 2 < 1 := by
        rw [show v = shrinkPlane p.1 from rfl, norm_sq_shrinkPlane, div_lt_one (by positivity)]
        linarith [sq_nonneg ‖p.1‖]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hv
      have hz' : |(z - c) / r| < 1 := by
        rw [abs_div, abs_of_pos hk.1, div_lt_one hk.1, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine ⟨modelPoint (v 0) (v 1) ((z - c) / r), ⟨(shrinkHalf p).2, modelPoint_mem_modelBox.2
        ⟨(sq_lt_one_iff_abs_lt_one _).1 (by nlinarith),
          (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith), hz'⟩⟩, Prod.ext (congrArg ψ ?_) ?_⟩
      · refine Subtype.ext ((val_halfPlanePoint (by exact (shrinkHalf p).2)).trans ?_)
        ext i
        fin_cases i <;> rfl
      · show c + r * ((z - c) / r) = z
        rw [mul_div_cancel₀ _ hk.1.ne']
        ring
    · rwa [comp_apply, show shrinkHalf (halfPlanePoint 0) = halfPlanePoint 0 by
        rw [halfPlanePoint_zero]
        exact Subtype.ext (smul_zero _)]
  have hfix : ∀ p ∈ capModel ∩ halfBox, column ((ψ ∘ shrinkHalf) ∘ halfPlanePoint) c r p =
      column (ψ ∘ halfPlanePoint) c r p := by
    rintro p ⟨⟨hp, -⟩, h0, -⟩
    refine Prod.ext (congrArg ψ (Subtype.ext ?_)) rfl
    show √(2 / (1 + 4 * ‖(halfPlanePoint p).1‖ ^ 2)) • (halfPlanePoint p).1 = (halfPlanePoint p).1
    rw [val_halfPlanePoint h0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp]
    norm_num
  have hh := hf.agreesInColumn_insert (cap_agrees ε ε')
  rw [show 2 * r * (1 / 2) + (c - r) = c by ring, show 2 * r * (1 / 2) = r by ring, image_empty,
    image_empty, union_empty, union_empty, ← comp_assoc, comp_id] at hh
  refine ⟨_, c, r, hf, StatedTangle.isIsotopic_of_statedEnds_eq (hα.1.trans (.trans ?_ hh.1.symm))
    (hα.2.trans (.trans ?_ hh.2.symm))⟩
  · exact congrArg _ (image_congr fun p hp =>
      Canon.Skein.framedPoint_ext (hfix p hp).symm rfl)
  · refine congrArg _ (image_congr fun q hq => Prod.ext (hfix q.1 ?_).symm rfl)
    rw [StatedCharacter.capModel_inter_halfBox]
    rcases hq with rfl | rfl
    exacts [⟨0, left_mem_Icc.2 zero_le_one, StatedCharacter.capArc_ends.1⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, StatedCharacter.capArc_ends.2⟩]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The compression of the half-plane does not change the pictures over a smaller half-disc. -/
theorem image_comp_halfDiscCompress {s : Set (EuclideanHalfSpace 2 × ℝ)}
    (hs : ∀ p ∈ s, ∀ k, |p.1.val k| ≤ 2) :
    Prod.map (ψ ∘ halfDiscCompress) h '' s = Prod.map ψ h '' s :=
  image_congr fun p hp => Prod.ext (congrArg ψ (halfDiscCompress_of_abs_le (hs p hp))) rfl

variable [T2Space F] (o)

/-- **A trivial arc of framed curves is a trivial arc of bands.** -/
theorem exists_isTrivialArcUnion {ε ε' : ℤˣ} {β α : Canon.Skein.StatedTangle F}
    (h : IsCapExtension o ε ε' β α) : ∃ T T' : StatedSurfaceTangle (𝓡∂ 2) F,
      Represents β T ∧ Represents α T' ∧
      StatedTangle.IsTrivialArcUnion (Manifold.Orientation.ofOther o) ε ε' T T' := by
  obtain ⟨φ, c, r, hf, hα⟩ := exists_isFreeColumn_of_isCapExtension h
  have hr := hf.pos
  have hφ : IsOrientedHalfDisc (Manifold.Orientation.ofOther o) φ :=
    Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hf.chart
  have hh : IsHeightChange fun t => c + r / 6 * t := ⟨by fun_prop, fun t => by
    rw [(((hasDerivAt_id' t).const_mul (r / 6)).const_add c).deriv]
    positivity⟩
  obtain ⟨T, hT, hTK⟩ := exists_isBandsOf_off o β (isClosed_arcRoom hφ.1.continuous hh.1.continuous)
    (disjoint_arcRoom_of_isFreeColumn hf hh (by linarith) (by linarith))
  obtain ⟨hd, hno⟩ := (disjoint_arcRoom_iff hh).1 hTK
  obtain ⟨T', hT'⟩ := exists_union_returnArc hφ hh hTK ε ε'
  exact ⟨T, T', hT.represents, (represents_insert_capStated hf hφ hh (by linarith) (by linarith) hT
    (hTK.mono_right image_returnArc_subset_arcRoom) hT').of_isotopic hα (.refl _), φ, _, hφ, hh, hd,
      hno, congrArg Prod.fst hT', congrArg Prod.snd hT'⟩

/-- **A trivial arc of bands is a trivial arc of framed curves.** -/
theorem exists_isCapExtension {ε ε' : ℤˣ} {T T' : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : StatedTangle.IsTrivialArcUnion (Manifold.Orientation.ofOther o) ε ε' T T') :
    ∃ β α : Canon.Skein.StatedTangle F, Represents β T ∧ Represents α T' ∧
      IsCapExtension o ε ε' β α := by
  -- the heights between `0` and `1`
  obtain ⟨T₁, i₁, hT₁⟩ := exists_isotopicB_squash T
  obtain ⟨T₁', i₁', hT₁'⟩ := exists_isotopicB_squash T'
  obtain ⟨ψ, g, hψ, hg, hd, hno, hB, hE⟩ := StatedStack.isTrivialArcUnion_push_union (P := T₁)
    (P' := T₁') (W := ∅) (w := fun _ => ∅) h (contDiff_sigmoid.of_le le_top) (fun t => by
      rw [(Real.hasDerivAt_sigmoid t).deriv]
      exact squashSpeed_pos t) (fun _ hp => hp.elim) (by
        simp only [union_empty]
        exact hT₁) (by
        simp only [union_empty]
        exact hT₁')
  have hheight {s : ℝ} {x : EuclideanHalfSpace 2} (hx : (x, s) ∈ returnArc) :
      g s ∈ Icc (0 : ℝ) 1 := by
    have hm : (ψ x, g s) ∈ T₁'.1.1 := hB ▸ .inr ⟨_, hx, rfl⟩
    rw [hT₁'] at hm
    obtain ⟨p, -, e⟩ := hm
    rw [← (show Real.sigmoid p.2 = g s from congrArg Prod.snd e)]
    exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  -- the tangle runs along framed curves
  obtain ⟨β, T₂, hβ, hT₂, hrel⟩ := exists_isBandsOf_rel
    (isClosed_arcRoom hψ.1.continuous hg.1.continuous) ((disjoint_arcRoom_iff hg).2 ⟨hd, hno⟩) (by
      rw [hT₁]
      rintro _ ⟨p, -, rfl⟩
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
  have i₂ : StatedTangle.IsotopicB T₁ T₂ := by
    have e := (bandSystemSet_fin_zero_right (M := F × ℝ) (fun i : Fin 0 => i.elim0)
      fun j : Fin 0 => j.elim0).trans (bandSet_fin_zero _)
    obtain ⟨W, hW, i⟩ := hrel _ _ (fun j => j.elim0) TangleStack.isTangleParam_empty
      (e.le.trans (empty_subset _)) (fun q hq => (e.le hq).elim) T₁ (by simp [e, bandEnds_fin_zero])
    rwa [show T₂ = W from Subtype.ext (by rw [hW, e]; simp [bandEnds_fin_zero])]
  obtain ⟨T₂', hT₂', i₂'⟩ := hrel (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => returnBand ψ g)
    (fun _ b => bif b then ε' else ε) (isTangleParam_returnBand hψ hg) (by
      rw [bandSystemSet_returnBand]
      exact image_returnArc_subset_arcRoom) (fun q hq hqb p hpb hpq he => by
        rw [bandSystemSet_returnBand] at hq
        exact mem_arcRoom_of_end hψ hg hq hqb hpb hpq he) T₁' (by
      rw [bandSystemSet_returnBand, union_bandEnds_returnBand]
      exact Prod.ext hB hE)
  rw [bandSystemSet_returnBand, union_bandEnds_returnBand] at hT₂'
  have hfree := isFreeColumn_of_disjoint_arcRoom hψ hg
    (hheight (x := HalfPlaneBoundary.bpt 1) (by
      norm_num [HalfPlaneBoundary.bpt_val_zero, HalfPlaneBoundary.bpt_val_one])).1
    (hheight (x := HalfPlaneBoundary.bpt (-1)) (by
      norm_num [HalfPlaneBoundary.bpt_val_zero, HalfPlaneBoundary.bpt_val_one])).2
    (hT₂.mono_left hβ.image_subset)
  have hmono := strictMono_of_deriv_pos hg.2
  have hempty : (hfree.insert (Canon.Skein.StatedTangle.empty _)).IsIsotopic β := by
    refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
    · rw [hfree.support_insert, StatedTangle.support_empty, image_empty, union_empty]
    · rw [hfree.statedEnds_insert, StatedTangle.statedEnds_empty, image_empty, union_empty]
  refine ⟨_, _, hβ.represents.of_isotopic hempty (i₁.trans i₂).symm,
    (represents_insert_capStated hfree (Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart
      hfree.chart) hg ?_ ?_ hβ ?_ ?_).of_isotopic (.refl _) (i₁'.trans i₂').symm,
    hfree.isCapExtension_insert (isCapExtension_capStated ε ε')⟩
  · linarith [hmono (by norm_num : (-1 / 4 : ℝ) < 0)]
  · linarith [hmono (by norm_num : (1 : ℝ) < 5 / 4)]
  · rw [image_comp_halfDiscCompress fun p hp => (abs_le_of_mem_returnArc hp).1]
    exact hT₂.mono_right image_returnArc_subset_arcRoom
  · rw [hT₂', image_comp_halfDiscCompress fun p hp => (abs_le_of_mem_returnArc hp).1,
      image_comp_halfDiscCompress fun p hp k => ?_, image_comp_halfDiscCompress fun p hp k => ?_]
    all_goals fin_cases k <;> simp [hp.1, hp.2.1]

/-- **Trivial arcs of stated tangles.**  Up to isotopy, the stated tangle `α` of framed curves is
`β` with a small arc added at the boundary, with the state `ε` on its higher end and `ε'` on its
lower end, exactly when, in the official sense, the bands which represent `α` are those which
represent `β` with a trivial arc added that has these states. -/
theorem isCapExtension_iff {ε ε' : ℤˣ} {β α : Canon.Skein.StatedTangle F} :
    (∃ β' α', β.IsIsotopic β' ∧ α.IsIsotopic α' ∧ IsCapExtension o ε ε' β' α') ↔
      ∃ T T', Represents β T ∧ Represents α T' ∧
        StatedSkein.IsTrivialArcUnion (Manifold.Orientation.ofOther o) ε ε' T T' := by
  constructor
  · rintro ⟨β', α', hβ, hα, h⟩
    obtain ⟨T, T', hT, hT', h'⟩ := exists_isTrivialArcUnion o h
    exact ⟨T, T', hT.of_isotopic hβ (.refl _), hT'.of_isotopic hα (.refl _), h'⟩
  · rintro ⟨T, T', hT, hT', h⟩
    obtain ⟨β', α', hβ, hα, h'⟩ := exists_isCapExtension o h
    exact ⟨β', α', (hT.isIsotopic_iff o hβ).2 (.refl _), (hT'.isIsotopic_iff o hα).2 (.refl _), h'⟩

end Published2.Links.StatedTangle
