/-
Data with single lanes as diagrams in the content boxes of the vertices.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CapExchange
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.ContentDiagrams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cutting
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateBoxes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Upright

/-!
# The contents of the vertices

Data with single lanes and with upright squares in the lower halves of content boxes are cut at
the boxes over the middle parts of the edges. Next to a vertex each lane is a vertical line of
the content box there, over a point of the row of the vertex. So the cut data are diagrams in the
content boxes, from nothing to the rows of the vertices.

## Main results

* `LatticeConjectures.Skein.ThickGraph.contentBox_line`: lanes in the content boxes.
* `LatticeConjectures.Skein.IsSingleLanes.exists_outerCut`: the cut at the middle of the edges.
* `LatticeConjectures.Skein.exists_contentDiagrams`: the contents of the vertices.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter Function RibbonGraphB
  RibbonDiagramB
open RibbonGraphB.Exists (IsUpright)
open scoped ContDiff Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {G : ThickGraph Γ} {C : Type w}

/-- Near its top and above it, a vertical line of a content box over a point of the row runs
along the middle line of the edge, with the framing across the sheets. -/
theorem ThickGraph.contentBox_line (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
    {W : V → BoxProfile} (hW : ∀ v, (W v).across (1 / 4) = -1 ∧ (W v).across (5 / 8) = 0 ∧
      (W v).across (7 / 8) = 1) {v : V} (k : Fin (ends (G.vertexRow up col v)).length) {e : E}
    {b : Bool} (hd : G.rowDart up col v k = G.endDart e b) {h : ℝ} (hh : 1 ≤ h) :
    (W v).contentBox G v (1 / 2, rowY (G.vertexRow up col v) k, h / 2) =
        G.bandMap e (endLength b ((W v).height h), 0, 0) ∧
      fderiv ℝ ((W v).contentBox G v) (1 / 2, rowY (G.vertexRow up col v) k, h / 2) (1, 0, 0) =
        deriv (W v).depth (1 / 2) •
          fderiv ℝ (G.bandMap e) (endLength b ((W v).height h), 0, 0) (0, 0, 1) := by
  obtain ⟨h1, h2⟩ := G.stateBox_line up col hW hΓ k hd (show (8 / 9 : ℝ) ≤ h by linarith)
  set y := rowY (G.vertexRow up col v) k
  have hsq : heightMap (fun w : ℝ => 2 * w) ((1 / 2 : ℝ), y, h / 2) = (1 / 2, y, h) := by
    simp [heightMap, mul_div_cancel₀]
  have hT : endLength b ((W v).height h) ∈ Ioo (0 : ℝ) 1 := by
    have hlo := (strictMono_of_deriv_pos (W v).deriv_height_pos).monotone hh
    rw [(W v).height_one] at hlo
    obtain ⟨-, hhi⟩ := (W v).height_mem h
    cases b <;> simp only [endLength, cond_true, cond_false] <;> constructor <;> linarith
  have hcore : G.corePoint e (endLength b ((W v).height h)) =
        G.bandMap e (endLength b ((W v).height h), 0, 0) ∧
      G.coreFraming e (endLength b ((W v).height h)) =
        fderiv ℝ (G.bandMap e) (endLength b ((W v).height h), 0, 0) (0, 0, 1) := by
    simp only [ThickGraph.corePoint, ThickGraph.coreFraming, ThickGraph.lanePoint,
      ThickGraph.laneFraming, if_neg (not_le.2 hT.1), if_pos hT.2, and_self]
  refine ⟨by rw [BoxProfile.contentBox, Function.comp_apply, hsq, h1, hcore.1], ?_⟩
  have hc : DifferentiableAt ℝ (fun w : ℝ => 2 * w) (h / 2) := by fun_prop
  rw [BoxProfile.contentBox, fderiv_comp _
    ((contDiffOn_univ.1 ((W v).isPositiveMap_vertexBox G v).contDiffOn).differentiable
      (by simp) _) (hasFDerivAt_heightMap hc).differentiableAt,
    ContinuousLinearMap.comp_apply, fderiv_heightMap hc, hsq, ← hcore.2, ← h2]
  simp [heightLin]

/-- Near the outer end of a content box the lengths along an edge are reached from it. -/
theorem BoxProfile.eventually_exists_endLength (W : BoxProfile) (hW : W.height 2 = 39 / 32)
    (b : Bool) :
    ∀ᶠ T in 𝓝 (endLength b (39 / 32)), ∃ h, 1 ≤ h ∧ endLength b (W.height h) = T := by
  have h3 : (39 / 32 : ℝ) < W.height 3 :=
    hW ▸ strictMono_of_deriv_pos W.deriv_height_pos (by norm_num)
  have hc : Tendsto (fun T => bif b then 1 + 4 * (1 - T) else 1 + 4 * T)
      (𝓝 (endLength b (39 / 32))) (𝓝 (39 / 32)) :=
    Continuous.tendsto' (by cases b <;> simp only [cond_false, cond_true] <;> fun_prop) _ _
      (by cases b <;> norm_num [endLength])
  filter_upwards [hc.eventually (Icc_mem_nhds (show (19 / 16 : ℝ) < 39 / 32 by norm_num) h3)]
    with T hT
  rw [← W.height_one] at hT
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 3 by norm_num)
    W.contDiff_height.continuous.continuousOn hT
  exact ⟨h, hh.1, by cases b <;> simp [endLength, he]⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The part of data off the boxes over the middle parts of the edges is the part off the middle
lines there. -/
theorem outerFigure_eq_offBoxes {ι : Type*} (f : ι ≃ E) {R : BandProfile}
    (h0 : R.across (1 / 2) = 0) (hlo : R.along 0 = 7 / 128) (hhi : R.along 1 = 121 / 128)
    {η : ℝ} (hη : 0 < η) {c : E → C × Bool} {S : Shape C}
    (hstr : ∀ e, IsStraightThrough (R.bandBox G e) (boundary (FreeMonoidalCategory.of (c e))) η
      (shapeFigure S)) :
    outerFigure G S = ({z ∈ (shapeFigure S).1 | ∀ j,
      z.1 ∉ R.bandBox G (f j) '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))},
      (shapeFigure S).2) := by
  refine Prod.ext (Set.ext fun z => and_congr_right fun hz => ?_) rfl
  constructor
  · rintro hout j ⟨p, ⟨hp1, hp2, hp3⟩, hpe⟩
    have hpQ : p ∈ collaredCube η := ⟨hp1, hp2, by linarith [hp3.1], by linarith [hp3.2]⟩
    obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (hstr (f j)).line.subset ⟨hz, p, hpQ, hpe⟩
    obtain rfl := (R.isPositiveMap_bandBox G (f j)).injOn (mem_univ _) (mem_univ _) hpe
    have hmono := strictMono_of_deriv_pos R.deriv_along_pos
    refine hout (f j) ⟨R.along w.1.2.2, ⟨hlo ▸ hmono hp3.1, hhi ▸ hmono hp3.2⟩, ?_⟩
    change _ = R.bandBox G (f j) w.1
    rw [fst_eq_of_mem_column_single hw, BandProfile.bandBox, Function.comp_apply,
      R.coords_middle h0]
  · rintro hout e ⟨t, ht, htz⟩
    obtain ⟨h, hh, hht⟩ := intermediate_value_Ioo zero_le_one
      R.contDiff_along.continuous.continuousOn (show t ∈ Ioo (R.along 0) (R.along 1) by
        rwa [hlo, hhi])
    obtain ⟨j, rfl⟩ := f.surjective e
    refine hout j ⟨(1 / 2, 1 / 2, h), ⟨by norm_num, by norm_num, hh⟩, ?_⟩
    rw [BandProfile.bandBox, Function.comp_apply, R.coords_middle h0, hht]
    exact htz

/-- Single lanes are cut at boxes over the middle parts of the edges. -/
theorem IsSingleLanes.exists_outerCut [Finite E] {c : E → C × Bool} {S : Shape C}
    (h : IsSingleLanes G c S) :
    ∃ (R : BandProfile) (f : Fin (Nat.card E) ≃ E) (P : Shape C), R.across (1 / 2) = 0 ∧
      R.along 0 = 7 / 128 ∧ R.along 1 = 121 / 128 ∧
      IsOuter (fun i => R.bandBox G (f i)) (fun i => boundary (FreeMonoidalCategory.of (c (f i))))
        (fun i => boundary (FreeMonoidalCategory.of (c (f i)))) P ∧
      shapeFigure P = outerFigure G S := by
  obtain ⟨R, hR, hRu⟩ := exists_bandProfile [(0, 7 / 128), (1, 121 / 128)] (by norm_num)
    (by simp; norm_num) (n := 1) (u := fun _ => 0) (Subsingleton.strictAnti _)
    (fun _ => by norm_num)
  have hlo : R.along 0 = 7 / 128 := hR (0, 7 / 128) (by simp)
  have hhi : R.along 1 = 121 / 128 := hR (1, 121 / 128) (by simp)
  have h0 : R.across (1 / 2) = 0 := by simpa [laneY] using hRu 0
  obtain ⟨η, ⟨hη₀, hη₁⟩, hη⟩ : ∃ η : ℝ,
      (3 / 64 < R.along (-η) ∧ R.along (1 + η) < 61 / 64) ∧ 0 < η := by
    have hc := R.contDiff_along.continuous
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), 3 / 64 < R.along (-η) :=
      (hc.comp continuous_neg).tendsto' 0 (7 / 128) (by simp [hlo])
        (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), R.along (1 + η) < 61 / 64 :=
      (hc.comp (continuous_const_add 1)).tendsto' 0 (121 / 128) (by simp [hhi])
        (Iio_mem_nhds (by norm_num))
    exact (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hstr := fun e => h.straight e R η h0 fun x hx =>
    have hm := (strictMono_of_deriv_pos R.deriv_along_pos).monotone
    ⟨hη₀.le.trans (hm hx.1), (hm hx.2).trans hη₁.le⟩
  obtain ⟨f⟩ : Nonempty (Fin (Nat.card E) ≃ E) := ⟨(Finite.equivFin E).symm⟩
  obtain ⟨P, hP, hfig⟩ := exists_cut
    (A := fun i => boundary (FreeMonoidalCategory.of (c (f i))))
    (BandProfile.isBoxes_bandBox G f.injective fun _ => R) hη
    (fun i => (R.isPositiveMap_bandBox G (f i)).injOn.mono (subset_univ _))
    (fun i i' hne => (R.disjoint_range_bandBox G (f.injective.ne hne) R).mono
      (image_subset_range _ _) (image_subset_range _ _))
    h.isLoose fun i => hstr (f i)
  have hout : shapeFigure P = outerFigure G S :=
    hfig.trans (outerFigure_eq_offBoxes f h0 hlo hhi hη hstr).symm
  exact ⟨R, f, P, h0, hlo, hhi, hP, hout⟩

/-- **The contents of the vertices.** Data with single lanes, whose further points lie in the
lower halves of content boxes and whose squares are upright there, are outside the middle of the
lanes diagrams in the content boxes, from nothing to the rows of the vertices. -/
theorem exists_contentDiagrams (hΓ : Γ.IsTrivalent) {up : E → Bool} {col : E → C}
    {W : V → BoxProfile} {S : Shape C} (h : IsSingleLanes G (fun e => (col e, up e)) S)
    (hW : ∀ v, (W v).across (1 / 4) = -1 ∧ (W v).across (5 / 8) = 0 ∧
      (W v).across (7 / 8) = 1 ∧ (W v).height 2 = 39 / 32)
    (hsub : shapePoints S ⊆ (⋃ v, (W v).contentBox G v '' contentLow) ∪ middleLines G)
    (hup : ∀ k, ∃ v, ∃ w : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ IsUpright w ∧
      ∀ q ∈ unitSquare, w q ∈ contentLow ∧ S.plaque k q = (W v).contentBox G v (w q)) :
    ∃ Λ : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v)),
      (⨆ v, (Λ v).figure.map ((W v).contentBox G v)) = outerFigure G S := by
  have : Finite E := Finite.of_surjective _ Γ.edge_surjective
  have hW' := fun v => (⟨(hW v).1, (hW v).2.1, (hW v).2.2.1⟩ :
    (W v).across (1 / 4) = -1 ∧ (W v).across (5 / 8) = 0 ∧ (W v).across (7 / 8) = 1)
  obtain ⟨R, f, P, h0, hlo, hhi, hP, hout⟩ := h.exists_outerCut
  have hpts : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P.strand r s ∈ shapePoints S := fun r s hs =>
    fst_mem_shapePoints ((congrArg Prod.fst hout).subset
      ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩).1
  have hend : ∀ b, R.along (level b) = endLength b (39 / 32) := by
    intro b
    cases b <;> norm_num [level, endLength, hlo, hhi]
  have hface : ∀ {v} (k : Fin (ends (G.vertexRow up col v)).length) {e : E} {b : Bool},
      G.rowDart up col v k = G.endDart e b → R.bandBox G e (facePoint b (1 / 2, 1 / 2)) =
        (W v).contentBox G v (facePoint true (1 / 2, rowY (G.vertexRow up col v) k)) := by
    intro v k e b hd
    have h1 := (G.contentBox_line hΓ up col hW' k hd one_le_two).1
    rw [(hW v).2.2.2, ← hend, div_self two_ne_zero] at h1
    rw [BandProfile.bandBox, Function.comp_apply, facePoint, facePoint, R.coords_middle h0,
      show level true = (1 : ℝ) from rfl, h1]
  have hc : IsContentData (fun i => R.bandBox G (f i))
      (fun i => boundary (FreeMonoidalCategory.of (col (f i), up (f i))))
      (fun i => boundary (FreeMonoidalCategory.of (col (f i), up (f i))))
      (fun v => (W v).contentBox G v) (fun v => boundary (G.vertexRow up col v))
      (fun v => deriv bandDepth (1 / 2) / deriv (W v).depth (1 / 2)) P := by
    refine ⟨hP, fun v => (W v).isPositiveMap_contentBox G v, fun v v' hne => ?_,
      fun v => div_pos (deriv_bandDepth_pos _) ((W v).deriv_depth_pos _), fun k => ?_,
      fun r s hs hfree => ?_, fun b hb => ?_, fun v a ha => ?_⟩
    · exact (G.vertexMap_disjoint hne).mono
        (range_subset_iff.2 ((W v).contentBox_mem_vertexDom v))
        (range_subset_iff.2 ((W v').contentBox_mem_vertexDom v'))
    · obtain ⟨k', hk'⟩ := (congrArg Prod.snd hout).subset ⟨k, rfl⟩
      obtain ⟨v, w, hw, hwu, hw'⟩ := hup k'
      exact ⟨v, w, hw, fun q hq => ⟨contentLow_subset_openCube (hw' q hq).1,
        (congrFun (congrArg Prod.fst hk') ⟨q, hq⟩).symm.trans (hw' q hq).2, hwu q hq⟩⟩
    · rcases subset_openCube_union_lanes hW hsub (hpts r s hs) with h' | h'
      · exact mem_iUnion.1 h'
      obtain ⟨e, t, ht, hte⟩ := mem_iUnion.1 h'
      obtain ⟨h', hh, hht⟩ := intermediate_value_Icc zero_le_one
        R.contDiff_along.continuous.continuousOn (show t ∈ Icc (R.along 0) (R.along 1) by
          rwa [hlo, hhi])
      obtain ⟨i, rfl⟩ := f.surjective e
      obtain ⟨e', he', hs'⟩ := hP.strand_box i r s hs ⟨(1 / 2, 1 / 2, h'),
        mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, hh⟩, by
          show R.bandBox G (f i) _ = _
          rw [BandProfile.bandBox, Function.comp_apply, R.coords_middle h0, hht]
          exact hte⟩
      exact absurd hs' (hfree e' he')
    · obtain ⟨i, top, a, ha, hcol, hsgn, ho⟩ := hP.free_end b hb
      rw [ite_self] at ha
      obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 ha
      obtain ⟨hj1, hj2⟩ := rowY_single j
      simp only [hj1, hj2] at hcol hsgn ho
      obtain ⟨k, hk⟩ := G.exists_rowDart_eq up col hΓ (G.endDart (f i) top)
      refine ⟨_, _, (mem_boundary_pts_iff _).2 ⟨k, rfl⟩, ?_, ?_, ?_, ?_⟩
      · simp [(G.rowDart_spec up col hW' hΓ _ k).2.2, hk, ThickGraph.legEnd, G.edge_endDart,
          hcol]
      · simp only [(G.rowDart_spec up col hW' hΓ _ k).2.2, hk, ThickGraph.legEnd,
          G.edge_endDart, G.isHead_endDart, hsgn, upward]
        cases top <;> cases b.2 == P.graph.dir b.1 <;> rfl
      · exact ho.apply_level.trans (hface k hk)
      · have hT : Tendsto (fun s => R.along (level top - outward top * toEnd b.2 s))
            (𝓝 (level b.2)) (𝓝 (endLength top (39 / 32))) :=
          Continuous.tendsto' (R.contDiff_along.continuous.comp
            (continuous_const.sub (continuous_const.mul (continuous_toEnd b.2)))) _ _
            (by simp [toEnd_level, hend])
        have hs := ((continuous_toEnd b.2).tendsto' _ _ (toEnd_level b.2)).eventually ho
        simp only [fromEnd_toEnd] at hs
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hs.and
          (hT.eventually ((W (Γ.vert (G.endDart (f i) top))).eventually_exists_endLength
            (hW _).2.2.2 top)))] with s ⟨⟨h1, h2⟩, y, hy, he⟩
        obtain ⟨h3, h4⟩ := G.contentBox_line hΓ up col hW' k hk hy
        refine ⟨y / 2, ?_, ?_⟩
        · rw [h1, h3, he, BandProfile.bandBox, Function.comp_apply, R.coords_middle h0]
        · rw [h2, h4, he, R.fderiv_bandBox, R.fderiv_coords, R.coords_middle h0, smul_smul,
            div_mul_cancel₀ _ ((W _).deriv_depth_pos _).ne', ← map_smul]
          simp
    · obtain ⟨k, rfl⟩ := (mem_boundary_pts_iff _).1 ha
      set d := G.rowDart up col v k
      set X := FreeMonoidalCategory.of
        (col (f (f.symm (Γ.edge d))), up (f (f.symm (Γ.edge d))))
      have j : Fin (ends X).length := ⟨0, Nat.one_pos⟩
      obtain ⟨b, hb, he⟩ := hP.boundary_covered (f.symm (Γ.edge d)) (G.isHead d)
        ((1 / 2, rowY X j), (1, 0), rowEnd X j)
        (by rw [ite_self]; exact (mem_boundary_pts_iff _).2 ⟨j, rfl⟩)
      refine ⟨b, hb, he.trans ?_⟩
      rw [(rowY_single j).1, f.apply_symm_apply]
      exact hface k (G.endDart_isHead d).symm
  obtain ⟨Λ, hΛ⟩ := hc.exists_diagrams
  exact ⟨Λ, hΛ.symm.trans hout⟩

end LatticeConjectures.Skein
