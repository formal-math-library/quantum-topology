/-
Isotopies of the ribbon diagrams of a surface with boundary that come from isotopies of the
surface.
-/
import Canon.Lemmas.Checks.SkeinCategory.Stacks
import Canon.Lemmas.FurtherNotions.BorderedSurface.Push
import Canon.Lemmas.RibbonGraph.Surface.Bordered
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks

/-!
# Isotopies over a surface with boundary

An isotopy `f` of a surface that moves a set `S` inside one disc only carries the ribbon diagrams
of `S` to isotopic ones, at a time that depends on the height and is zero near the bottom and the
top. An object of `S` and its image under the end of `f` are isomorphic, by the strands that the
points trace.

## Main statements

* `FurtherNotions.BorderedSurface.exists_isomorphic_across`: the image of a diagram is isotopic to it.
* `FurtherNotions.BorderedSurface.nonempty_iso_moved`: an object is isomorphic to its image.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.BorderedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}
  {X Y : BoundaryIn S C} {f : ℝ → M → M}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- At the time zero the points of an object stay where they are. -/
theorem pts_image_zero (hf : IsBallIsotopy S f) (h : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C) : (hf.isotopy.image h A).pts = A.pts := by
  rw [IsEmbeddingIsotopy.image]
  simp [SurfaceBoundary.map, show f 0 = id from funext hf.zero]

/-- **Isotopies of the surface move diagrams.** Let `f` be an isotopy of the surface that moves `S`
inside one disc only, and `c` a time that depends on the height. If all stages of the motion of
the diagram `T` stay over `S`, a diagram isomorphic to `T` has its figure, moved at each height to
the time of this height. -/
theorem exists_isomorphic_across (hf : IsBallIsotopy S f) {c : ℝ → ℝ}
    (hc : IsLevelChange c id 0 0) (hc0 : ∀ h ∉ Ioo (0 : ℝ) 1, c h = 0) (T : DiagramIn X Y)
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.1.support, f (s * c x.2) x.1 ∈ S) :
    ∃ T' : DiagramIn X Y, T.Isomorphic T' ∧
      T'.1.figure = T.1.figure.across (levelMap f c id) := by
  set H : ℝ → M × ℝ → M × ℝ := fun s => levelMap f (fun h => s * c h) id with hH
  have hL : ∀ s ∈ Icc (0 : ℝ) 1, IsLevelChange (fun h => s * c h) id 0 0 := fun s hs =>
    { contDiff_time := contDiff_const.mul hc.contDiff_time
      contDiff_height := contDiff_id
      time_mem := fun h => ⟨mul_nonneg hs.1 (hc.time_mem h).1,
        mul_le_one₀ hs.2 (hc.time_mem h).1 (hc.time_mem h).2⟩
      deriv_height_pos := hc.deriv_height_pos
      height_zero := rfl
      height_one := rfl
      time_bottom := hc.time_bottom.mono fun h e => by rw [e, mul_zero]
      time_top := hc.time_top.mono fun h e => by rw [e, mul_zero] }
  have hE : ∀ s ∈ Icc (0 : ℝ) 1, ∃ E : DiagramIn X Y,
      E.1.figure = T.1.figure.mapSpace (H s) := by
    intro s hs
    obtain ⟨E, hE⟩ := (T.1.mapLevel hf.isotopy (hL s hs)).exists_figure_eq_of_pts X.1 Y.1
      (pts_image_zero hf _ X.1).symm (pts_image_zero hf _ Y.1).symm fun _ _ => trivial
    have hfig : E.figure = T.1.figure.mapSpace (H s) :=
      hE.trans ((T.1.figure_mapLevel hf.isotopy (hL s hs)).trans
        (SurfaceFigure.across_eq_mapSpace _ _))
    refine ⟨⟨E, ?_⟩, hfig⟩
    rw [SurfaceDiagram.support_eq_image_of_figure_eq hfig]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hT s hs x hx, trivial⟩
  obtain ⟨T', hT'⟩ := hE 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨T', Relation.EqvGen.rel _ _ (.inl ⟨H, ?_, fun q => ?_, ?_, fun s hs => ⟨?_, hE s hs⟩,
    congrArg _ hT'⟩), ?_⟩
  · exact (hf.isotopy.contMDiff.comp ((contMDiff_fst.mul (hc.contDiff_time.contMDiff.comp
      (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  · show (f (0 * c q.2) q.1, q.2) = q
    rw [zero_mul, hf.zero]
  · obtain ⟨B, D, hB, hBS, hD, hDB, hfix⟩ := hf.ball
    refine ⟨D ×ˢ Ioo (0 : ℝ) 1, ⟨hD.prod isOpen_Ioo, prod_mono (subset_univ _) Subset.rfl, B, hB,
      hBS, hDB⟩, fun s q hq => ?_⟩
    show (f (s * c q.2) q.1, q.2) = q
    by_cases h : q.1 ∈ D
    · rw [hc0 q.2 fun h' => hq ⟨h, h'⟩, mul_zero, hf.zero]
    · rw [hfix _ _ h]
  · exact (SurfaceDiagram.injOn_levelMap hf.isotopy (hL s hs)).mono fun q _ =>
      show q ∈ ((⊤ : Opens M) : Set M) ×ˢ (univ : Set ℝ) from ⟨trivial, trivial⟩
  · rw [hT', ← SurfaceFigure.across_eq_mapSpace]
    simp only [hH, one_mul]

/-! ### The category of the surface -/

/-- Every two composable diagrams of a surface with boundary have a stack. -/
theorem exists_isStack_in {X Y Z : BoundaryIn S C} (F : DiagramIn X Y) (G : DiagramIn Y Z) :
    ∃ H : DiagramIn X Z, (inSystem S C).IsStack F G H :=
  DiagramIn.exists_isStack Checks.SkeinCategory.exists_isStack F G

/-! ### Moved objects -/

/-- The image of an object of the surface under the end of an isotopy that keeps its points over
the surface. -/
def moved (hf : IsBallIsotopy S f) (X : BoundaryIn S C)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ X.1.pts, f t a.1.proj ∈ S) : BoundaryIn S C :=
  ⟨hf.isotopy.image (right_mem_Icc.2 zero_le_one) X.1, by
    rintro _ ⟨a, ha, rfl⟩
    exact hX 1 (right_mem_Icc.2 zero_le_one) a ha⟩

/-- The strands that an isotopy traces on an object, at a time that depends on the height. -/
theorem exists_strands (hf : IsBallIsotopy S f) (X : BoundaryIn S C)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ X.1.pts, f t a.1.proj ∈ S) {c : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hc : IsLevelChange c id t₀ t₁) (Y Z : BoundaryIn S C)
    (hY : Y.1.pts = (hf.isotopy.image hc.bottom_mem X.1).pts)
    (hZ : Z.1.pts = (hf.isotopy.image hc.top_mem X.1).pts) :
    ∃ T : DiagramIn Y Z, T.1.figure =
      ((SurfaceDiagram.verticals X.1).mapLevel hf.isotopy hc).figure := by
  obtain ⟨E, hE⟩ := ((SurfaceDiagram.verticals X.1).mapLevel hf.isotopy hc).exists_figure_eq_of_pts
    Y.1 Z.1 hY hZ fun _ _ => trivial
  refine ⟨⟨E, ?_⟩, hE⟩
  rw [SurfaceDiagram.support_eq_image_of_figure_eq (T := SurfaceDiagram.verticals X.1)
    (hE.trans ((SurfaceDiagram.figure_mapLevel _ hf.isotopy hc).trans
      (SurfaceFigure.across_eq_mapSpace _ _)))]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨⟨a, ha, e⟩, -⟩ := SurfaceDiagram.support_verticals_subset X.1 hq
  refine ⟨?_, trivial⟩
  show f (c q.2) q.1 ∈ S
  rw [← e]
  exact hX _ (hc.time_mem _) a ha

/-- The vertical ribbons over the image of an object are the image of the vertical ribbons. -/
theorem figure_verticals_moved (hf : IsBallIsotopy S f) (X : BoundaryIn S C)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ X.1.pts, f t a.1.proj ∈ S) :
    (SurfaceDiagram.verticals (moved hf X hX).1).figure =
      (SurfaceDiagram.verticals X.1).figure.across (levelMap f (fun _ => 1) id) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [SurfaceDiagram.isVertical_verticals, SurfaceDiagram.isVertical_verticals]
  exact (X.1.cylinder_map (f 1) _ (hf.isotopy.mapsTo 1 h1) (hf.isotopy.injOn 1 h1)
    fun p hp => injective_of_det_pos (hf.isotopy.det_pos 1 h1 p hp)).trans
    (SurfaceFigure.map_eq_across _ fun p =>
      (hf.isotopy.contMDiff_apply 1).mdifferentiableAt (by simp))

/-- The points of vertical ribbons lie over the points of their boundary. -/
theorem exists_proj_eq {Z : BoundaryIn S C} {p : M × ℝ}
    (hp : p ∈ (SurfaceDiagram.verticals Z.1).support) : ∃ a ∈ Z.1.pts, a.1.proj = p.1 :=
  let ⟨⟨a, ha, e⟩, _⟩ := SurfaceDiagram.support_verticals_subset _ hp
  ⟨a, ha, e⟩

/-- The vertical ribbons over an object of the surface. -/
def verticalsIn (Z : BoundaryIn S C) : DiagramIn Z Z :=
  ⟨SurfaceDiagram.verticals Z.1, fun p hp => by
    obtain ⟨a, ha, e⟩ := exists_proj_eq hp
    exact ⟨e ▸ Z.2 a ha, trivial⟩⟩

/-- The vertical ribbons over an object are its identity in the category of ribbon diagrams. -/
theorem homMk_verticalsIn (Z : BoundaryIn S C) :
    (inSystem S C).homMk (verticalsIn Z) = 𝟙 ((inSystem S C).obj Z) :=
  StackSystem.homMk_eq_id (S := inSystem S C) (SurfaceDiagram.isVertical_verticals Z.1)

open SkeinCat in
/-- **Moved objects are isomorphic.** An object of the surface is isomorphic to its image under an
isotopy that keeps its points over the surface, if this isotopy can be run backwards. -/
theorem nonempty_iso_moved {g : ℝ → M → M} (hf : IsBallIsotopy S f) (hg : IsBallIsotopy S g)
    (hfg : ∀ t p, g t (f 1 p) = f (1 - t) p) (X : BoundaryIn S C)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ X.1.pts, f t a.1.proj ∈ S) :
    Nonempty ((inSystem S C).obj X ≅ (inSystem S C).obj (moved hf X hX)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨τ, hτ⟩ := exists_strands hf X hX isLevelChange_time X (moved hf X hX)
    (pts_image_zero hf h0 X.1).symm rfl
  obtain ⟨σ, hσ⟩ := exists_strands hf X hX isLevelChange_time_reverse (moved hf X hX) X
    rfl (pts_image_zero hf h0 X.1).symm
  -- there and back again
  obtain ⟨L, hL, hLf⟩ := exists_isomorphic_across hf isLevelChange_loop_zero (fun u hu => by
      rcases not_and_or.1 hu with h | h
      · rw [traced.time_of_ge (s := 2 - 2 * u) (by linarith),
          traced.time_of_le (s := 2 * u) (by linarith)]
        norm_num
      · rw [traced.time_of_ge (s := 2 * u) (by linarith),
          traced.time_of_le (s := 2 - 2 * u) (by linarith)]
        norm_num) (verticalsIn X) fun s hs x hx => by
      obtain ⟨a, ha, e⟩ := exists_proj_eq hx
      rw [← e]
      have h1 := isLevelChange_loop_zero.time_mem x.2
      exact hX _ ⟨mul_nonneg hs.1 h1.1, mul_le_one₀ hs.2 h1.1 h1.2⟩ a ha
  have hτσ : (inSystem S C).IsStack τ σ L := by
    have h := SurfaceDiagram.isStack_mapLevel_verticals X.1 hf.isotopy isLevelChange_time
      isLevelChange_time_reverse isLevelChange_loop_zero
      (fun s hs => (eventually_lt_nhds (show s < 4 / 3 by linarith [hs.2])).mono fun u hu => by
        show _ = traced.time (2 * (u / 2)) + traced.time (2 - 2 * (u / 2)) - 1
        rw [traced.time_of_ge (s := 2 - 2 * (u / 2)) (by linarith), add_sub_cancel_right,
          show 2 * (u / 2) = u by ring])
      (fun s hs => (eventually_gt_nhds (show -(1 / 3) < s by linarith [hs.1])).mono fun u hu => by
        show _ = traced.time (2 * ((1 + u) / 2)) + traced.time (2 - 2 * ((1 + u) / 2)) - 1
        rw [traced.time_of_ge (s := 2 * ((1 + u) / 2)) (by linarith), add_sub_cancel_left,
          show 2 - 2 * ((1 + u) / 2) = 1 - u by ring])
    show SurfaceDiagram.IsStack τ.1 σ.1 L.1
    rw [SurfaceDiagram.IsStack, hτ, hσ, hLf]
    rw [SurfaceDiagram.IsStack, SurfaceDiagram.figure_mapLevel _ _ isLevelChange_loop_zero] at h
    exact h
  -- back and there again
  have hc1 : IsLevelChange (fun u => 1 - (traced.time (1 - 2 * u) + traced.time (2 * u - 1))) id
      0 0 :=
    { contDiff_time := contDiff_const.sub isLevelChange_loop_one.contDiff_time
      contDiff_height := contDiff_id
      time_mem := fun u => ⟨sub_nonneg.2 (isLevelChange_loop_one.time_mem u).2,
        sub_le_self _ (isLevelChange_loop_one.time_mem u).1⟩
      deriv_height_pos := isLevelChange_loop_one.deriv_height_pos
      height_zero := rfl
      height_one := rfl
      time_bottom := isLevelChange_loop_one.time_bottom.mono fun u hu => by rw [hu, sub_self]
      time_top := isLevelChange_loop_one.time_top.mono fun u hu => by rw [hu, sub_self] }
  obtain ⟨L', hL', hLf'⟩ := exists_isomorphic_across hg hc1 (fun u hu => by
      rcases not_and_or.1 hu with h | h
      · rw [traced.time_of_ge (s := 1 - 2 * u) (by linarith),
          traced.time_of_le (s := 2 * u - 1) (by linarith)]
        norm_num
      · rw [traced.time_of_ge (s := 2 * u - 1) (by linarith),
          traced.time_of_le (s := 1 - 2 * u) (by linarith)]
        norm_num) (verticalsIn (moved hf X hX)) fun s hs x hx => by
      obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := exists_proj_eq hx
      rw [← e]
      have h1 := hc1.time_mem x.2
      have h2 : s * (1 - (traced.time (1 - 2 * x.2) + traced.time (2 * x.2 - 1))) ∈
          Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 h1.1, mul_le_one₀ hs.2 h1.1 h1.2⟩
      exact (hfg _ a.1.proj).symm ▸ hX _ ⟨sub_nonneg.2 h2.2, sub_le_self _ h2.1⟩ a ha
  have hστ : (inSystem S C).IsStack σ τ L' := by
    have h := SurfaceDiagram.isStack_mapLevel_verticals X.1 hf.isotopy isLevelChange_time_reverse
      isLevelChange_time isLevelChange_loop_one
      (fun s hs => (eventually_lt_nhds (show s < 4 / 3 by linarith [hs.2])).mono fun u hu => by
        show _ = traced.time (1 - 2 * (u / 2)) + traced.time (2 * (u / 2) - 1)
        rw [traced.time_of_le (s := 2 * (u / 2) - 1) (by linarith), add_zero,
          show 1 - 2 * (u / 2) = 1 - u by ring])
      (fun s hs => (eventually_gt_nhds (show -(1 / 3) < s by linarith [hs.1])).mono fun u hu => by
        show _ = traced.time (1 - 2 * ((1 + u) / 2)) + traced.time (2 * ((1 + u) / 2) - 1)
        rw [traced.time_of_le (s := 1 - 2 * ((1 + u) / 2)) (by linarith), zero_add,
          show 2 * ((1 + u) / 2) - 1 = u by ring])
    have e : L'.1.figure = (SurfaceDiagram.verticals X.1).figure.across
        (levelMap f (fun u => traced.time (1 - 2 * u) + traced.time (2 * u - 1)) id) := by
      refine hLf'.trans ?_
      show (SurfaceDiagram.verticals (moved hf X hX).1).figure.across _ = _
      rw [figure_verticals_moved, SurfaceFigure.across_comp]
      · refine congrArg (fun Θ => SurfaceFigure.across Θ (SurfaceDiagram.verticals X.1).figure)
          (funext fun q => Prod.ext ?_ rfl)
        exact (hfg _ q.1).trans (by rw [sub_sub_cancel]; rfl)
      · exact fun z _ => (contMDiff_levelMap hg.isotopy.contMDiff hc1.contDiff_time
          contDiff_id).mdifferentiableAt (by simp)
      · exact fun z _ => (contMDiff_levelMap hf.isotopy.contMDiff contDiff_const
          contDiff_id).mdifferentiableAt (by simp)
    show SurfaceDiagram.IsStack σ.1 τ.1 L'.1
    rw [SurfaceDiagram.IsStack, hτ, hσ, e]
    rw [SurfaceDiagram.IsStack, SurfaceDiagram.figure_mapLevel _ _ isLevelChange_loop_one] at h
    exact h
  exact ⟨⟨(inSystem S C).homMk τ, (inSystem S C).homMk σ,
    (StackSystem.homMk_comp_homMk hτσ).trans
      ((StackSystem.homMk_eq_of_iso hL).symm.trans (homMk_verticalsIn X)),
    (StackSystem.homMk_comp_homMk hστ).trans
      ((StackSystem.homMk_eq_of_iso hL').symm.trans (homMk_verticalsIn _))⟩⟩

end FurtherNotions.BorderedSurface

end
