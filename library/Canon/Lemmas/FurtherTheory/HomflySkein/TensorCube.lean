/-
Framed tangles beside vertical strands, as framed tangles in an embedded cube.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.CubeInsertion
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.RibbonGraph.Surface.CarriedPicture
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure

/-!
# Juxtapositions pictured in a cube

The part of the open cube on the right of a vertical ribbon contains an embedded closed cube that
agrees with the right half of the cube away from its sides.  So the juxtapositions of one ribbon
diagram with several diagrams agree outside an embedded cube, and inside it they are these diagrams.

## Main statements

* `FurtherTheory.HomflySkein.exists_isCubePicture_of_isTensor`: juxtapositions in a cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

/-- A smooth increasing map of the line that takes the unit interval into its interior and fixes
the points of the interval away from its ends. -/
theorem exists_inward_profile {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ MapsTo g (Icc 0 1) (Ioo 0 1) ∧
      ∀ t ∈ Icc δ (1 - δ), g t = t := by
  have hd : 0 < 1 - δ := by linarith
  have e : ∀ t : ℝ, (1 - δ)⁻¹ * t + (1 / 2 - (1 - δ)⁻¹ / 2) = (1 - δ)⁻¹ * (t - 1 / 2) + 1 / 2 :=
    fun t => by ring
  obtain ⟨h, hs, hpos, -, -, hpq, hmono, -, hz, ho⟩ := exists_height_profile (a := (1 - δ)⁻¹)
    (b := 1 / 2 - (1 - δ)⁻¹ / 2) (inv_pos.2 hd) h0 (by linarith : δ < 1 - δ) (by linarith)
    (by rw [e]; nlinarith [mul_inv_cancel₀ hd.ne', inv_pos.2 hd])
    (by rw [e]; nlinarith [mul_inv_cancel₀ hd.ne', inv_pos.2 hd])
  refine ⟨fun t => (1 - δ) * (h t - 1 / 2) + 1 / 2,
    (contDiff_const.mul (hs.sub contDiff_const)).add contDiff_const, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hh := (hs.differentiable (by simp) t).hasDerivAt
    rw [(((hh.sub_const _).const_mul _).add_const _).deriv]
    exact mul_pos hd (hpos t)
  · have a := hmono.monotone ht.1
    have b := hmono.monotone ht.2
    rw [hz] at a
    rw [ho] at b
    constructor <;> nlinarith
  · simp only [(hpq t ht).1]
    rw [e, add_sub_cancel_right, mul_inv_cancel_left₀ hd.ne', sub_add_cancel]

variable {A B X Y : Boundary Strand} {n : ℕ}

/-- **Juxtapositions in a cube.** The juxtapositions of one diagram with several diagrams are
pictured by these in an embedded cube. -/
theorem exists_isCubePicture_of_isTensor {F : Diagram A B} {E : Fin n → Diagram X Y}
    {H : Fin n → Diagram (A.tensor X) (B.tensor Y)} (hH : ∀ i, F.IsTensor (E i) (H i)) :
    ∃ ε, SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (H i).toSurface := by
  obtain ⟨δ, hδ, hδ8, hm⟩ := Diagram.exists_common_margin E
  obtain ⟨g, hg, hpos, hmaps, hid⟩ := exists_inward_profile hδ (by linarith)
  have hmono : StrictMono g := strictMono_of_deriv_pos hpos
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (g p.1, (1 + g p.2.1) / 2, p.2.2)
  have hΦ : ContDiff ℝ ∞ Φ := (hg.comp contDiff_fst).prodMk
    (((contDiff_const.add (hg.comp contDiff_snd.fst)).div_const 2).prodMk contDiff_snd.snd)
  have hinj : Function.Injective Φ := fun p q h => by
    simp only [Φ, Prod.mk.injEq] at h
    exact Prod.ext (hmono.injective h.1)
      (Prod.ext (hmono.injective (by linarith [h.2.1])) h.2.2)
  have hcube : IsSurfaceCube openSquareOpens (surfacePt ∘ Φ) := by
    refine ⟨contMDiff_iff_contDiff.2 (hΦ.fst.prodMk hΦ.snd.fst), hΦ.snd.snd,
      (surfacePt_injective.comp hinj).injOn, fun x hx => ?_⟩
    have hx1 := hmaps ⟨hx.1.1, hx.2.1⟩
    have hx2 := hmaps ⟨hx.1.2.1, hx.2.2.1⟩
    refine ⟨⟨hx1, ?_, ?_⟩, ⟨hx.1.2.2, hx.2.2.2⟩, ?_⟩
    · show 0 < (1 + g x.2.1) / 2
      linarith [hx2.1]
    · show (1 + g x.2.1) / 2 < 1
      linarith [hx2.2]
    · have hd := fun t => (hg.differentiable (by simp) t).hasDerivAt
      have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => g p.1) _ x :=
        (hd x.1).hasFDerivAt.comp x hasFDerivAt_fst
      have h2 := (((hd x.2.1).const_add 1).div_const 2).hasFDerivAt.comp
        (f := fun p : ℝ × ℝ × ℝ => p.2.1) x hasFDerivAt_snd.fst
      have hΦd : ∀ w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ Φ) x w =
          (w.1 * deriv g x.1, w.2.1 * (deriv g x.2.1 / 2), w.2.2) := fun w =>
        (spaceDeriv_plane (hΦ.differentiable (by simp) x) w).trans
          (DFunLike.congr_fun (h1.prodMk (h2.prodMk hasFDerivAt_snd.snd)).fderiv w)
      rw [hΦd, hΦd, hΦd]
      have := mul_pos (hpos x.1) (hpos x.2.1)
      simp only [det3]
      linarith
  have hnear : ∀ {p : ℝ × ℝ × ℝ}, p.1 ∈ Icc (2 * δ) (1 - 2 * δ) →
      p.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) → Φ =ᶠ[𝓝 p] Block.tube fun _ => Block.rHalf :=
    fun {p} h1 h2 => by
      have hI : Icc (2 * δ) (1 - 2 * δ) ⊆ Ioo δ (1 - δ) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hI h1)),
        continuous_snd.fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hI h2))] with q h h'
      simp only [Φ, Block.tube, Block.rHalf, Block.app_rect, hid _ (Ioo_subset_Icc_self h),
        hid _ (Ioo_subset_Icc_self h')]
      exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  have hfig : ∀ i, (H i).toSurface.figure =
      (F.figure.map (Block.tube fun _ => Block.lHalf)).toSurface ⊔
        (E i).figure.toSurface.mapSpace fun q => surfacePt (Φ (spacePt q)) := fun i => by
    rw [← Figure.toSurface_map fun z _ => hΦ.differentiable (by simp) z.1,
      Diagram.figure_toSurface, (hH i : (H i).figure = _),
      Figure.map_congr (f := Φ) (fun z hz => hnear ((hm i).1 z hz).1 ((hm i).1 z hz).2.1)]
    · exact Prod.ext (image_union _ _ _) (image_union _ _ _)
    · rintro _ ⟨c, rfl⟩ q
      have h := (hm i).2.2.2 c q q.2
      exact (hnear (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self h.2.1)).self_of_nhds
  have hO : ∀ p ∈ F.support, surfacePt (Block.tube (fun _ => Block.lHalf) p) ∉
      (fun q => surfacePt (Φ (spacePt q))) '' (surfacePt '' Icc 0 1) := by
    rintro p hp ⟨_, ⟨x, hx, rfl⟩, e⟩
    have h1 := (F.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2.2
    have h2 := (hmaps ⟨hx.1.2.1, hx.2.2.1⟩).1
    have e' := congrArg (fun q => q.1.2) e
    simp only [surfacePt, spacePt, Φ, Block.tube, Block.lHalf, Block.app_rect] at e'
    linarith
  refine ⟨surfacePt ∘ Φ, isCubePicture_of_union (S := fun i => (E i).figure.toSurface)
    (Θ := fun q => surfacePt (Φ (spacePt q)))
    ((isSurfaceCube_surfacePt (U := ⊤) (subset_univ _)).contMDiff.mdifferentiable (by simp))
    (fun i => ?_) (fun i j => ?_) ?_
    (surfacePt_injective.comp (hinj.comp surfacePtHomeomorph.symm.injective)) hcube _ hfig
    fun i => ?_⟩
  · rw [Figure.push_surfacePt]
    exact SurfaceFigure.inside_eq_self
      (fun z hz => (E i).fst_mem_image_of_mem_figure_toSurface hz)
      fun w hw => (E i).range_inter_image_nonempty_of_mem_figure_toSurface hw
  · rw [SurfaceFigure.outside_eq_empty
        (fun z hz => (E i).fst_mem_image_of_mem_figure_toSurface hz)
        fun w hw => (E i).range_inter_image_nonempty_of_mem_figure_toSurface hw,
      SurfaceFigure.outside_eq_empty
        (fun z hz => (E j).fst_mem_image_of_mem_figure_toSurface hz)
        fun w hw => (E j).range_inter_image_nonempty_of_mem_figure_toSurface hw]
  · have hφ : ContDiff ℝ 1 fun p : ℝ × ℝ => (g p.1, (1 + g p.2) / 2) :=
      ((hg.comp contDiff_fst).prodMk
        ((contDiff_const.add (hg.comp contDiff_snd)).div_const 2)).of_le (by simp)
    exact ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd :
      ContMDiff _ _ 1 _).mdifferentiable one_ne_zero
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hK
      exact absurd hK (hO _ (F.fst_mem_support_of_mem_figure hz))
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [disjoint_left]
      rintro _ ⟨q, rfl⟩
      exact hO _ (F.apply_mem_support_of_mem_figure hw q)

end FurtherTheory.HomflySkein

end
