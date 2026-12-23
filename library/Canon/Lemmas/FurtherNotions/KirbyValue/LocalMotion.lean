/-
Motions of a neighbourhood of a ribbon diagram deform the diagram.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable

/-!
# Motions of a neighbourhood of a diagram

A smooth family of maps of a neighbourhood of a ribbon diagram, which starts at the identity and
embeds the diagram at all times, is the beginning of a motion of the whole cube.  So the diagram can
be deformed into its image, if the coupons are upward there.

## Main results

* `FurtherNotions.KirbyValue.exists_isDeformableTo_of_localMotion`: the image, if the coupons are upward
  there.
* `FurtherNotions.KirbyValue.isDeformableTo_of_localMotion`: the same for a diagram that is the image.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Motions of a neighbourhood of a diagram.**  A smooth family of maps of a neighbourhood of a
diagram starts at the identity and embeds the diagram at all times, in the open cube except for a
part that does not move.  If the coupons are upward at the end, then the diagram can be deformed
into its image. -/
theorem exists_isDeformableTo_of_localMotion (D : Diagram A B) {W V : Set (ℝ × ℝ × ℝ)}
    {f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : IsOpen W) (hDW : D.support ⊆ W)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W)) (h0 : ∀ y ∈ W, f 0 y = y) (hV : IsOpen V)
    (hfix : ∀ s, ∀ y ∈ V ∩ W, f s y = y) (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) D.support)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D.support, Injective (fderiv ℝ (f s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D.support, f s y ∈ openCube ∨ y ∈ V)
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (f 1) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    ∃ E : Diagram A B, D.IsDeformableTo E ∧ E.figure = D.figure.map (f 1) := by
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, hev⟩ := Manifold.exists_supportedFamily_extending
    D.isCompact_support hW hDW hf h0 isOpen_openCube' hV hfix hinj
    (fun s hs y hy => ⟨hder s hs y hy, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (f s) y).toLinearMap)).1 (hder s hs y hy)⟩) hmaps
  have hev1 : ∀ x ∈ D.support, Θ 1 =ᶠ[𝓝 x] f 1 := fun x hx => by
    filter_upwards [mem_nhdsSet_iff_forall.1 hev x hx] with y hy
    rw [hy 1, hτ]
  obtain ⟨-, -, -, K, hKc, hK, hid⟩ := id hΘ
  obtain ⟨E, hE, hfig⟩ := D.exists_isDeformableTo_of_motion (G := Θ) hΘ.1 hKc hK hΘ.2.1 hid
    (fun t => (hΘ.bijective t).1) (fun t x => by rw [det3_eq_det]; exact hΘ.det_fderiv_pos t x)
    (fun c q hq => by
      rw [(hev1 _ (D.plaque_mem_support c hq)).fderiv_eq]
      exact hup c q hq)
  exact ⟨E, hE, hfig.trans (Figure.map_congr
    (fun z hz => hev1 _ (D.fst_mem_support_of_mem_figure hz))
    fun w hw q => (hev1 _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds)⟩

/-- The same when the image is known to be a diagram. -/
theorem isDeformableTo_of_localMotion {D E : Diagram A B} {W V : Set (ℝ × ℝ × ℝ)}
    {f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : IsOpen W) (hDW : D.support ⊆ W)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W)) (h0 : ∀ y ∈ W, f 0 y = y) (hV : IsOpen V)
    (hfix : ∀ s, ∀ y ∈ V ∩ W, f s y = y) (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) D.support)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D.support, Injective (fderiv ℝ (f s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D.support, f s y ∈ openCube ∨ y ∈ V)
    (hE : E.figure = D.figure.map (f 1)) : D.IsDeformableTo E := by
  obtain ⟨E', hE', hfig⟩ := exists_isDeformableTo_of_localMotion D hW hDW hf h0 hV hfix hinj hder
    hmaps fun c q hq => by
      obtain ⟨c', hc', -⟩ := Diagram.exists_plaque_eq_of_figure_eq_map hE c
      have hU : UniqueDiffWithinAt ℝ unitSquare q :=
        (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
      have h1 : DifferentiableAt ℝ (f 1) (D.plaque c q) :=
        ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
          ⟨mem_univ (1 : ℝ), hy⟩).contDiffAt
            (hW.mem_nhds (hDW (D.plaque_mem_support c hq)))).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (D.plaque c) q :=
        (D.plaque_contDiff c).differentiable (by simp) q
      have h3 := fderivWithin_congr (𝕜 := ℝ) (f := f 1 ∘ D.plaque c) (fun y hy => hc' y hy)
        (hc' q hq)
      rw [((E.plaque_contDiff c').differentiable (by simp) q).fderivWithin hU,
        (h1.comp q h2).fderivWithin hU, fderiv_comp q h1 h2] at h3
      have h4 := E.plaque_upward c' q hq
      rwa [h3] at h4
  exact Relation.EqvGen.trans _ _ _ hE' (.rel _ _ (Or.inl (hfig.trans hE.symm)))

end FurtherNotions.KirbyValue

end
