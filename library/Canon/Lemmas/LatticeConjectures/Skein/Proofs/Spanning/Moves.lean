/-
Ribbon graphs of space as loose data, and their moves by families of maps of space.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.MoveOff
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Ribbon graphs of space as loose data

A ribbon graph of space is the figure of loose data, read by the identity. Moving the data by a
family of maps of space that keeps the points in a set gives an isotopy in this set.

## Main definitions

* `LatticeConjectures.Skein.IsSpaceShape`: loose data that draw a graph of space in a set.

## Main results

* `LatticeConjectures.Skein.exists_isSpaceShape`: every graph of space has such data.
* `LatticeConjectures.Skein.IsSpaceShape.exists_moved`: moved data.
* `LatticeConjectures.Skein.IsSpaceShape.exists_shrunk`: squares shrunk off a compact set.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Removal
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U : Set (ℝ × ℝ × ℝ)}
  {T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}
  {S : Shape C}

/-- Loose data in the set `U` that draw the graph `T` of space. -/
structure IsSpaceShape (U : Set (ℝ × ℝ × ℝ))
    (T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
    (S : Shape C) : Prop where
  isLoose : S.IsLoose
  subset : shapePoints S ⊆ U
  figure_eq : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)

/-- **Every ribbon graph of space in a set has loose data there.** -/
theorem exists_isSpaceShape (hT : T.support ⊆ U) : ∃ S : Shape C, IsSpaceShape U T S := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  have hS : P.diagram.shape.IsLoose := P.diagram.isLoose_shape
  have hK := isCompact_shapePoints hS
  have hsub : shapePoints P.diagram.shape ⊆ P.nhd := P.support_subset_nhd
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq P.isOpen_nhd hK hsub
    (contMDiffOn_iff_contDiffOn.1 P.contMDiffOn_chart)
  have hG' : ∀ x ∈ shapePoints P.diagram.shape, G =ᶠ[𝓝 x] P.chart := fun x hx =>
    hev.filter_mono (nhds_le_nhdsSet hx)
  have hinj : InjOn G (shapePoints P.diagram.shape) := fun x hx y hy e => by
    rw [(hG' x hx).self_of_nhds, (hG' y hy).self_of_nhds] at e
    exact P.injOn_chart (hsub hx) (hsub hy) e
  have hdet : ∀ x ∈ shapePoints P.diagram.shape, 0 < det3 (fderiv ℝ G x (1, 0, 0))
      (fderiv ℝ G x (0, 1, 0)) (fderiv ℝ G x (0, 0, 1)) := fun x hx => by
    rw [(hG' x hx).fderiv_eq]
    exact det3_fderiv_pos_of_preservesAt_space (P.preservesAt_chart x (hsub hx))
  refine ⟨P.diagram.shape.move G, isLoose_moveOn hS hG hinj hdet, ?_, ?_⟩
  · rw [shapePoints_move]
    rintro _ ⟨x, hx, rfl⟩
    rw [(hG' x hx).self_of_nhds]
    exact hT (P.support_graph ▸ mem_image_of_mem _ hx)
  · rw [figure_graph_drawing, image_shapeFigure_move_eq hS
      (fun p _ => mdifferentiableAt_id) (fun p _ => hG.differentiable (by simp) p)
      (fun p hp => (hG' p hp).trans (EventuallyEq.of_eq rfl))]

namespace IsSpaceShape

/-- **Moved data** draw a graph isotopic in `U` when all stages stay in `U`. -/
theorem exists_moved (h : IsSpaceShape U T S) {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G)
    (hU : ∀ τ, MapsTo (G τ 0) (shapePoints S) U) :
    ∃ T', IsLooseIsotopic U T T' ∧ IsSpaceShape U T' (S.move (G 1 0)) := by
  let Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => G p.1 0 p.2
  have hΘ : ContDiff ℝ ∞ Θ := hG.contDiff_stage 0
  have hloose : ∀ t, (S.move (G t 0)).IsLoose := fun t =>
    h.isLoose.move (hG.contDiff_apply t 0) (hG.injective t 0) (hG.det3_pos t 0)
  let F : LooseFamily C :=
    { graph := S.graph
      colouring := S.colouring
      strand := fun r p => Θ (p.1, S.strand r p.2)
      framing := fun r p => fderiv ℝ Θ (p.1, S.strand r p.2) (0, S.framing r p.2)
      plaque := fun c p => Θ (p.1, S.plaque c p.2)
      strand_contDiff := fun r =>
        hΘ.comp (contDiff_fst.prodMk ((h.isLoose.strand_contDiff r).comp contDiff_snd))
      framing_contDiff := fun r => ((hΘ.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_fst.prodMk ((h.isLoose.strand_contDiff r).comp contDiff_snd))).clm_apply
          (contDiff_const.prodMk ((h.isLoose.framing_contDiff r).comp contDiff_snd))
      plaque_contDiff := fun c =>
        hΘ.comp (contDiff_fst.prodMk ((h.isLoose.plaque_contDiff c).comp contDiff_snd))
      isLoose := fun t _ => by
        have h' := hloose t
        simp only [Shape.move, show G t 0 = fun x => Θ (t, x) from rfl,
          fderiv_space_slice hΘ] at h'
        exact h' }
  have hF : ∀ t, F.shapeAt t = S.move (G t 0) := fun t => by
    simp only [LooseFamily.shapeAt, F, Shape.move, show G t 0 = fun x => Θ (t, x) from rfl,
      fderiv_space_slice hΘ]
  have hpts : ∀ t, shapePoints (F.shapeAt t) ⊆ U := fun t => by
    rw [hF, shapePoints_move]
    exact (hU t).image_subset
  obtain ⟨T', hT'⟩ := exists_looseGraph isSpaceChart_id (hloose 1) (subset_univ _)
  have e0 : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (F.shapeAt 0)) := by
    rw [hF, LooseFamily.move_id S fun x => hG.eq_id 0 le_rfl 0 x]
    exact h.figure_eq
  refine ⟨T', .rel _ _ ⟨id, univ, F, isSpaceChart_id, fun t _ =>
      ⟨subset_univ _, by rw [image_id]; exact hpts t⟩, e0, by rw [hF]; exact hT'⟩,
    hloose 1, by rw [← hF]; exact hpts 1, hT'⟩

/-- Data moved by a family of diffeomorphisms supported in a part of `U`. -/
theorem exists_movedFamily (h : IsSpaceShape U T S) {O : Set (ℝ × ℝ × ℝ)}
    {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Manifold.IsSupportedFamily O R) (hO : O ⊆ U) :
    ∃ T', IsLooseIsotopic U T T' ∧ IsSpaceShape U T' (S.move (R 1)) := by
  have hG : IsMove fun τ (_ : ℝ) x => R (Real.smoothTransition τ) x :=
    ⟨hR.1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd.snd),
      fun τ hτ s x => by rw [Real.smoothTransition.zero_of_nonpos hτ]; exact hR.2.1 x,
      fun τ s => (hR.bijective _).1, fun τ s x => (hR.bijective_fderiv _ x).1⟩
  have := h.exists_moved hG fun τ x hx => (hR.mono hO).mapsTo _ (h.subset hx)
  simpa only [Real.smoothTransition.one] using this

/-- **Squares shrunk off a compact set** which misses their centres. -/
theorem exists_shrunk (h : IsSpaceShape U T S) (hU : IsOpen U) {A : Set (ℝ × ℝ × ℝ)}
    (hA : IsCompact A) (hmid : ∀ c, S.plaque c mid ∉ A) :
    ∃ T' S', IsLooseIsotopic U T T' ∧ IsSpaceShape U T' S' ∧
      ∀ c, ∀ q ∈ unitSquare, S'.plaque c q ∉ A := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ c, ∀ x, ‖x - S.plaque c mid‖ < δ → x ∉ A := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, ∀ x, ‖x - S.plaque c mid‖ < δ → x ∉ A := by
      refine eventually_all.2 fun c => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl _ (hmid c)
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' x hx
      exact hball (mem_ball_iff_norm.2 (hx.trans hδ'.2))
    obtain ⟨δ, hδ, hδ'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ', hδ⟩
  obtain ⟨μ, hμ, hsmall⟩ := exists_small_squares
    (fun c => (h.isLoose.plaque_contDiff c).continuous) hδ
  obtain ⟨G, hG, hfix, hsq⟩ := exists_shrinkMoves (κ := fun c p => S.plaque c p.2)
    (fun c => (h.isLoose.plaque_contDiff c).comp contDiff_snd)
    (fun c _ _ q hq => h.isLoose.plaque_immersion c q hq)
    (fun _ _ c c' q hq q' hq' e => h.isLoose.plaque_injective c c' q hq q' hq' e)
    (O := univ ×ˢ U) (isOpen_univ.prod hU)
    (fun c _ _ q hq => ⟨mem_univ _, h.subset (plaque_mem_shapePoints c hq)⟩) hμ
  obtain ⟨T', hT, hT'⟩ := h.exists_moved hG fun τ x hx => mem_of_isMove hG
    (fun z hz => hfix τ 0 (left_mem_Icc.2 zero_le_one) z fun hzU => hz hzU.2) (h.subset hx)
  refine ⟨T', _, hT, hT', fun c q hq => ?_⟩
  change G 1 0 (S.plaque c q) ∉ A
  rw [hsq c 0 (left_mem_Icc.2 zero_le_one) q hq]
  exact hball c _ (hsmall c q hq)

end IsSpaceShape

end LatticeConjectures.Skein
