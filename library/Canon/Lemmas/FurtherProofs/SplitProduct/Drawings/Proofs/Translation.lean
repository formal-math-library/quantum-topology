/-
Redrawing a link by a translated diagram.
-/
import Canon.Lemmas.FloerLinks.Moved.MovedMap
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Pictures
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.Redraw

/-!
# Translated diagrams

Translating the diagram of a drawn link, the placement translating back, is a chain of short
planar events that rest on the link, and their maps compose to the isomorphism of the translation.

* `FurtherProofs.SplitProduct.isMovieMap_translated`: **the map of a translated diagram.**
-/

open Set Filter GlFoam FoamCat Knot FloerLinks
open FurtherProofs.LasagnaAlgebra (shiftPlane shiftPlane_apply translatedLink)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- Between two translations the affine map is the translation by the difference. -/
theorem between_shiftPlane (v w x : ℝ × ℝ) :
    ((shiftPlane v).between (shiftPlane w)).map x = v + (-w + x) := by
  have h := OrientedAffine.between_apply (shiftPlane v) (shiftPlane w) (-w + x)
  rwa [shiftPlane_apply, add_neg_cancel_left] at h

/-- The map to one image followed by the step to another is the map to that one. -/
theorem homMk_movedMap (A B : OrientedAffine) (D : DrawnDiagram) :
    FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨A.diagram D⟩) (A.movedMap N D) =
      CategoryTheory.CategoryStruct.comp
        (FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨B.diagram D⟩) (B.movedMap N D))
        (FoamKom.homMk (X := (⟨B.diagram D⟩ : FoamKom N)) (Y := ⟨A.diagram D⟩)
          (A.stepMap B N D)) :=
  (FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq (add_zero (0 : ℤ)).symm fun i =>
    LinearMap.ext fun x => congrArg (A.chainEquiv N D i)
      ((B.chainEquiv N D i).symm_apply_apply x).symm)).trans (FoamKom.homMk_compose _ _)

/-- The step between two short translations is a movie map of the product. -/
theorem eventually_isMovieMap_step (X : DrawnLink) (c : ℝ × ℝ) :
    ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (c, c),
      IsMovieMap N k (translatedLink X p.2) (translatedLink X p.1) (LinkCobordism.cylinder X.link)
        (((shiftPlane p.1).stepMap (shiftPlane p.2) N X.diagram).homologyMap k) := by
  obtain ⟨η, hη, h⟩ :=
    OrientedAffine.exists_isTracingMap_stepMap N X.uncoloured (shiftPlane c)
  have hball : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (c, c), ‖p.1 - c‖ < η ∧ ‖p.2 - c‖ < η := by
    refine ((continuous_fst.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds ?_)).and ((continuous_snd.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds ?_)) <;> simpa using hη
  refine hball.mono fun p ⟨ha, hb⟩ => ?_
  have hnorm : ∀ (w x : ℝ × ℝ), (shiftPlane w).map x - (shiftPlane c).map x = w - c := fun w x => by
    rw [shiftPlane_apply, shiftPlane_apply, add_sub_add_right_eq_sub]
  obtain ⟨ψ, hψ, hψ₁⟩ := h (shiftPlane p.1) (shiftPlane p.2)
    (fun e => by rw [hnorm, hnorm]; exact ⟨ha, ha⟩) fun e => by rw [hnorm, hnorm]; exact ⟨hb, hb⟩
  refine .event (X := translatedLink X p.2) (Y := translatedLink X p.1)
    (E := LinkCobordism.cylinder X.link) (Or.inl ⟨ψ, Equiv.refl _, _, fun _ => X.link,
      fun _ => (translatedLink X p.2).chart, hψ.isIsotopyMap, rfl,
      ⟨fun i => (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd,
        fun _ _ _ => Iff.rfl⟩,
      (translatedLink X p.2).chart.continuous.comp continuous_snd,
      fun _ _ => (translatedLink X p.2).draws, fun _ _ => rfl, fun x hx => ?_⟩)
    (LinkCobordism.SameFrames.refl _).isotopicB
  show X.chart (-p.2 + x) = X.chart (-p.1 + ψ.toFun 1 x)
  rw [hψ₁ hx, between_shiftPlane, neg_add_cancel_left]

/-- **The map of a translated diagram** is the isomorphism of the translation. -/
theorem isMovieMap_translated (X : DrawnLink) (v : ℝ × ℝ) :
    IsMovieMap N k X (translatedLink X v) (LinkCobordism.cylinder X.link)
      (((shiftPlane v).movedMap N X.diagram).homologyMap k) := by
  let P : ℝ × ℝ → Prop := fun w =>
    IsMovieMap N k X (translatedLink X w) (LinkCobordism.cylinder X.link)
      (((shiftPlane w).movedMap N X.diagram).homologyMap k)
  have hstep : ∀ a b : ℝ × ℝ, P a → IsMovieMap N k (translatedLink X a) (translatedLink X b)
      (LinkCobordism.cylinder X.link)
      (((shiftPlane b).stepMap (shiftPlane a) N X.diagram).homologyMap k) → P b :=
    fun a b ha hab => isMovieMap_of_homMk_eq k (X := X) (Y := translatedLink X a)
      (Z := translatedLink X b)
      (homMk_movedMap (shiftPlane b) (shiftPlane a) X.diagram)
      ha hab (LinkCobordism.isotopic_cylinder_stack _)
  have h₀ : P 0 := by
    have hA : ∀ x, (shiftPlane 0).map x = x := fun x => by rw [shiftPlane_apply, zero_add]
    exact .event (X := X) (Y := translatedLink X 0) (E := LinkCobordism.cylinder X.link)
      (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, _, fun _ => X.link, fun _ => X.chart,
        (OrientedAffine.isTracingMap_movedMap (shiftPlane 0) N X.uncoloured hA).isIsotopyMap, rfl,
        ⟨fun i => (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd,
          fun _ _ _ => Iff.rfl⟩,
        X.chart.continuous.comp continuous_snd, fun _ _ => X.draws, fun _ _ => rfl,
        fun x _ => by
          show X.chart x = X.chart (-0 + x)
          rw [neg_zero, zero_add]⟩)
      (LinkCobordism.SameFrames.refl _).isotopicB
  have hopen : ∀ a, ∀ᶠ b in 𝓝 a, (P a → P b) ∧ (P b → P a) := fun a => by
    have h := eventually_isMovieMap_step (N := N) (k := k) X a
    exact (((continuous_id.prodMk continuous_const).continuousAt (x := a)).eventually h).and
        (((continuous_const.prodMk continuous_id).continuousAt (x := a)).eventually h)
      |>.mono fun b hb => ⟨fun ha => hstep a b ha hb.1, fun hb' => hstep b a hb' hb.2⟩
  have huniv : {w | P w} = univ := IsClopen.eq_univ
    ⟨⟨isOpen_iff_eventually.2 fun a (ha : ¬ P a) =>
        (hopen a).mono fun b hb hPb => ha (hb.2 hPb)⟩,
      isOpen_iff_eventually.2 fun a (ha : P a) => (hopen a).mono fun b hb => hb.1 ha⟩ ⟨0, h₀⟩
  exact (Set.eq_univ_iff_forall.1 huniv) v

end FurtherProofs.SplitProduct
