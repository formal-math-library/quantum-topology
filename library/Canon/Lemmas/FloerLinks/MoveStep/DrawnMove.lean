import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps
import Canon.Lemmas.FloerLinks.MoveStep.StepShape
import Canon.Lemmas.FloerLinks.PlanarStep.Motion

/-!
# Drawings of the two sides of a move

Two links whose diagrams differ by a positive Reidemeister move in a round disc are moved by a
shrinking of the disc and reparametrized until tight polygons of both fit the disc.  A map of the
move between redrawings of the two diagrams, with the moves undone in the charts, belongs to
drawings of the links themselves.

## Main definitions

* `FloerLinks.MoveStep.drawnLink`: a drawn diagram on a link, as a drawn link.

## Main results

* `FloerLinks.MoveStep.exists_draws_move`: the drawings, with a map of the move.
-/

noncomputable section

open Set FoamCat Knot
open scoped Manifold ContDiff

open Diagram (PlaneDiagram vertProj IsCircleReparam)
open FloerLinks.Picture (toPlane polygonShadows IsDrawable)
open FloerLinks.PlanarStep (planeHomeo)

namespace FloerLinks.MoveStep

variable {N : ℕ} {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

namespace DiscShrink

/-- The inverse of a shrinking, in pairs of coordinates. -/
def back (K : DiscShrink c r) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  planeHomeo.symm.trans (K.map.symm.trans planeHomeo)

/-- The inverse at a point. -/
theorem back_toPlane (K : DiscShrink c r) (y : EuclideanSpace ℝ (Fin 2)) :
    K.back (toPlane y) = toPlane (K.map.symm y) := by
  show planeHomeo (K.map.symm (planeHomeo.symm (planeHomeo y))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The inverse moves no point of the disc out of its image. -/
theorem roundDisc_subset_image_back (K : DiscShrink c r) (hr : 0 < r) :
    roundDisc (toPlane c) r ⊆ K.back '' roundDisc (toPlane c) r := by
  intro y hy
  obtain ⟨x, rfl⟩ : ∃ x, toPlane x = y := ⟨!₂[y.1, y.2], rfl⟩
  refine ⟨toPlane (K.map x), (toPlane_mem_roundDisc hr).1.2 ?_, ?_⟩
  · exact K.mem_closedBall x ((toPlane_mem_roundDisc hr).1.1 hy)
  · rw [back_toPlane, Homeomorph.symm_apply_apply]

/-- If nothing far from the disc moves, the image of the disc is not much larger. -/
theorem image_back_subset_roundDisc (K : DiscShrink c r) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hK : ∀ y, r + ε < dist y c → K.map y = y) :
    K.back '' roundDisc (toPlane c) r ⊆ roundDisc (toPlane c) (r + ε) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, toPlane (K.map y) = x :=
    ⟨K.map.symm !₂[x.1, x.2], by rw [Homeomorph.apply_symm_apply]; rfl⟩
  rw [back_toPlane, Homeomorph.symm_apply_apply]
  have hy := (toPlane_mem_roundDisc hr).1.1 hx
  refine (toPlane_mem_roundDisc (by positivity)).1.2 (not_lt.1 fun hlt => ?_)
  rw [hK y hlt] at hy
  linarith

/-- What draws a moved link draws the link, the shrinking undone in the chart. -/
theorem draws_back (K : DiscShrink c r) {P : PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : P.IsProjectionOf L) {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hD : Draws D (K.link hP) h) : Draws D L (h.trans K.back) := by
  obtain ⟨⟨ψ, hψ⟩, -, comp, u, h1, h2, h3, h4⟩ := hD
  obtain ⟨G, hG, hG0, hG1⟩ := K.exists_isotopy
  have hproj : ∀ i t, planeProj (L i t) = K.back (planeProj (K.link hP i t)) := fun i t => by
    rw [← PlanarStep.planeHomeo_vertProj, ← PlanarStep.planeHomeo_vertProj, K.link_apply,
      K.vertProj_moveSpace]
    exact ((K.back_toPlane _).trans (congrArg toPlane (K.map.symm_apply_apply _))).symm
  have hinj : ∀ {i j s t}, K.link hP i s = K.link hP j t → L i s = L j t := fun {i j s t} he => by
    rw [K.link_apply, K.link_apply] at he
    refine Diagram.eq_of_vertProj_eq_of_apply_two_eq (K.map.injective ?_) ?_
    · rw [← K.vertProj_moveSpace, ← K.vertProj_moveSpace, he]
    · rw [← K.moveSpace_two (L i s), he, K.moveSpace_two]
  refine ⟨⟨⟨fun t => (ψ.toFun t).trans (planeHomeo.symm.trans ((G t).trans planeHomeo)), ?_, ?_⟩,
    fun x => ?_⟩, ⟨P, hP⟩, comp, u, fun e => ⟨(h1 e).1, (h1 e).2.1, fun s hs => ?_⟩,
    fun e e' he => hinj (h2 e e' he), fun i θ => ?_, fun x s hs s' hs' he => ?_⟩
  · exact planeHomeo.continuous.comp (hG.comp (continuous_fst.prodMk
      (planeHomeo.symm.continuous.comp ψ.2.1)))
  · intro x
    show planeHomeo (G 0 (planeHomeo.symm (ψ.1 0 x))) = x
    rw [hG0, Homeomorph.apply_symm_apply, ψ.2.2]
  · show planeHomeo (G 1 (planeHomeo.symm (ψ.toFun 1 x))) =
      planeHomeo (K.map.symm (planeHomeo.symm (h x)))
    rw [hG1, hψ]
  · rw [hproj, (h1 e).2.2 s hs]
    rfl
  · obtain ⟨e, s, hs, he⟩ := h3 i θ
    exact ⟨e, s, hs, hinj he⟩
  · simpa [K.moveSpace_two] using h4 x s hs s' hs' he

end DiscShrink

/-- The diagrams of a positive step differ on arcs in the disc of the move. -/
theorem exists_isMoveArcs {F D : PlaneDiagram n}
    (hkind : (∃ i a b u v, F.AddsKink D c r i a b u v ∨ D.AddsKink F c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.AddsBigon D c r i j a b a' b' p q ∨
        D.AddsBigon F c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          CyclicThird.IsPositiveTriangle F i j k x y z) :
    ∃ (a : ℕ) (I : Fin a → Fin n) (lo hi : Fin a → ℝ), IsMoveArcs ![F, D] c r I lo hi := by
  rcases hkind with ⟨i, a, b, u, v, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h, hb⟩
  · exact ⟨_, _, _, _, exists_isMoveArcs_kink h⟩
  · exact ⟨_, _, _, _, (exists_isMoveArcs_kink h).swap (by norm_num)⟩
  · exact ⟨_, _, _, _, exists_isMoveArcs_bigon h⟩
  · exact ⟨_, _, _, _, (exists_isMoveArcs_bigon h).swap (by norm_num)⟩
  · exact ⟨_, _, _, _, exists_isMoveArcs_triangle h hb⟩

/-- The two links of a move are drawn, the shrinking and the change of parameters undone in the
charts, by diagrams with a map of the move in a disc whose image covers that of the move and is as
little larger as we like. -/
theorem exists_draws_move (hmaps : MovePlacement.HasMoveMaps N) {a : ℕ} {P : Fin 2 → PlaneDiagram n}
    {L : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : ∀ e, (P e).IsProjectionOf (L e)) {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
    (hA : IsMoveArcs P c r I lo hi) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E E' : GlFoam.DrawnDiagram) (U : Set (ℝ × ℝ)) (χ χ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      (E.IsUncoloured ∧ E'.IsUncoloured) ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      Draws E (L 0) χ ∧ Draws E' (L 1) χ' ∧ EqOn χ χ' (interior U)ᶜ ∧
      roundDisc (toPlane c) r ⊆ χ '' U ∧ χ '' U ⊆ roundDisc (toPlane c) (r + ε) ∧
      ∃ f : GradedChainMap N E E' 0, IsReidemeisterMap U f := by
  obtain ⟨K, lo', hi', hA', htr, hfar⟩ := hA.exists_transversal hε
  obtain ⟨φ, hφ, K₀, lo'', hi'', hA'', hnod, htr'⟩ := hA'.exists_nodal
  set R : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun e => reparamLink (K.link (hP e)) φ hφ with hR
  have hPR : ∀ e, (reparamDiagram (K.diagram (P e)) φ hφ).IsProjectionOf (R e) := fun e =>
    isProjectionOf_reparamLink (K.isProjectionOf_link (hP e)) φ hφ
  obtain ⟨M, v, hrim⟩ := exists_isRimPolygon hA'' hPR (fun e q =>
    ⟨(htr' e q).1 (htr q e).1, (htr' e q).2 (htr q e).2⟩) hnod
  choose m₀ M₀ δ₀ ε₀ ρ d T using hrim.tight
  have hv : ∀ e, IsDrawable (m := fun _ : Fin n => M) (v e) := fun e => (T e).isDrawable
  obtain ⟨σ, m, hag, hclean, hm⟩ := hrim.exists_numbering hA'' hPR hv
  obtain ⟨ψ, hψ, hψeq, hψimg⟩ := hrim.exists_charts hA'' hPR
  have hdraw : ∀ e, Draws (renumber (hv e).drawing (σ e)) (K.link (hP e)) ((ψ e).toFun 1) :=
    fun e => draws_renumber ((T e).draws (L := K.link (hP e)) (K.isProjectionOf_link (hP e))
      (τ := φ) (fun i => (hφ i).1.continuous) (fun i => (hφ i).strictMono) (fun i => (hφ i).2.1)
      (ψ e) fun i θ => by
        rw [hψ, ← PlanarStep.planeHomeo_vertProj]
        exact congrArg toPlane ((hPR e).1 i θ)) (σ e)
  have hr := hA.pair.pos
  obtain ⟨E, E', ρ', h, h', -, ⟨hap, hap'⟩, -, hE, hE', hhh, himg, f, hf⟩ :=
    hmaps _ _ (toPlane c) r m hr hag (crossingsApart_renumber (hv 0).drawing_apart _)
      (crossingsApart_renumber (hv 1).drawing_apart _) (hclean 0)
      (hrim.touchesRimAtEnds_drawing hA'' (hv 0)) (hrim.touchesRimAtEnds_drawing hA'' (hv 1))
      (hrim.isStepShape hA'' hPR hag hm)
  obtain ⟨_, _, _, hag', -⟩ := id hf
  have hcov : ⇑((h.trans ((ψ 0).toFun 1)).trans K.back) '' roundDisc (toPlane c) ρ' =
      K.back '' roundDisc (toPlane c) r := by
    rw [show ⇑((h.trans ((ψ 0).toFun 1)).trans K.back) = ⇑K.back ∘ ⇑((ψ 0).toFun 1) ∘ ⇑h from rfl,
      image_comp, image_comp, himg, hψimg]
  refine ⟨E, E', roundDisc (toPlane c) ρ', (h.trans ((ψ 0).toFun 1)).trans K.back,
    (h'.trans ((ψ 1).toFun 1)).trans K.back,
    ⟨hag'.2.2.2.1, hag'.2.2.2.2.1⟩, ⟨hap, hap'⟩, K.draws_back (hP 0) (hE _ _ (hdraw 0)),
    K.draws_back (hP 1) (hE' _ _ (hdraw 1)), fun x hx => ?_, ?_, ?_, f, hf⟩
  · have hxh : h x ∉ interior (roundDisc (toPlane c) r) := fun hi => hx <| by
      rw [← himg, ← h.image_interior] at hi
      exact h.injective.mem_set_image.1 hi
    show K.back ((ψ 0).toFun 1 (h x)) = K.back ((ψ 1).toFun 1 (h' x))
    rw [← hhh hx, hψeq hxh]
  · rw [hcov]
    exact K.roundDisc_subset_image_back hr
  · rw [hcov]
    exact K.image_back_subset_roundDisc hr hε hfar

/-- A drawn diagram on a link, as a drawn link. -/
def drawnLink {D : GlFoam.DrawnDiagram}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L χ) : DrawnLink :=
  ⟨D, h.1, h.2.1, n, L, χ, h.2.2⟩

end FloerLinks.MoveStep
