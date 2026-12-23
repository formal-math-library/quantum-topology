/-
Moving two frames side by side, with their order exchanged.
-/
import Canon.Lemmas.Knot.Beside.Move
import Canon.Lemmas.Knot.Beside.Union

/-!
# Motions of frames side by side

A path of turns and translations carries two frames side by side to the two moved frames, and one
may list these in either order: the track of the path is a planar isotopy from the union to the
union of the moved frames with the parts exchanged.  A half turn exchanges the two sides of the
plane `x₀ = 0`.

## Main results

* `Knot.Frame.isPlanarIsotopy_move_of_link_eq`: the moved frame may be numbered differently.
* `Knot.Frame.isPlanarIsotopy_beside_move_swap`: two frames moved and exchanged.
* `Knot.spaceMove_pi_apply_zero`: a half turn changes the sign of the first coordinate.
-/

open scoped Manifold ContDiff Topology
open Set Diagram

noncomputable section

namespace Knot

variable {X P W : Σ Q : PD, Q.Orientation}

/-- A half turn about the axis of projection changes the sign of the first coordinate. -/
theorem spaceMove_pi_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    spaceMove Real.pi 0 x 0 = -x 0 := by
  simp [spaceMove, Lasagna.GlTwo.turn]

/-- Diagrams that are apart stay apart when they are moved together. -/
theorem _root_.Diagram.PlaneDiagram.Apart.moved {m n : ℕ} {D : PlaneDiagram m}
    {E : PlaneDiagram n} (h : D.Apart E) (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (D.moved θ w).Apart (E.moved θ w) :=
  fun i j s t e => h i j s t ((PlaneDiagram.planeRot_add_eq_iff θ w).1 e)

/-- The track of a path of motions is a planar isotopy to every frame that has the moved link in
some numbering, with the darts and free loops placed as in the moved frame. -/
theorem Frame.isPlanarIsotopy_move_of_link_eq (F G : Frame X) (e : Fin F.n ≃ Fin G.n) {θ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hlink : ∀ i r, G.link (e i) r = spaceMove θ v (F.link i r))
    (hcomp : ∀ d, G.comp d = e (F.comp d)) (hpar : ∀ d, G.par d = F.par d)
    (hloop : ∀ j, (G.loop j : Fin G.n) = e (F.loop j))
    {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha1 : a 1 = θ) (hb1 : b 1 = v)
    (I : LinkCobordism F.link G.link)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ I.carrier ↔
      x ∈ spaceMove (a t) (b t) '' F.link.carrier) :
    IsPlanarIsotopy F G I := by
  refine ⟨fun t => F.link.move (a t) (b t), e, ⟨fun i => ?_, ?_, fun i r => ?_,
    fun t ht x => ?_⟩, fun t _ => ⟨_, F.isProjectionOf_move (a t) (b t)⟩, fun d d' => ?_,
    fun j j' => ?_, fun j d' => ⟨False.elim, fun h => ?_⟩, fun d j' => ⟨False.elim, fun h => ?_⟩⟩
  · exact contDiff_spaceMove.comp (f := fun p : ℝ × ℝ => (a p.1, b p.1, F.link i p.2))
      ((ha.comp contDiff_fst).prodMk
        ((hb.comp contDiff_fst).prodMk ((F.link.contDiff i).comp contDiff_snd)))
  · refine Link.ext fun i r => ?_
    show spaceMove (a 0) (b 0) (F.link i r) = _
    rw [ha0, hb0]
    ext k
    fin_cases k <;> simp [spaceMove, Lasagna.GlTwo.turn]
  · show spaceMove (a 1) (b 1) (F.link i r) = G.link (e i) r
    rw [ha1, hb1, hlink]
  · rw [hI t ht x, Link.carrier_move]
  · show d = d' ↔ _
    rw [eq_comm, ← F.carriesDart_move_iff θ v (a := a) (b := b) d d']
    simp only [CarriesDart, Frame.move_comp, Frame.move_par, hcomp, hpar,
      EmbeddingLike.apply_eq_iff_eq]
    rfl
  · constructor
    · rintro rfl
      exact hloop j
    · intro h
      exact (F.loop.injective (Subtype.ext (e.injective ((hloop j').symm.trans h)))).symm
  · exact F.comp_ne_loopComponent d' j (e.injective ((hcomp d').symm.trans h))
  · exact F.comp_ne_loopComponent d j' (e.injective ((hloop j').symm.trans h)).symm

/-- **Two frames side by side, moved and exchanged**: the track of a path of motions from their
union is a planar isotopy to the union of the moved frames in the other order. -/
theorem Frame.isPlanarIsotopy_beside_move_swap (u : CodeUnion X P W) (F : Frame X) (Z : Frame P)
    (h : F.diagram.Apart Z.diagram) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (h' : (Z.move θ v).diagram.Apart (F.move θ v).diagram)
    {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha1 : a 1 = θ) (hb1 : b 1 = v)
    (I : LinkCobordism (F.beside u Z h).link
      ((Z.move θ v).beside u.swap (F.move θ v) h').link)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ I.carrier ↔
      x ∈ spaceMove (a t) (b t) '' (F.beside u Z h).link.carrier) :
    IsPlanarIsotopy (F.beside u Z h) ((Z.move θ v).beside u.swap (F.move θ v) h') I := by
  refine isPlanarIsotopy_move_of_link_eq _ _ (swapEquiv F.n Z.n) (θ := θ) (v := v)
    (fun k r => ?_) ?_ ?_ ?_ ha hb ha0 hb0 ha1 hb1 I hI
  · show (Z.move θ v).link.append (F.move θ v).link (disjoint_of_apart h') (swapEquiv F.n Z.n k) r =
      spaceMove θ v (F.link.append Z.link (disjoint_of_apart h) k r)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [swapEquiv_castAdd, Link.append_castAdd]
      exact (Link.append_natAdd _ _ _ _ _).trans (Link.move_apply _ _ _ _ _)
    · rw [swapEquiv_natAdd, Link.append_natAdd]
      exact (Link.append_castAdd _ _ _ _ _).trans (Link.move_apply _ _ _ _ _)
  · intro d
    show besideComp u.swap (Z.move θ v) (F.move θ v) d = swapEquiv F.n Z.n (besideComp u F Z d)
    obtain ⟨w, i⟩ := d
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · rw [besideComp_inl, swapEquiv_castAdd]
      exact besideComp_inr u.swap (Z.move θ v) (F.move θ v) c i
    · rw [besideComp_inr, swapEquiv_natAdd]
      exact besideComp_inl u.swap (Z.move θ v) (F.move θ v) c i
  · intro d
    show besidePar u.swap (Z.move θ v) (F.move θ v) d = besidePar u F Z d
    obtain ⟨w, i⟩ := d
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · rw [besidePar_inl]
      exact besidePar_inr u.swap (Z.move θ v) (F.move θ v) c i
    · rw [besidePar_inr]
      exact besidePar_inl u.swap (Z.move θ v) (F.move θ v) c i
  · intro j
    obtain ⟨a | a, rfl⟩ := u.loop.surjective j
    · exact (beside_loop_inr u.swap (Z.move θ v) (F.move θ v) h' a).trans
        ((congrArg (swapEquiv F.n Z.n) (beside_loop_inl u F Z h a)).trans
          (swapEquiv_castAdd _)).symm
    · exact (beside_loop_inl u.swap (Z.move θ v) (F.move θ v) h' a).trans
        ((congrArg (swapEquiv F.n Z.n) (beside_loop_inr u F Z h a)).trans
          (swapEquiv_natAdd _)).symm

end Knot

end
