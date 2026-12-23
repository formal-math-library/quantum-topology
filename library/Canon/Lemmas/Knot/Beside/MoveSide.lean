/-
A frame moved beside a still frame.
-/
import Canon.Lemmas.Knot.Beside.Frame
import Canon.Lemmas.Knot.Beside.Move

/-!
# A frame moved beside a still frame

When the second of two frames side by side is moved by a path of turns and translations and its
diagram never meets that of the first, the trace is a planar isotopy of the union of the frames.

## Main results

* `Knot.Frame.isPlanarIsotopy_beside_moveRight`.
-/

open scoped Manifold ContDiff
open Set Diagram

noncomputable section

namespace Knot.Frame

variable {X P W : Σ Q : PD, Q.Orientation}

/-- The second of two frames side by side, moved without meeting the first, traces a planar
isotopy. -/
theorem isPlanarIsotopy_beside_moveRight (u : CodeUnion X P W) (F : Frame X) (Z : Frame P)
    (h : F.diagram.Apart Z.diagram) {θ : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (h' : F.diagram.Apart (Z.move θ v).diagram) {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha1 : a 1 = θ) (hb1 : b 1 = v)
    (hsep : ∀ t, F.diagram.Apart (Z.move (a t) (b t)).diagram)
    (I : LinkCobordism (F.beside u Z h).link (F.beside u (Z.move θ v) h').link)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ I.carrier ↔
      x ∈ F.link.carrier ∨ x ∈ spaceMove (a t) (b t) '' Z.link.carrier) :
    IsPlanarIsotopy (F.beside u Z h) (F.beside u (Z.move θ v) h') I := by
  have hd : ∀ t i j r r', F.link i r ≠ Z.link.move (a t) (b t) j r' := fun t =>
    disjoint_of_apart (hsep t)
  set Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + Z.n) :=
    fun t => F.link.append (Z.link.move (a t) (b t)) (hd t)
  have hl : ∀ t i r, Φ t (Fin.castAdd Z.n i) r = F.link i r := fun t i r =>
    Link.append_castAdd _ _ _ i r
  have hr : ∀ t j r, Φ t (Fin.natAdd F.n j) r = spaceMove (a t) (b t) (Z.link j r) := fun t j r =>
    Link.append_natAdd _ _ _ j r
  -- coincidences in the projection are those of the first union
  have hv : ∀ t k r k' r', vertProj (Φ t k r) = vertProj (Φ t k' r') ↔
      (F.beside u Z h).diagram k r = (F.beside u Z h).diagram k' r' := by
    intro t k r k' r'
    have hF : ∀ i r, vertProj (F.link i r) = F.diagram i r := fun i r =>
      (F.isProjectionOf.1 i r).symm
    have hZ : ∀ j r, vertProj (spaceMove (a t) (b t) (Z.link j r)) =
        (Z.move (a t) (b t)).diagram j r := fun j r => ((Z.move _ _).isProjectionOf.1 j r).symm
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k' <;>
        simp only [hl, hr, hF, hZ, beside_diagram, PlaneDiagram.beside_castAdd,
          PlaneDiagram.beside_natAdd]
    · exact iff_of_false (hsep t i j' r r') (h i j' r r')
    · exact iff_of_false (fun e => hsep t i' j r' r e.symm) (fun e => h i' j r' r e.symm)
    · exact PlaneDiagram.planeRot_add_eq_iff _ _
  refine ⟨Φ, Equiv.refl _, ⟨fun k => ?_, ?_, fun k r => ?_, fun t ht x => ?_⟩,
    fun t _ => ⟨_, PlaneDiagram.isProjectionOf_beside (h := hsep t) F.isProjectionOf
      (Z.move (a t) (b t)).isProjectionOf _⟩, fun d d' => ?_, fun j j' => ?_,
    fun j d' => ⟨False.elim, fun e => comp_ne_loopComponent (F.beside u Z h) d' j e⟩,
    fun d j' => ⟨False.elim, fun e => ?_⟩⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [hl]
      exact (F.link.contDiff i).comp contDiff_snd
    · simp only [hr]
      exact contDiff_spaceMove.comp (f := fun p : ℝ × ℝ => (a p.1, b p.1, Z.link j p.2))
        ((ha.comp contDiff_fst).prodMk
          ((hb.comp contDiff_fst).prodMk ((Z.link.contDiff j).comp contDiff_snd)))
  · refine Link.ext fun k r => ?_
    show Φ 0 k r = F.link.append Z.link (disjoint_of_apart h) k r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [hl, Link.append_castAdd]
    · rw [hr, Link.append_natAdd, ha0, hb0]
      ext i
      fin_cases i <;> simp [spaceMove, Lasagna.GlTwo.turn]
  · show Φ 1 k r = F.link.append (Z.move θ v).link (disjoint_of_apart h') k r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact (hl 1 i r).trans (Link.append_castAdd _ _ _ i r).symm
    · exact ((hr 1 j r).trans (by rw [ha1, hb1]; rfl)).trans (Link.append_natAdd _ _ _ j r).symm
  · refine (hI t ht x).trans ?_
    show _ ↔ x ∈ (F.link.append (Z.link.move (a t) (b t)) (hd t)).carrier
    rw [Link.carrier_append, mem_union, Link.carrier_move]
  · show d = d' ↔ _
    rw [eq_comm, ← carriesDart_still_iff (F.beside u Z h) (F.beside u Z h)
      (Φ := fun _ => (F.beside u Z h).link) (e := Equiv.refl _)
      (fun _ _ k r => ((F.beside u Z h).isProjectionOf.1 k r).symm) (fun _ => rfl) (fun _ => rfl)
      d d']
    have hp := (F.beside u Z h).isProjectionOf.1
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun t _ =>
          and_congr ((Eq.congr (hp _ _).symm (hp _ _).symm).trans (hv t _ _ _ _).symm)
            Iff.rfl)))))))))
  · obtain ⟨x, rfl⟩ := u.loop.surjective j
    obtain ⟨y, rfl⟩ := u.loop.surjective j'
    show u.loop x = u.loop y ↔
      ((F.beside u (Z.move θ v) h').loop (u.loop y)).1 = ((F.beside u Z h).loop (u.loop x)).1
    have e : ∀ y, ((F.beside u (Z.move θ v) h').loop (u.loop y)).1 =
        ((F.beside u Z h).loop (u.loop y)).1 := by
      rintro (y | y)
      · rw [beside_loop_inl, beside_loop_inl]
        rfl
      · rw [beside_loop_inr, beside_loop_inr]
        rfl
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain rfl := u.loop.injective he
      exact e x
    · exact ((F.beside u Z h).loop.injective (Subtype.ext ((e y).symm.trans he))).symm
  · exact comp_ne_loopComponent (F.beside u Z h) d j' (by
      obtain ⟨y, rfl⟩ := u.loop.surjective j'
      rcases y with y | y
      · rw [beside_loop_inl]
        exact (beside_loop_inl u F (Z.move θ v) h' y).symm.trans e |>.symm
      · rw [beside_loop_inr]
        exact (beside_loop_inr u F (Z.move θ v) h' y).symm.trans e |>.symm)

end Knot.Frame

end
