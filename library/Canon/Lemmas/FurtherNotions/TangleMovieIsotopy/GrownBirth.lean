/-
The birth of a circle beside a link, with frames.
-/
import Canon.Lemmas.BarNatan.RelabelledFrame
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.Beside.Cobordism
import Canon.Lemmas.Knot.Beside.Tracks
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.Opposite
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Grown

/-!
# The birth of a circle beside a link

A cap in space and time ends at the unit circle, and its levels are round circles.  When a circle is
born beside a link, the names of all darts and closed curves stay.  Relabellings change the names of
the darts in the frames, and nothing moves.

## Main definitions and results

* `FurtherNotions.exists_circle_birth`: the round circle, directed either way, with the cap.
* `FurtherNotions.IsLevel`: the levels of the cap.
* `FurtherNotions.tracksStatic_beside`: the names that stay when the circle is born.
* `FurtherNotions.tracksStatic_frame`, `FurtherNotions.isRealizedBy_frame`,
  `FurtherNotions.isRealizedBy_symm_frame`: frames with other names.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- The unit circle of the plane, which runs counterclockwise if `b` is true, with the cap that ends
there. -/
theorem exists_circle_birth (b : Bool) :
    ∃ (K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode)
      (S : LinkCobordism (unlink 0) K.link), K.n = 1 ∧
        (∀ i θ, K.diagram i θ = !₂[Real.cos θ, if b then Real.sin θ else -Real.sin θ]) ∧
          S.carrier = capCarrier := by
  obtain ⟨L, S, hL, hS⟩ : ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (S : LinkCobordism (unlink 0) L),
      (∀ i θ, L i θ = !₂[Real.cos θ, if b then Real.sin θ else -Real.sin θ, 0]) ∧
        S.carrier = capCarrier := by
    cases b
    · obtain ⟨S, hS, -⟩ := LinkCobordism.exists_of_eq (K₁ := unknot.reverse)
        (Link.ext fun i => i.elim0 : (unlink 0).reverse = unlink 0) rfl capCobordism.opposite
      refine ⟨_, S, fun i θ => ?_, hS⟩
      show unknotCurve (-θ) = _
      rw [unknotCurve, Real.cos_neg, Real.sin_neg]
      rfl
    · exact ⟨unknot, capCobordism, fun i θ => rfl, rfl⟩
  have h2 : ∀ i θ, L i θ 2 = 0 := fun i θ => by rw [hL]; rfl
  obtain ⟨c, p, m⟩ := PD.presents_of_numCrossings_eq_zero
    (OrientedTangleDiagram.circles 1 fun _ => b).toCode.1
    (OrientedTangleDiagram.circles 1 fun _ => b).toCode.2 _ rfl rfl
    (PlaneDiagram.crossings_ofLinkInjective L (vertProj_deriv_ne_zero_of_flat L h2)
      (sameParam_of_vertProj_eq_of_flat L h2))
  exact ⟨⟨1, L, _, PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, c, p, m,
    (finCongr m.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩, S, rfl,
    fun i θ => (congrArg vertProj (hL i θ)).trans (by ext k; fin_cases k <;> rfl), hS⟩

/-- The point `x` lies on the flat round circle about the axis whose radius has the square `a`. -/
def IsLevel (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop := x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = a

theorem capProfile_le (t : ℝ) : capProfile t ≤ 2 := by
  rcases le_total t 1 with h | h
  · exact capProfile_le_two h
  · rw [capProfile_of_ge (by linarith)]
    norm_num

theorem norm_vertProj_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖vertProj x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vertProj, Fin.sum_univ_two]

theorem IsLevel.mem_vertCylinder {a : ℝ} (ha : a ≤ 2) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : IsLevel a x) : x ∈ vertCylinder (Metric.closedBall 0 2) := by
  show vertProj x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  rw [mem_closedBall_zero_iff]
  by_contra h
  nlinarith [norm_vertProj_sq x, hx.2, norm_nonneg (vertProj x)]

/-! ### Names beside a new circle -/

section Birth

variable {b : Bool} {P Q : OrientedTangleDiagram []} {r : Fin P.regions} (G : Grown b P Q r)
  {Z : Frame P.toCode} {K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode}
  (h : K.diagram.Apart Z.diagram)

/-- With a circle beside it, a frame shows all that it showed without. -/
theorem tracksStatic_beside {s : Knot.MovieStep P.toCode Q.toCode}
    (hd : ∀ x y, s.dart x y ↔ y = G.dart x)
    (hl : ∀ l l', s.loop l l' ↔ l' = G.loop (.inr l)) (hld : ∀ l y, ¬ s.loopDart l y)
    (hdl : ∀ x l', ¬ s.dartLoop x l') : TracksStatic Z (K.beside G.codeUnion Z h) s := by
  have hdart : ∀ y : Q.toCode.1.Dart, ∃ x, G.codeUnion.dart (.inr x) = y := fun y => by
    obtain ⟨a | x, hx⟩ := G.codeUnion.dart.surjective y
    · exact (show Fin 0 from a.1).elim0
    · exact ⟨x, hx⟩
  refine ⟨fun x y => ?_, fun l l' => ?_, fun l y => ?_, fun x l' => ?_⟩
  · obtain ⟨x', rfl⟩ := hdart y
    rw [hd, Frame.beside_dartPoint_inr, Frame.beside_dartDir_inr]
    constructor
    · intro h
      obtain rfl : x' = x := Sum.inr_injective (G.codeUnion.dart.injective h)
      exact ⟨rfl, SameRay.refl _⟩
    · rintro ⟨h1, h2⟩
      rw [Z.dart_ext_sameRay h1 h2]
      rfl
  · rw [hl]
    obtain ⟨j | j, rfl⟩ := G.codeUnion.loop.surjective l'
    · rw [Frame.beside_range_loop_inl]
      refine iff_of_false (fun e => ?_) fun e => ?_
      · exact nomatch G.loop.injective e
      · obtain ⟨t, ht⟩ := e.symm ▸ mem_range_self (f := K.diagram (K.loop j)) 0
        exact h _ _ _ _ ht.symm
    · rw [Frame.beside_range_loop_inr]
      constructor
      · intro e
        rw [Sum.inr_injective (G.loop.injective e)]
      · intro e
        rw [Z.loop_ext_range e]
        rfl
  · obtain ⟨x', rfl⟩ := hdart y
    rw [Frame.beside_strand_inr]
    exact iff_of_false (hld _ _) fun ⟨z, h1, h2⟩ =>
      disjoint_left.1 (Z.disjoint_loop_strand l x') h1 h2
  · obtain ⟨j | j, rfl⟩ := G.codeUnion.loop.surjective l'
    · rw [Frame.beside_range_loop_inl]
      refine iff_of_false (hdl _ _) ?_
      rintro ⟨z, hz, t, rfl⟩
      obtain ⟨θ, hθ⟩ := Z.strand_subset_range x hz
      exact h _ _ _ _ hθ.symm
    · rw [Frame.beside_range_loop_inr]
      exact iff_of_false (hdl _ _) fun ⟨z, h1, h2⟩ =>
        disjoint_left.1 (Z.disjoint_loop_strand j x) h2 h1

end Birth

/-! ### Frames with other names -/

section Frames

variable {X X' Y Y' : OrientedTangleDiagram []} {eX : Fin X.numCrossings ≃ Fin X'.numCrossings}
  {rX : Fin X.numCrossings → Fin 4} {πX : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
  {eY : Fin Y.numCrossings ≃ Fin Y'.numCrossings} {rY : Fin Y.numCrossings → Fin 4}
  {πY : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops} (hX : X.IsRelabelling X' eX rX πX)
  (hY : Y.IsRelabelling Y' eY rY πY) {F : Frame X.toCode} {G : Frame Y.toCode}

/-- What two frames have in common, with other names. -/
theorem tracksStatic_frame {s : Knot.MovieStep X.toCode Y.toCode} (hs : TracksStatic F G s)
    (t : Knot.MovieStep X'.toCode Y'.toCode)
    (hd : ∀ d d', t.dart (hX.mapDart d) (hY.mapDart d') ↔ s.dart d d')
    (hl : ∀ j j', t.loop (πX j) (πY j') ↔ s.loop j j')
    (hld : ∀ j d', t.loopDart (πX j) (hY.mapDart d') ↔ s.loopDart j d')
    (hdl : ∀ d j', t.dartLoop (hX.mapDart d) (πY j') ↔ s.dartLoop d j') :
    TracksStatic (hX.frame F) (hY.frame G) t := by
  have hp : ∀ {X X' : OrientedTangleDiagram []} {e r π} (h : X.IsRelabelling X' e r π)
      (F : Frame X.toCode) (d), (h.frame F).dartPoint (h.mapDart d) = F.dartPoint d ∧
        (h.frame F).dartDir (h.mapDart d) = F.dartDir d ∧
          (h.frame F).strand (h.mapDart d) = F.strand d := fun h F d => by
    unfold Frame.dartPoint Frame.dartDir Frame.strand
    rw [h.frame_comp, h.frame_par, h.out_mapDart]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    obtain ⟨d', rfl⟩ := hY.mapDart_surjective d'
    rw [hd, h1, (hp hX F d).1, (hp hX F d).2.1, (hp hY G d').1, (hp hY G d').2.1]
  · obtain ⟨j, rfl⟩ := πX.surjective j
    obtain ⟨j', rfl⟩ := πY.surjective j'
    refine (hl j j').trans ((h2 j j').trans ?_)
    rw [hX.frame_loop, hY.frame_loop]
    exact Iff.rfl
  · obtain ⟨j, rfl⟩ := πX.surjective j
    obtain ⟨d', rfl⟩ := hY.mapDart_surjective d'
    refine (hld j d').trans ((h3 j d').trans ?_)
    rw [hX.frame_loop, (hp hY G d').2.2]
    exact Iff.rfl
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    obtain ⟨j', rfl⟩ := πY.surjective j'
    refine (hdl d j').trans ((h4 d j').trans ?_)
    rw [hY.frame_loop, (hp hX F d).2.2]
    exact Iff.rfl

/-- The product cobordism realises a relabelling, to the frame with other names. -/
theorem isRealizedBy_frame (F : Frame X.toCode) :
    (BarNatan.MovieStep.relabel eX rX πX hX).toKnot.IsRealizedBy F (hX.frame F)
      (LinkCobordism.cylinder F.link) :=
  F.isIsotopyStep_rename hX.isIsoVia hX.out_dartEquiv πX
    (s := (BarNatan.MovieStep.relabel eX rX πX hX).toKnot)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => id) fun _ _ => id

/-- The product cobordism realises a relabelling, from the frame with the earlier names. -/
theorem isRealizedBy_symm_frame (F : Frame X'.toCode) :
    (BarNatan.MovieStep.relabel eX rX πX hX).toKnot.IsRealizedBy (hX.symm.frame F) F
      (LinkCobordism.cylinder F.link) := by
  have key : ∀ (g : X'.toCode.1.Dart → X'.toCode.1.Dart)
      (p : Fin X'.toCode.1.loops ≃ Fin X'.toCode.1.loops)
      (hm : X'.toCode.1.IsMarking X'.toCode.2 F.diagram (fun d => F.comp (g d))
        fun d => F.par (g d)),
      (∀ d, g d = d) → (∀ l, p l = l) →
      (BarNatan.MovieStep.relabel eX rX πX hX).toKnot.IsRealizedBy (hX.symm.frame F) (F.pull g p hm)
        (LinkCobordism.cylinder F.link) →
      (BarNatan.MovieStep.relabel eX rX πX hX).toKnot.IsRealizedBy (hX.symm.frame F) F
        (LinkCobordism.cylinder F.link) := by
    intro g p hm hg hp h
    obtain rfl : g = id := funext hg
    obtain rfl : p = Equiv.refl _ := Equiv.ext hp
    exact h
  refine key _ (πX.symm.trans πX) (hX.frame (hX.symm.frame F)).isMarking (fun d => ?_) (fun l => ?_)
    (isRealizedBy_frame hX (hX.symm.frame F))
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    exact (congrArg hX.symm.isIsoVia.dartEquiv.symm
      (hX.isIsoVia.dartEquiv.symm_apply_apply d)).trans
        ((Equiv.symm_apply_eq _).2 (hX.mapDart_symm d).symm)
  · exact πX.apply_symm_apply l

end Frames

end FurtherNotions
