/-
The Khovanov functor to the Burnside category of a relabelled diagram code.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Burnside.Pullback
import Canon.Lemmas.Burnside.RealizationFace
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.BurnsideFace
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Lemmas.Khovanov.SpectrumExists

/-!
# The Khovanov functor of a relabelled diagram code

A relabelling of a diagram code `D` onto a code `D'` is a bijection `e` of the crossings with a
rotation `r c` of the names of the four darts at each crossing `c`, which carries arcs to arcs
and over strands to over strands.  It identifies the cube of resolutions of `D` with that of
`D'`, the crossing `c` being the crossing `e c`.  This file shows that a Khovanov functor of
`D'` to the Burnside category, pulled back along this identification of the cubes, is a Khovanov
functor of `D`.  The realisation of a spatial refinement does not change under the
identification, so a relabelling that carries the directions of the strands has Khovanov spectra
before and after that are stably homotopy equivalent.

The identification of the cubes enters through any functor `G` between the cube categories whose
value at a vertex `v` is the vertex `v ∘ e.symm`, so that the statement applies to every
construction of that functor.

## Main results

* `Diagram.PD.IsIsoVia.isFace`: the cube of circles of `D` is a face, in fact the whole, of the
  cube of circles of `D'`.
* `Diagram.PD.IsIsoVia.sign_eq`, `Diagram.PD.IsIsoVia.card_filter_sign_eq`: a relabelling that
  carries the directions of the strands keeps the signs of the crossings.
* `KhovanovB.isBurnsideFunctor_pullback_of_isIsoVia`: the pullback of a Khovanov functor of `D'`
  is a Khovanov functor of `D`.
* `KhovanovB.exists_stablyEquivalent_of_isoCarrying`: the relabelling step of the invariance of
  the Khovanov spectra.
-/

namespace Diagram

namespace PD

namespace IsIsoVia

open KhovanovB KhovanovB.CubeRelabel

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- **The cube of a relabelled code.**  Under a relabelling of `D` onto `D'` the cube of circles
of `D` is a face of the cube of circles of `D'`, with no crossing outside the face and no
spectator circle. -/
theorem isFace (h : D.IsIsoVia D' e r) :
    CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) e (relabelState e)
      h.edgeMap ∅ where
  surj := D.circleOf_surjective
  surj' s := D'.circleOf_surjective _
  inj := e.injective
  ext_apply s c := by simp
  ext_update := relabelState_update e
  ext_off s t c' hc' := absurd (e.apply_symm_apply c') (hc' _)
  iff s x y := (h.circleOf_edgeMap_eq_iff s x y).symm
  cover s x' _ := by
    obtain ⟨x, rfl⟩ := h.edgeMap_surjective x'
    exact ⟨x, rfl⟩
  spect s w hw := absurd hw (Set.notMem_empty w)
  notMem x := Set.notMem_empty _
  marked := h.circleOf_marked_cases

/-- Under a relabelling, the circle of a state through the image of the arc at a dart is the
circle through the image of the dart. -/
theorem circleOf_edgeMap_edgeOf (h : D.IsIsoVia D' e r) (t : D.State) (x : D.Dart) :
    D'.circleOf (relabelState e t) (h.edgeMap (D.edgeOf x)) =
      D'.dartCircle (relabelState e t) (PD.relabelDart e r x) := by
  rw [h.edgeMap_edgeOf, circleOf_edgeOf]
  rfl

/-- A relabelling that carries the directions of the strands of an orientation `o` of `D` to
those of an orientation `o'` of `D'` keeps the sign of every crossing. -/
theorem sign_eq (h : D.IsIsoVia D' e r) {o : D.Orientation} {o' : D'.Orientation}
    (ho : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) (c : D.Crossing) :
    D'.sign o' (e c) = D.sign o c := by
  rw [← h.sign_mapOrientation o c]
  refine sign_congr (funext fun d' => ?_) (e c)
  obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d'
  rw [h.mapOrientation_out]
  exact ho d.1 d.2

/-- A relabelling that carries the directions of the strands keeps the number of crossings of
each sign. -/
theorem card_filter_sign_eq (h : D.IsIsoVia D' e r) {o : D.Orientation} {o' : D'.Orientation}
    (ho : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) (ε : ℤ) :
    (Finset.univ.filter fun c' => D'.sign o' c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card := by
  rw [← h.card_filter_sign o ε]
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨c, rfl⟩ := e.surjective c'
  rw [h.sign_eq ho, h.sign_mapOrientation]

end IsIsoVia

end PD

end Diagram

namespace KhovanovB

open CategoryTheory Diagram CubeRelabel

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- **The Khovanov functor of a relabelled code.**  Let `D` be relabelled onto `D'` by a
bijection `e` of the crossings that carries the directions of the strands of the orientation `o`
to those of `o'`, and let `G` be a functor from the cube of `D` to the cube of `D'` that takes
the vertex `v` to the vertex `v ∘ e.symm`.  The pullback along `G` of a Khovanov functor of
`(D', o')` for the set `J` of quantum gradings is a Khovanov functor of `(D, o)` for `J`. -/
theorem isBurnsideFunctor_pullback_of_isIsoVia (h : D.IsIsoVia D' e r) {o : D.Orientation}
    {o' : D'.Orientation} (ho : ∀ c i, o'.out (e c, i + r c) = o.out (c, i))
    (G : Burnside.Cube D.numCrossings ⥤ Burnside.Cube D'.numCrossings)
    (hG : ∀ v, (G.obj v).vertex = relabelState e v.vertex) {J : Set ℤ}
    {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D'.numCrossings))
      Burnside.FiniteSet.{0}}
    (hF' : IsBurnsideFunctor D' o' J F') : IsBurnsideFunctor D o J (Burnside.pullback G F') := by
  classical
  have hsub : ∀ a b : LocallyDiscrete (Burnside.Cube D'.numCrossings), Subsingleton (a ⟶ b) :=
    fun a b => inferInstanceAs (Subsingleton (Discrete (a.as ⟶ b.as)))
  obtain ⟨e', hedge', hlady'⟩ := hF'
  have hext : (fun s : D.State => (G.obj ⟨s⟩).vertex) = relabelState e :=
    funext fun s => hG ⟨s⟩
  have hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) e
      (fun s : D.State => (G.obj ⟨s⟩).vertex) h.edgeMap ∅ := hext ▸ h.isFace
  have hdart : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (G.obj ⟨t⟩).vertex (h.edgeMap (D.edgeOf x)) =
        D'.dartCircle (G.obj ⟨t⟩).vertex (PD.relabelDart e r x) := by
    intro t x
    rw [hG]
    exact h.circleOf_edgeMap_edgeOf t x
  refine BurnsideFace.isBurnsideFunctor_of_isFace (o' := o') (J' := J) (F' := F') hF hdart h.2.2
    false ?_ e' hedge' hlady' (fun s x => x) (fun s => Function.injective_id) ?_
    (fun {s t} f f' a => cast (congrArg (fun g => (F'.map g).carrier)
      (Subsingleton.elim (G.map f.as).toLoc f')) a) ?_ ?_ ?_ ?_ ?_
  · -- the quantum gradings
    intro s l l' hl
    have hq := CubeFace.Lift.qDegree hF hl
    have hempty : (Finset.univ.filter fun c' : Fin D'.numCrossings =>
        (∀ c, e c ≠ c') ∧ (G.obj ⟨s⟩).vertex c' = true) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun c' _ hc' => ?_
      exact hc'.1 (e.symm c') (e.apply_symm_apply c')
    rw [if_neg Set.not_nonempty_empty, hempty, Finset.card_empty, Nat.cast_zero, add_zero,
      add_zero] at hq
    have hq' : (EnhancedState.mk (G.obj ⟨s⟩).vertex l').qDegree =
        (EnhancedState.mk s l).qDegree := by
      rw [← qDegree_equivSigma, ← qDegree_equivSigma]
      exact hq
    rw [hq', h.card_filter_sign_eq ho, h.card_filter_sign_eq ho]
  · -- every generator over a state of the face is a lift
    intro s x'
    refine ⟨fun _ => ?_, fun _ => ⟨x', rfl⟩⟩
    obtain ⟨x, ℓ, hx, hl⟩ := CubeFace.exists_lift_of_state hF
      (⟨(G.obj ⟨s⟩).vertex, (e' _ x').1⟩ : ReidemeisterII.Gen D'.Circle) s rfl
    obtain ⟨s', l⟩ := x
    dsimp only at hx
    subst hx
    exact ⟨l, hl.1, hl.2.1, fun w hw => absurd hw (Set.notMem_empty w)⟩
  · intro s t f f'
    obtain rfl : (G.map f.as).toLoc = f' := Subsingleton.elim _ _
    exact fun a b hab => hab
  · intro s t f f' a
    obtain rfl : (G.map f.as).toLoc = f' := Subsingleton.elim _ _
    rfl
  · intro s t f f' a
    obtain rfl : (G.map f.as).toLoc = f' := Subsingleton.elim _ _
    rfl
  · intro s t f f' a' _ _
    obtain rfl : (G.map f.as).toLoc = f' := Subsingleton.elim _ _
    exact ⟨a', rfl⟩
  · intro s t u f g f' g' p p' hp1 hp2
    obtain rfl : (G.map f.as).toLoc = f' := Subsingleton.elim _ _
    obtain rfl : (G.map g.as).toLoc = g' := Subsingleton.elim _ _
    have hpp : p' = p := Subtype.ext (Prod.ext hp1 hp2)
    subst hpp
    have hcast : ∀ {a b : LocallyDiscrete (Burnside.Cube D'.numCrossings)} {k k' : a ⟶ b}
        (hk : k = k') (x : (F'.map k).carrier),
        Burnside.Correspondence.Hom.toEquiv (eqToHom (congrArg F'.map hk)) x =
          cast (congrArg (fun g => (F'.map g).carrier) hk) x := by
      intro a b k k' hk x
      subst hk
      rfl
    have hmc : (Burnside.pullback G F').mapComp f g =
        Burnside.compHom F' (G.map f.as) (G.map g.as) (G.map (f.as ≫ g.as))
          (G.map_comp f.as g.as).symm := Burnside.pullback_mapComp G F' f.as g.as
    have key : Burnside.Correspondence.Hom.toEquiv ((Burnside.pullback G F').mapComp f g) p' =
        cast (congrArg (fun g => (F'.map g).carrier)
            (congrArg Quiver.Hom.toLoc (G.map_comp f.as g.as).symm))
          ((F'.mapComp (G.map f.as).toLoc (G.map g.as).toLoc).toEquiv p') := by
      rw [hmc]
      exact hcast (congrArg Quiver.Hom.toLoc (G.map_comp f.as g.as).symm)
        ((F'.mapComp (G.map f.as).toLoc (G.map g.as).toLoc).toEquiv p')
    rw [key, cast_cast, cast_eq]

/-- **The Khovanov spectra of a relabelled diagram.**  If the oriented diagram `Y` is the
oriented diagram `X` relabelled, the directions of the strands being carried along, then in
every quantum grading `j` some Khovanov spectrum of `X` is stably homotopy equivalent to some
Khovanov spectrum of `Y`: the realisation of a spatial refinement of a Khovanov functor of `Y`,
and the realisation of its pullback along the renumbering of the crossings. -/
theorem exists_stablyEquivalent_of_isoCarrying {X Y : Σ D : PD, D.Orientation}
    (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out) (j : ℤ) :
    ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T := by
  obtain ⟨hl, e, r, h1, h2, h3⟩ := h
  have hvia : X.1.IsIsoVia Y.1 e r := ⟨hl, h1, h2⟩
  obtain ⟨F', hF'⟩ := exists_isBurnsideFunctor Y.1 Y.2 {j}
  obtain ⟨R'⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F'
    Y.1.numCrossings le_rfl
  have hG : ∀ v, ((Burnside.Cube.face e.toEmbedding fun _ => false).obj v).vertex =
      relabelState e v.vertex := by
    intro v
    funext i
    have hi := Burnside.Cube.face_obj_apply e.toEmbedding (fun _ => false) v (e.symm i)
    rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at hi
    exact hi
  refine ⟨_, _, ⟨_, isBurnsideFunctor_pullback_of_isIsoVia hvia h3 _ hG hF', _,
    R'.pullback (Burnside.Cube.face e.toEmbedding fun _ => false), rfl⟩,
    ⟨F', hF', _, R', rfl⟩, ?_⟩
  rw [← hvia.card_filter_sign_eq h3 (-1)]
  exact (R'.pullback_face_equiv_realization_stablyEquivalent e _).suspend _

end KhovanovB
