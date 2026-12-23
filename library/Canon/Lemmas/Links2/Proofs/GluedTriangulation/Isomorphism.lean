/-
Isomorphisms of gluings of tetrahedra: those of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.PartiallyIdeal
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Iso

/-!
# Isomorphisms of gluings

An isomorphism `Canon.TetrahedralGluing.Iso` keeps the numbers of the vertices of each tetrahedron
and the truncated corners. An official isomorphism of gluings may renumber the vertices, and has no
truncated corners to keep. So gluings whose corners are all of one kind are isomorphic in the
official sense exactly when a renumbering of the first is isomorphic to the second in the sense of
the proofs.

## Main definitions

* `Published2.Links.GluedTriangulation.renumber`: a gluing with the vertices renumbered.

## Main results

* `Published2.Links.GluedTriangulation.isIso_of_iso`: an isomorphism of the proofs is an official
  one.
* `Published2.Links.GluedTriangulation.isIso_iff_exists_iso`: the official relation in terms of the
  isomorphisms of the proofs.
-/

namespace Published2.Links.GluedTriangulation

open Equiv

variable (T : Canon.TetrahedralGluing) (π : T.Tetrahedron → Perm (Fin 4))

/-- The face that becomes the face `f` when the vertex `a` of each tetrahedron `t` is renumbered as
`π t a`. -/
def oldFace (f : T.Tetrahedron × Fin 4) : T.Tetrahedron × Fin 4 := (f.1, (π f.1).symm f.2)

/-- The face that the face `f` becomes when the vertex `a` of each tetrahedron `t` is renumbered as
`π t a`. -/
def newFace (f : T.Tetrahedron × Fin 4) : T.Tetrahedron × Fin 4 := (f.1, π f.1 f.2)

variable {T} in
theorem oldFace_newFace (f : T.Tetrahedron × Fin 4) : oldFace T π (newFace T π f) = f :=
  Prod.ext rfl ((π f.1).symm_apply_apply f.2)

variable {T} in
theorem newFace_oldFace (f : T.Tetrahedron × Fin 4) : newFace T π (oldFace T π f) = f :=
  Prod.ext rfl ((π f.1).apply_symm_apply f.2)

/-- The gluing `T` with the vertex `a` of each tetrahedron `t` renumbered as `π t a`. -/
@[reducible]
def renumber : Canon.TetrahedralGluing where
  Tetrahedron := T.Tetrahedron
  partner f := newFace T π (T.partner (oldFace T π f))
  vertexMap f :=
    (π f.1).symm.trans ((T.vertexMap (oldFace T π f)).trans (π (T.partner (oldFace T π f)).1))
  partner_partner f := by rw [oldFace_newFace, T.partner_partner, newFace_oldFace]
  partner_ne f h := T.partner_ne (oldFace T π f) (by rw [← oldFace_newFace π (T.partner _), h])
  vertexMap_opposite f := congrArg (π _) (T.vertexMap_opposite (oldFace T π f))
  vertexMap_partner f := by
    rw [oldFace_newFace, T.vertexMap_partner, T.partner_partner]
    rfl
  IsIdealCorner t v := T.IsIdealCorner t ((π t).symm v)
  isIdealCorner_glue f v hv := by
    have := T.isIdealCorner_glue (oldFace T π f) ((π f.1).symm v)
      fun h => hv ((π f.1).symm.injective h)
    simpa [newFace, oldFace] using this

variable {T} {T' : Canon.TetrahedralGluing}

/-- An isomorphism `Canon.TetrahedralGluing.Iso` is an official isomorphism that renumbers no
vertices. -/
theorem isIso_of_iso (f : T.Iso T') : (pairing T).IsIso (pairing T') :=
  ⟨f.tetrahedron, 1, fun x => ⟨f.partner_apply x.1 x.2, by
    simpa using f.vertexMap_apply x.1 x.2⟩⟩

/-- **The official isomorphisms of gluings `TetrahedralGluing.IsIso` are the isomorphisms
`Canon.TetrahedralGluing.Iso` after a renumbering of the vertices**: for gluings whose corners are
all truncated, or all not truncated, the two face pairings are isomorphic exactly when some
renumbering of the first gluing is isomorphic to the second by a map that keeps the numbers. -/
theorem isIso_iff_exists_iso
    (h : ∀ t v t' v', T.IsIdealCorner t v ↔ T'.IsIdealCorner t' v') :
    (pairing T).IsIso (pairing T') ↔ ∃ π, Nonempty ((renumber T π).Iso T') := by
  constructor
  · rintro ⟨e, π, he⟩
    refine ⟨π, ⟨⟨e, fun t i => ?_, fun t i => ?_, fun t v => (h _ _ _ _).symm⟩⟩⟩
    · have := (he (oldFace T π (t, i))).1
      simpa [oldFace, newFace] using this
    · have := (he (oldFace T π (t, i))).2
      rw [show (e (oldFace T π (t, i)).1, π (oldFace T π (t, i)).1 (oldFace T π (t, i)).2) =
        (e t, i) from Prod.ext rfl ((π t).apply_symm_apply i)] at this
      exact this
  · rintro ⟨π, ⟨f⟩⟩
    refine ⟨f.tetrahedron, π, fun x => ⟨?_, ?_⟩⟩
    · have := f.partner_apply x.1 (π x.1 x.2)
      simpa [oldFace, newFace] using this
    · refine (f.vertexMap_apply x.1 (π x.1 x.2)).trans ?_
      simp only [show oldFace T π (x.1, π x.1 x.2) = x from oldFace_newFace π x]
      rfl

end Published2.Links.GluedTriangulation
