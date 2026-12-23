import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Lemmas.Links2.Proofs.DecoratedSurface.RelabellingGroupoid
import Canon.Published2.DecoratedSurface.Sum

/-!
# Disjoint unions of diffeomorphisms of decorated surfaces

The disjoint union of two decorated surfaces of the proofs is the official one, by the identity of
the surface. With this the relabellings that the proofs use to reorder disjoint unions are the
official diffeomorphisms.

## Main results

* `Published2.Links.DecoratedSurface.unionDiffeo`: the two disjoint unions.
* `Published2.Links.DecoratedSurface.relabellingEquiv_refl`,
  `Published2.Links.DecoratedSurface.relabellingEquiv_sumRight`,
  `Published2.Links.DecoratedSurface.relabellingEquiv_sumComm`,
  `Published2.Links.DecoratedSurface.relabellingEquiv_sumAssoc`,
  `Published2.Links.DecoratedSurface.relabellingEquiv_sumEmpty`: the relabellings.
-/

open SharedLemmasB.DecoratedSurface BordismB CGP
open Canon.DecoratedSurface (Relabelling)
open Published2.DecoratedSurface (Diffeo)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DecoratedSurface

variable {r : ℕ}

/-- Official diffeomorphisms of decorated surfaces are equal if they have the same values. -/
theorem diffeo_ext {X Y : CGP.DecoratedSurface r} {F G : Diffeo X Y}
    (h : ∀ x, F.toDiffeomorph x = G.toDiffeomorph x) : F = G := by
  obtain ⟨f, _⟩ := F
  obtain ⟨g, _⟩ := G
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- The identity of equal decorated surfaces, as a given diffeomorphism. -/
def ofEq {X Y : CGP.DecoratedSurface r} (h : X = Y)
    (f : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier)
    (hf : f ≍ Diffeomorph.refl (𝓡 2) X.surface.carrier ∞) : Diffeo X Y where
  toDiffeomorph := f
  carriesDecorations := by
    subst h
    exact eq_of_heq hf ▸ (Diffeo.refl X).carriesDecorations

variable [r.AtLeastTwo] {S T U : Canon.DecoratedSurface r}

/-- Numbering the marked points of an official surface, as a diffeomorphism. -/
def numberDiffeo (X : CGP.DecoratedSurface r) : Diffeo X (ofOther X.toOther) :=
  ofEq (ofOther_toOther X).symm (Diffeomorph.refl (𝓡 2) X.surface.carrier ∞) HEq.rfl

/-- The relabelling that numbers the marked points anew. -/
def numberRelabelling (S : Canon.DecoratedSurface r) : Relabelling S (ofOther S).toOther :=
  (relabellingEquiv _ _).symm (numberDiffeo (ofOther S))

/-- Numbering the marked points anew does not move the surface. -/
theorem toDiffeomorph_numberRelabelling (S : Canon.DecoratedSurface r) :
    (numberRelabelling S).toDiffeomorph = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞ :=
  congrArg (·.toDiffeomorph) ((relabellingEquiv _ _).apply_symm_apply (numberDiffeo (ofOther S)))

/-- **The disjoint unions of the proofs are the official ones**, by the identity of the surface. -/
def unionDiffeo (S T : Canon.DecoratedSurface r) :
    Diffeo ((ofOther S).sum (ofOther T)) (ofOther (S.disjointUnion T)) :=
  (numberDiffeo _).trans (relabellingEquiv _ _ (((ofOther S).toOtherSum (ofOther T)).trans
    ((numberRelabelling S).symm.sum (numberRelabelling T).symm)))

/-- The identification of the disjoint unions is the identity of the surface. -/
theorem unionDiffeo_apply (x : S.surface.carrier ⊕ T.surface.carrier) :
    (unionDiffeo S T).toDiffeomorph x = x := by
  rcases x with x | x
  · exact congrArg (fun f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier =>
      (Sum.inl (f.symm x) : S.surface.carrier ⊕ T.surface.carrier))
        (toDiffeomorph_numberRelabelling S)
  · exact congrArg (fun f : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier =>
      (Sum.inr (f.symm x) : S.surface.carrier ⊕ T.surface.carrier))
        (toDiffeomorph_numberRelabelling T)

/-- **Identities agree** for all decorated surfaces of the proofs. -/
theorem relabellingEquiv_refl (S : Canon.DecoratedSurface r) :
    relabellingEquiv S S (.refl S) = .refl (ofOther S) :=
  rfl

/-- **Disjoint unions with an identity agree**: for every relabelling `L` from `S` to `T` and every
`U`, the relabelling `L.sumRight U` is the official disjoint union of `L` and the identity of `U`,
when the disjoint unions are identified by `Published2.Links.DecoratedSurface.unionDiffeo`. -/
theorem relabellingEquiv_sumRight (L : S.Relabelling T) (U : Canon.DecoratedSurface r) :
    (unionDiffeo S U).trans (relabellingEquiv _ _ (L.sumRight U)) =
      ((relabellingEquiv S T L).sum (.refl (ofOther U))).trans (unionDiffeo T U) := by
  refine diffeo_ext fun x => ?_
  refine (congrArg (L.sumRight U).toDiffeomorph (unionDiffeo_apply x)).trans ?_
  exact (unionDiffeo_apply (S := T) (T := U) _).symm

/-- **The exchanges of two summands agree** for all decorated surfaces of the proofs, when the
disjoint unions are identified by `Published2.Links.DecoratedSurface.unionDiffeo`. -/
theorem relabellingEquiv_sumComm (S T : Canon.DecoratedSurface r) :
    (unionDiffeo S T).trans (relabellingEquiv _ _ (.sumComm S T)) =
      (Published2.DecoratedSurface.sumComm (ofOther S) (ofOther T)).trans (unionDiffeo T S) := by
  refine diffeo_ext fun x => ?_
  refine (congrArg (Relabelling.sumComm S T).toDiffeomorph (unionDiffeo_apply x)).trans ?_
  exact (unionDiffeo_apply (S := T) (T := S) _).symm

/-- **The associativities agree** for all decorated surfaces of the proofs, when the disjoint unions
are identified by `Published2.Links.DecoratedSurface.unionDiffeo`. -/
theorem relabellingEquiv_sumAssoc (S T U : Canon.DecoratedSurface r) :
    ((unionDiffeo S T).sum (.refl (ofOther U))).trans
        ((unionDiffeo (S.disjointUnion T) U).trans (relabellingEquiv _ _ (.sumAssoc S T U))) =
      (Published2.DecoratedSurface.sumAssoc (ofOther S) (ofOther T) (ofOther U)).trans
        (((Diffeo.refl (ofOther S)).sum (unionDiffeo T U)).trans
          (unionDiffeo S (T.disjointUnion U))) := by
  let α := (Relabelling.sumAssoc S T U).toDiffeomorph
  refine diffeo_ext fun x => (congrArg α (unionDiffeo_apply _)).trans
    (Eq.trans ?_ (unionDiffeo_apply (S := S) (T := T.disjointUnion U) _).symm)
  rcases x with x | x
  · refine (congrArg (fun y : S.surface.carrier ⊕ T.surface.carrier => α (Sum.inl y))
      (unionDiffeo_apply x)).trans ?_
    rcases x with x | x
    · rfl
    · exact congrArg Sum.inr (unionDiffeo_apply (S := T) (T := U) (Sum.inl x)).symm
  · exact congrArg Sum.inr (unionDiffeo_apply (S := T) (T := U) (Sum.inr x)).symm

/-- The official diffeomorphism from a decorated surface without points to the empty one. -/
def emptyDiffeo (A : Canon.DecoratedSurface r) [IsEmpty A.surface.carrier] :
    Diffeo (ofOther A) (.empty r) :=
  have : IsEmpty (ofOther A).surface.carrier := ‹_›
  (numberDiffeo _).trans ((relabellingEquiv _ _ ((ofOther A).toOtherEmpty.trans
    (CGP.DecoratedSurface.empty r).toOtherEmpty.symm)).trans (numberDiffeo _).symm)

/-- **The right units agree**: for every decorated surface `S` of the proofs and every surface `A`
without points, when the disjoint unions are identified by
`Published2.Links.DecoratedSurface.unionDiffeo` and `A` is identified with the empty surface. -/
theorem relabellingEquiv_sumEmpty (S A : Canon.DecoratedSurface r) [IsEmpty A.surface.carrier] :
    (unionDiffeo S A).trans (relabellingEquiv _ _ (.sumEmpty S A)) =
      ((Diffeo.refl (ofOther S)).sum (emptyDiffeo A)).trans
        (Published2.DecoratedSurface.sumEmpty (ofOther S)) := by
  refine diffeo_ext fun x => ?_
  refine (congrArg (Relabelling.sumEmpty S A).toDiffeomorph (unionDiffeo_apply x)).trans ?_
  rcases x with x | x
  · rfl
  · exact isEmptyElim (α := A.surface.carrier) x

end Published2.Links.DecoratedSurface
