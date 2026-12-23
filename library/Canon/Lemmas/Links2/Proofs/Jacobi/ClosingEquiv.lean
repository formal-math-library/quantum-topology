import Canon.Lemmas.Links2.Proofs.Jacobi.ConnectedSum
import Canon.Published2.JacobiDiagram.OpenCircle

/-!
# Closing an interval next to any number of circles

The proofs on finite type invariants close an interval next to `k` circles into the last of `k + 1`
circles, by an isomorphism `Canon.FiniteType.closingEquiv` between the two spaces of Jacobi diagrams
without free legs.  The official isomorphism `Published2.JacobiDiagram.openCircle` goes the other
way: it cuts a circle open.  For every `k`, and over every commutative ring in which `2` is
invertible, the two are inverse to each other.

## Main statements

* `Published2.Links.Jacobi.openCircle_closingEquiv`: cutting the circle undoes the closing.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {k : ℕ} {S : Type} [DecidableEq S]
  (e : S ≃ (⟨k, 1⟩ : Skeleton).Component ⊕ Empty)

/-- Of `k` circles and an interval, only the last component is an interval. -/
theorem kinds_interval (s : S) : kinds ⟨k, 1⟩ Empty false (e s) =
    Function.update (fun _ => SiteKind.circle) (e.symm (.inl (.inr 0))) SiteKind.interval s := by
  by_cases h : s = e.symm (.inl (.inr 0))
  · subst h
    rw [Function.update_self, e.apply_symm_apply]
    rfl
  · rw [Function.update_of_ne h]
    rcases hs : e s with (a | b) | c
    · rfl
    · exact absurd (e.injective (hs.trans (by rw [e.apply_symm_apply, Subsingleton.elim b 0]))) h
    · exact c.elim

/-- The names of the components after the interval is closed. -/
def closedSites : S ≃ (Skeleton.circles (k + 1)).Component ⊕ Empty :=
  e.trans ((closingComponents k).sumCongr (Equiv.refl Empty))

omit [DecidableEq S] in
/-- All components are circles after the closing. -/
theorem kinds_circles (s : S) :
    kinds (Skeleton.circles (k + 1)) Empty false (closedSites e s) = SiteKind.circle := by
  rcases closedSites e s with (a | b) | c
  exacts [rfl, b.elim0, c.elim]

/-- **Cutting the circle open undoes the closing of the interval**, for any number `k` of other
circles and any names of the components. -/
theorem openCircle_closingEquiv (R : Type*) [CommRing R] [Invertible (2 : R)]
    (y : ClosedJacobiSpace R ⟨k, 1⟩) :
    Published2.JacobiDiagram.openCircle R (fun _ => SiteKind.circle) (e.symm (.inl (.inr 0))) rfl
        (fun _ _ => .inl rfl) (spaceEquiv R (closedSites e) (kinds_circles e) (closingEquiv R y)) =
      spaceEquiv R e (kinds_interval e) y := by
  let q := Published2.JacobiDiagram.openCircle R (fun _ => SiteKind.circle)
    (e.symm (.inl (.inr 0))) rfl fun _ _ => .inl rfl
  suffices h : q.toLinearMap ∘ₗ (spaceEquiv R (closedSites e) (kinds_circles e)).toLinearMap ∘ₗ
      (closingEquiv R).toLinearMap = (spaceEquiv R e (kinds_interval e)).toLinearMap from
    LinearMap.congr_fun h y
  refine JacobiModule.linearMap_ext fun D h => ?_
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites e D h
  obtain ⟨m'⟩ := JacobiStack.nonempty_matching_mapSkeleton m (closingComponents k)
  refine (congrArg (fun a => q (spaceEquiv R _ (kinds_circles e) a)) ((closingEquiv_mk' R D h).trans
    (JacobiSpace.cls_of m'.hasNoClosedComponent))).trans ?_
  refine (congrArg q (spaceEquiv_mk R (kinds_circles e) m' _)).trans ?_
  exact (JacobiDiagram.cutCircle_of rfl (Function.update_self ..) (fun _ _ => .inl rfl)
    (fun _ ht => Function.update_of_ne ht ..) T).trans (spaceEquiv_mk R _ m h).symm

end Published2.Links.Jacobi
