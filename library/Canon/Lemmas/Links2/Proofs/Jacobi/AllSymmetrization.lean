import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.GroupLikeExcess

/-!
# Symmetrization at all the colours

The isomorphism between the diagrams with free legs of several colours and the diagrams on as many
intervals, with which the series of a knot is compared under surgeries of null type, is the official
symmetrization map along a list of all the colours.

## Main results

* `Published2.Links.Jacobi.allSymm_eq_symmetrization`
-/

namespace Published2.Links.Jacobi

variable {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S] [DecidableEq S]

/-- **Symmetrization at all the intervals is the official symmetrization map**, along every list of
all the colours. -/
theorem allSymm_eq_symmetrization (l : List S) (hl : l.Nodup) (h : ∀ s, s ∈ l) :
    (SkeinStructure.NullType.allSymm k S).toLinearMap =
      _root_.Jacobi.symmetrization k l (fun _ => .asterisk) (fun _ => .interval) hl
        (fun _ _ => ⟨rfl, rfl⟩) fun t ht => absurd (h t) ht := by
  have hp : (Finset.univ : Finset S).toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun s => by simp [h]
  refine _root_.Jacobi.TangleSpace.hom_ext fun D => ?_
  rw [_root_.Jacobi.symmetrization_of]
  refine (_root_.Jacobi.symmetrization_of k (Finset.univ : Finset S).toList _ _
    (Finset.nodup_toList _) SkeinStructure.NullType.kinds_univ
    SkeinStructure.NullType.kinds_notMem_univ D).trans ?_
  rw [((D.reorderings_perm hp).map _).sum_eq, (hp.map _).prod_eq]

end Published2.Links.Jacobi
