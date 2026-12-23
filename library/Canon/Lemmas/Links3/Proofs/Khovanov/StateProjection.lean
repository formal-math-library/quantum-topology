/-
The projections of the states of a diagram to its generators and the delooping isomorphism.
-/
import Canon.Lemmas.Links3.Proofs.Khovanov.DeloopingSplit
import Canon.Lemmas.StatementNotions.Mutation.BracketIso

/-!
# The projections to the generators of a diagram

The smoothings of the states of a diagram without ends are split into one empty smoothing for each
generator.  The components of this splitting are those of the delooping isomorphism of the formal
direct sum of all these smoothings, up to the change of basis at each smoothing.

## Main results

* `Published3.Links.StateProjection.stateDown_eq`: the projections.
* `Published3.Links.StateProjection.stateUp_eq`: the inclusions.
-/

open CategoryTheory BarNatan KhovanovB.Wehrli

namespace Published3.Links.StateProjection

variable (X : OrientedTangleDiagram []) (m : X.State → ℤ)

/-- **The projections of the states to the generators** are the components of the delooping
isomorphism of the formal direct sum of the smoothings of all states, shifted by `m`, followed by
the change of basis at the smoothing of the generator. -/
theorem stateDown_eq (e : X.State) (p : Generator X) :
    stateDown X e p = ∑ Q : Finset (X.smoothing p.1).Loop,
      ((delooping (⟨X.State, fun e => (X.smoothing e, m e)⟩ : Mat_ (ShiftedEll 0))).hom e
        ⟨p.1, Q⟩).1 ≫ eqToHom (congrArg CobEll.of (DeloopingSplit.arcsOf_eq (X.smoothing p.1))) ≫
          evenCoeff Q p.2 := by
  obtain ⟨e', P⟩ := p
  by_cases h : e = e'
  · subst h
    refine (dif_pos rfl).trans ((DeloopingSplit.splitDown_eq (m e) P).trans ?_)
    refine Finset.sum_congr rfl fun Q _ => congrArg (fun f => Subtype.val f ≫ _) ?_
    exact (DeloopingSplit.delooping_apply (m e) Q).1.trans
      ((dif_pos rfl).trans (Category.id_comp _)).symm
  · refine (dif_neg (Ne.symm h)).trans (Finset.sum_eq_zero fun Q _ => ?_).symm
    refine (congrArg (fun f => Subtype.val f ≫ _) (dif_neg h)).trans Limits.zero_comp

/-- **The inclusions of the generators into the states** are the components of the inverse of the
delooping isomorphism, preceded by the change of basis at the smoothing of the generator. -/
theorem stateUp_eq (e : X.State) (p : Generator X) :
    stateUp X e p = ∑ Q : Finset (X.smoothing p.1).Loop, evenCoeff p.2 Q ≫
      eqToHom (congrArg CobEll.of (DeloopingSplit.arcsOf_eq (X.smoothing p.1)).symm) ≫
        ((delooping (⟨X.State, fun e => (X.smoothing e, m e)⟩ : Mat_ (ShiftedEll 0))).inv
          ⟨p.1, Q⟩ e).1 := by
  obtain ⟨e', P⟩ := p
  by_cases h : e' = e
  · subst h
    refine (dif_pos rfl).trans ((DeloopingSplit.splitUp_eq (m e') P).trans ?_)
    refine Finset.sum_congr rfl fun Q _ => congrArg (fun f => _ ≫ _ ≫ Subtype.val f) ?_
    exact (DeloopingSplit.delooping_apply (m e') Q).2.trans
      ((dif_pos rfl).trans (Category.comp_id _)).symm
  · refine (dif_neg h).trans (Finset.sum_eq_zero fun Q _ => ?_).symm
    exact (congrArg (fun f => _ ≫ _ ≫ Subtype.val f) (dif_neg h)).trans
      ((congrArg (_ ≫ ·) Limits.comp_zero).trans Limits.comp_zero)

end Published3.Links.StateProjection
