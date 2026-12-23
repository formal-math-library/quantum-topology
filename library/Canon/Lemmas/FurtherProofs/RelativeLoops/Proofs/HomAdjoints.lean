import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo
import Canon.Lemmas.HigherCat.TensorComplete
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.FibreAdjoints

/-!
# Adjoints in spaces of arrows

The space of arrows between two objects of a complete fold Segal space is the homotopy fibre of the
map from the arrows to their ends.  So its `k`-morphisms have adjoints when the `(k + 1)`-morphisms
of the whole space have.

## Main result

* `FurtherProofs.RelativeLoops.admitsAdjoints_arrows`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismGeneral.Values

namespace FurtherProofs.RelativeLoops

variable {N k : ℕ}

/-- The `k`-morphisms of the spaces of arrows of a complete fold Segal space have adjoints when the
`(k + 1)`-morphisms of the space have. -/
theorem admitsAdjoints_arrows {X : NUpleSimplicialSpace.{u} (N + 1)} (hX : IsCompleteNFoldSegal X)
    (hk : 0 < k) (hkN : k < N) (h : AdmitsAdjoints (k + 1) X) (a b : X.Obj) :
    AdmitsAdjoints k (X.homSpace a b) := by
  have hc (s : SimplexCategory) : IsCompleteNFoldSegal (X.curry.obj (op s)) :=
    ⟨hX.1.curry_obj s, fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj s⟩
  refine AdmitsAdjointCells.admitsAdjoints (fun K => ?_)
    (hasAdjointCells_hoPullback (hc ⦋1⦌) ((hc ⦋0⦌).tensor (hc ⦋0⦌)).1.1 _ _ hk hkN
      (((hc ⦋0⦌).tensor (hc ⦋0⦌)).2.2 _) ?_)
  · exact kanComplex_homSpace_obj (fun M => hX.2.1 M.unop) a b K
  · unfold AdmitsAdjoints at h ⊢
    have e : NUpleSimplicialSpace.cells k (X.curry _⦋1⦌) = X.cells (k + 1) :=
      congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory) =>
        Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X))
          (cellIndexFunctor_comp_consIndex hk)
    rw [e]
    exact h

end FurtherProofs.RelativeLoops
