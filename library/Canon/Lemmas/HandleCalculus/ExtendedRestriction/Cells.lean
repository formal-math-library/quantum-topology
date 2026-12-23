/-
Bordisms as 2-cells of the bordism bicategory.
-/
import Canon.HandleCalculus.ExtendedRestriction
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Corner

/-!
# Bordisms as 2-cells

A bordism between closed 3-manifolds, charted with corners, is a 2-cell between any 1-cells
identified with its two ends, and two bordisms which are the same 2-cell are equivalent.

## Main results

* `HandleCalculus.exists_isCellOfBordism`: every bordism is a 2-cell.
* `HandleCalculus.hom_mk_eq_of_isCellOfBordism`: a 2-cell is at most one bordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The closed 3-manifolds as 1-cells from the empty surface to itself. -/
abbrev ClosedCells :=
  CategoryTheory.EndMonoidal (BordismB.BordismBicat 2).monoidal.tensorUnit.unit

open BordismB Manifold

variable {M N : ClosedOrientedManifold 3}
  {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}

/-- The 2-bordism built from a bordism is that bordism. -/
theorem isCellOfBordism_cellOfBordism (W : BordismB M N)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    IsCellOfBordism W (cellOfBordism W eM eN hM hN) eM eN :=
  ⟨cornerDiffeomorph W, preserves_cornerDiffeomorph W,
    fun p => congrArg (fun x => cornerDiffeomorph W (W.inCollar (halfLineMk 0, x)))
      (eM.symm_apply_apply p).symm,
    fun q => congrArg (fun x => cornerDiffeomorph W (W.outCollar (halfLineMk 0, x)))
      (eN.symm_apply_apply q).symm⟩

/-- Every bordism is a 2-cell between any 1-cells identified with its ends. -/
theorem exists_isCellOfBordism (W : BordismB M N)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    ∃ V : TwoBordism f g, IsCellOfBordism W V eM eN :=
  ⟨_, isCellOfBordism_cellOfBordism W eM eN hM hN⟩

/-- Two bordisms which are the same 2-cell have the same class. -/
theorem hom_mk_eq_of_isCellOfBordism {W W' : BordismB M N} {V : TwoBordism f g}
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier}
    (h : IsCellOfBordism W V eM eN) (h' : IsCellOfBordism W' V eM eN) :
    (Hom.mk W : M ⟶ N) = Hom.mk W' := by
  obtain ⟨ψ, hψ, hi, ho⟩ := h
  obtain ⟨ψ', hψ', hi', ho'⟩ := h'
  refine Hom.mk_eq_mk (equiv_of_boundary (ψ.trans ψ'.symm)
    (hψ.diffeomorph_trans hψ'.diffeomorph_symm) (fun x => ?_) fun y => ?_)
  · exact (congrArg ψ'.symm ((hi x).trans (hi' x).symm)).trans (ψ'.symm_apply_apply _)
  · exact (congrArg ψ'.symm ((ho y).trans (ho' y).symm)).trans (ψ'.symm_apply_apply _)

end HandleCalculus
