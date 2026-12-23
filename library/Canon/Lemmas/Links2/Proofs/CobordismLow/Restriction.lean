import Canon.CobordismLow.DimensionOne.Proofs.Open.Restrict

/-!
# Restriction of framed families and the structure maps of the space of framed bordisms

The proofs in dimension one pull a framed family back along a continuous map of the parameters and
cut it to a finer grid of intervals.  For a map of simplices and a selection of the intervals this
is the structure map of the official space of framed bordisms.

## Main results

* `Published2.Links.CobordismLow.toContBord_map`: the official structure maps are restrictions.
-/

open CategoryTheory HigherCat HigherBord CobordismLow.DimensionOne Canon.Bordism
open Canon (TopologicalSimplex)

namespace Published2.Links.CobordismLow

/-- Change of the parameters by a map of simplices and selection of intervals are a restriction. -/
theorem reindex_eq_restrictFramed {m : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
    (σ : StructuredFamily (framingStructure 1) m k b) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) : σ.reindex some g f = restrictFramed σ (TopologicalSimplex.map f)
      (σ.family.intervals.reindex g f) (σ.family.intervals.refines_reindex g f) :=
  StructuredFamily.eq_of_vec_eq (σ.family.reindex_eq_restrict g f) fun _ _ _ => rfl

/-- **The structure maps of the space of framed bordisms are restrictions.**  Let the family `σ` of
the proofs come from the official family `p` of framed bordisms.  A map `f` of simplices and a
selection `g` of intervals send `p` to an official family.  From this family comes the restriction
of `σ` along `f` to the selected intervals. -/
theorem toContBord_map (m : SegalGamma) {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (p : (((PBordFrGamma 1 1).obj m).obj K).obj L)
    {σ : StructuredFamily (framingStructure 1) m (fun i => (K.unop i).len) L.unop}
    (hσ : (toContBord.app (m, K)).app L p = σ) :
    (toContBord.app (m, K')).app L' ((((PBordFrGamma 1 1).obj m).obj K').map f
        ((((PBordFrGamma 1 1).obj m).map g).app L p)) =
      restrictFramed σ (TopologicalSimplex.map f.unop)
        (σ.family.intervals.reindex (fun i => (g.unop i).toOrderHom) f.unop)
        (σ.family.intervals.refines_reindex _ f.unop) := by
  refine Eq.trans ?_ (reindex_eq_restrictFramed σ _ _)
  refine (FramedTuple.toOfDim_spatial f.unop
    (StableStrTuple.reindex (fun i => (g.unop i).toOrderHom) p)).trans ?_
  have h : FramedTuple.toOfDim (a := L.unop) p = σ := hσ
  rw [FramedTuple.toOfDim_reindex (a := L.unop) (fun i => (g.unop i).toOrderHom) p, h,
    StructuredFamily.reindex_reindex, Category.comp_id]
  rfl

end Published2.Links.CobordismLow
