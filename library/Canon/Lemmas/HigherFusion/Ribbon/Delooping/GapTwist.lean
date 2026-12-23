import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps

/-!
# A natural isomorphism of the identity on the unit squares of grids

A natural isomorphism of the identity of `E` applied on every unit square of every position is a
natural isomorphism of the identity of every level of the grid diagram.  It commutes with the
operators that carry unit squares to unit squares and with the maps along functors that respect
the isomorphisms.

## Main definitions

* `HigherFusion.gridDiagram.gapTwist t x`: the isomorphism applied on every unit square.

## Main results

* `HigherFusion.gridDiagram.map_gapTwist`, `HigherFusion.gridDiagram.gridDiagramMap_gapTwist`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion

namespace gridDiagram

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} (θ : 𝟭 E ≅ 𝟭 E)

/-- The isomorphism applied on the unit squares commutes with the steps. -/
theorem existsUnique_gapTwist (x : ((gridDiagram E).obj k : Cat)) :
    ∃! f : x ⟶ x, ∀ r s t, (gap r s t).map f = θ.hom.app ((gap r s t).obj x) :=
  existsUnique_hom_gap (fun r s t => θ.app ((gap r s t).obj x))
    fun r s t => θ.hom.naturality (step x t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s))

/-- The natural isomorphism applied on every unit square. -/
def gapTwist (x : ((gridDiagram E).obj k : Cat)) : x ⟶ x :=
  (existsUnique_gapTwist θ x).exists.choose

/-- Its values on the unit squares. -/
theorem map_gap_gapTwist (x : ((gridDiagram E).obj k : Cat)) (r : Fin (k.unop 0).len)
    (s : Fin (k.unop 1).len) (t : Fin ((k.unop 2).len + 1)) :
    (gap r s t).map (gapTwist θ x) = θ.hom.app ((gap r s t).obj x) :=
  (existsUnique_gapTwist θ x).exists.choose_spec r s t

/-- It is natural. -/
theorem gapTwist_naturality {x y : ((gridDiagram E).obj k : Cat)} (f : x ⟶ y) :
    f ≫ gapTwist θ y = gapTwist θ x ≫ f :=
  hom_ext_gap fun r s t => by
    rw [Functor.map_comp, Functor.map_comp, map_gap_gapTwist, map_gap_gapTwist]
    exact θ.hom.naturality ((gap r s t).map f)

/-- On an object it is the isomorphism at the values of every rectangle that is a unit square. -/
theorem map_value_gapTwist (x : ((gridDiagram E).obj k : Cat)) (r : Fin (k.unop 0).len)
    (s : Fin (k.unop 1).len) (t : Fin ((k.unop 2).len + 1)) {i j : Fin ((k.unop 0).len + 1)}
    (h : i ≤ j) (hi : i = r.castSucc) (hj : j = r.succ) {i' j' : Fin ((k.unop 1).len + 1)}
    (h' : i' ≤ j') (hi' : i' = s.castSucc) (hj' : j' = s.succ) :
    (value t h h').map (gapTwist θ x) = θ.hom.app ((value t h h').obj x) := by
  subst hi hj hi' hj'
  exact map_gap_gapTwist θ x r s t

/-- Operators that carry unit squares to unit squares keep it. -/
theorem map_gapTwist (f : k ⟶ k')
    (h0 : ∀ r : Fin (k'.unop 0).len, ∃ r' : Fin (k.unop 0).len,
      (f.unop 0).toOrderHom r.castSucc = r'.castSucc ∧ (f.unop 0).toOrderHom r.succ = r'.succ)
    (h1 : ∀ s : Fin (k'.unop 1).len, ∃ s' : Fin (k.unop 1).len,
      (f.unop 1).toOrderHom s.castSucc = s'.castSucc ∧ (f.unop 1).toOrderHom s.succ = s'.succ)
    (x : ((gridDiagram E).obj k : Cat)) :
    ((gridDiagram E).map f).toFunctor.map (gapTwist θ x) =
      gapTwist θ (((gridDiagram E).map f).toFunctor.obj x) :=
  hom_ext_gap fun r s t => by
    obtain ⟨r', hr, hr'⟩ := h0 r
    obtain ⟨s', hs, hs'⟩ := h1 s
    rw [map_gap_gapTwist]
    exact map_value_gapTwist θ x r' s' _
      ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ r)) hr hr'
      ((f.unop 1).toOrderHom.monotone (Fin.castSucc_le_succ s)) hs hs'

/-- The maps along functors that respect the isomorphisms keep it. -/
theorem gridDiagramMap_gapTwist {E' : Type u} [Category.{v} E'] [MonoidalCategory E']
    [BraidedCategory E'] (θ' : 𝟭 E' ≅ 𝟭 E') (F : E ⥤ E') [F.Braided]
    (hF : ∀ z, F.map (θ.hom.app z) = θ'.hom.app (F.obj z)) (x : ((gridDiagram E).obj k : Cat)) :
    ((gridDiagramMap F).app k).toFunctor.map (gapTwist θ x) =
      gapTwist θ' (((gridDiagramMap F).app k).toFunctor.obj x) :=
  hom_ext_gap fun r s t => by
    rw [map_gap_gapTwist]
    exact (congrArg F.map (map_gap_gapTwist θ x r s t)).trans (hF _)

end gridDiagram

end HigherFusion

end
