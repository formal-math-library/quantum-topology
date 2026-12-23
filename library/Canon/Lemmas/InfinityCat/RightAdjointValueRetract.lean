import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence

/-!
# Values of right adjoints in homotopy categories

A value at `d` of a right adjoint of `F` represents the arrows from the values of `F` to `d` in
the homotopy category.  So along a retraction `F ≫ G = 𝟙 C` iterated values at `u` are isomorphic
to `u`.

## Main results

* `InfinityCat.IsRightAdjointValueAt.nonempty_representableBy`
* `InfinityCat.nonempty_iso_of_isRightAdjointValueAt_retraction`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A value of a right adjoint represents, in the homotopy category, the arrows from the values of
the map to the object. -/
theorem IsRightAdjointValueAt.nonempty_representableBy {F : C ⟶ D} {d : D _⦋0⦌} {c : C _⦋0⦌}
    (h : IsRightAdjointValueAt F d c) :
    Nonempty (((hoFunctor.map F).toFunctor.op ⋙ yoneda.obj (hoObj d)).RepresentableBy
      (hoObj c)) := by
  obtain ⟨v, hv, rfl⟩ := h
  have := quasicategory_overObjects F d
  obtain ⟨a, δ, rfl, -, hδ⟩ := overObjects.exists_pointOfEdge_eq v
  have key := overObjects.bijective_map_comp_of_isStronglyFinal (F := F) (ε := δ)
    (hδ.symm ▸ (isStronglyFinal_iff_isHomTerminal v).2 hv)
  let G := mapHomotopyCategory ((truncation 2).map F)
  let α := HomotopyCategory.homMk δ.toTruncated
  have hb : ∀ X, Function.Bijective
      fun g : X ⟶ HomotopyCategory.mk ((overObjects.base F d).app _ v) => G.map g ≫ α := by
    intro X
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    exact key x
  exact ⟨{ homEquiv := fun {X} => Equiv.ofBijective _ (hb X)
           homEquiv_comp := fun f g =>
             (congrArg (· ≫ α) (G.map_comp f g)).trans (Category.assoc _ _ _) }⟩

/-- **Values along a retraction**: for `F ≫ G = 𝟙`, a value of a right adjoint of `F` at a value
of a right adjoint of `G` at `u` is isomorphic to `u`. -/
theorem nonempty_iso_of_isRightAdjointValueAt_retraction {F : C ⟶ D} {G : D ⟶ C} (h : F ≫ G = 𝟙 C)
    {u d : C _⦋0⦌} {t : D _⦋0⦌} (ht : IsRightAdjointValueAt G u t)
    (hd : IsRightAdjointValueAt F t d) : Nonempty (hoObj d ≅ hoObj u) := by
  obtain ⟨et⟩ := ht.nonempty_representableBy
  obtain ⟨ed⟩ := hd.nonempty_representableBy
  have h₁ : hoFunctor.map F ≫ hoFunctor.map G = 𝟙 _ := by
    rw [← hoFunctor.map_comp, h, hoFunctor.map_id]
  exact Functor.RepresentableBy.nonempty_iso_of_retraction
    (eqToIso (congrArg Cat.Hom.toFunctor h₁)) et ed

end InfinityCat

end
