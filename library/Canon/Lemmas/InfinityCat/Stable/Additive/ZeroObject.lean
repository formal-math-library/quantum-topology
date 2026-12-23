import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.Stable.Additive.SquareEnds

/-!
# The zero object of the homotopy category

A zero vertex of a quasicategory is a zero object of its homotopy category.

## Main results

* `InfinityCat.isZero_hoObj`, `InfinityCat.hasZeroObject_hoFunctor`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- There is exactly one morphism out of a strongly initial vertex in the homotopy category. -/
theorem nonempty_unique_hom_of_isStronglyInitial {x y : C _⦋0⦌} (hx : IsStronglyInitial x) :
    Nonempty (Unique (hoObj x ⟶ hoObj y)) := by
  have h : IsInitialOver (stdSimplex.isTerminalObj₀.from C) x := fun n σ τ _ hσ => by
    obtain ⟨l, hl⟩ := hx n σ hσ
    exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Subsingleton ((Δ[0] : SSet.{u}) _⦋1⦌) :=
    ⟨fun a b => SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun a b => SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  obtain ⟨E, -⟩ := h.exists_edge (z' := y)
    ((Edge.id _).ofEq rfl (Subsingleton.elim _ _))
  refine ⟨⟨⟨homMk E.toTruncated⟩, fun m => ?_⟩⟩
  obtain ⟨E', rfl⟩ := TwoCells.exists_homMk_eq m
  refine h.homMk_eq E' E (Edge.CompStruct.mk
    ((Δ[0] : SSet.{u}).σ 0 ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))) ?_ ?_ ?_) <;>
    exact Subsingleton.elim _ _

/-- A zero vertex is a zero object of the homotopy category. -/
theorem isZero_hoObj {z : C _⦋0⦌} (hz : IsZeroVertex C z) : IsZero (hoObj z) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  refine ⟨fun T => ?_, fun T => ?_⟩ <;>
    obtain ⟨y, rfl⟩ : ∃ y, hoObj y = T := ⟨T.as.as, rfl⟩
  · exact nonempty_unique_hom_of_isStronglyInitial (isStronglyInitial_of_isHomInitial hz.1)
  · obtain ⟨hu⟩ := nonempty_unique_hom_of_isStronglyInitial
      (y := (opObjEquiv.symm y : C.op _⦋0⦌))
      (isStronglyInitial_of_isHomInitial ((isZeroVertex_op_iff z).2 hz).1)
    obtain ⟨M, hM⟩ := TwoCells.exists_homMk_eq hu.default
    refine ⟨⟨⟨homMk (unoppositeEdge M).toTruncated⟩, fun f => ?_⟩⟩
    obtain ⟨F, rfl⟩ := TwoCells.exists_homMk_eq f
    exact (homotopyHom_eq_iff_opposite F (unoppositeEdge M)).2 ((hu.uniq _).trans hM.symm)

/-- The homotopy category of a quasicategory with a zero vertex has a zero object. -/
theorem hasZeroObject_hoFunctor (h : ∃ z, IsZeroVertex C z) :
    HasZeroObject (hoFunctor.obj C) :=
  let ⟨_, hz⟩ := h
  ⟨⟨_, isZero_hoObj hz⟩⟩

end InfinityCat
