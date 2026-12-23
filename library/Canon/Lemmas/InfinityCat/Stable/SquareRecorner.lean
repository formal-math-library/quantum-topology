import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Replacing a corner of a square by an equivalent object

Zero objects are stable under isomorphism in the homotopy category, and a square of a
quasicategory can be replaced by one that is pointwise isomorphic to it and has a prescribed
object, isomorphic to the old one, at a chosen corner; pushout squares stay pushout squares.

## Main results

* `InfinityCat.isZeroVertex_of_iso`.
* `InfinityCat.exists_square_corner_eq`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- An object isomorphic to a zero object in the homotopy category is a zero object. -/
theorem isZeroVertex_of_iso {x y : C _⦋0⦌} (i : hoObj x ≅ hoObj y) (hx : IsZeroVertex C x) :
    IsZeroVertex C y := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)
  exact ⟨((isStronglyInitial_of_isHomInitial hx.1).of_invStruct I).isHomInitial,
    (isStronglyFinal_iff_isHomTerminal y).1
      (((isStronglyFinal_iff_isHomTerminal x).2 hx.2).of_edge_from (e := e)
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)⟩

/-- A square with a chosen corner isomorphic to `x` is pointwise isomorphic to a square with that
corner equal to `x`, which is a pushout when the given square is. -/
theorem exists_square_corner_eq (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a b : Fin 2) {x : C _⦋0⦌}
    (i : hoObj (z.app _ (unitSquareVertex a b)) ≅ hoObj x) :
    ∃ z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z'.app _ (unitSquareVertex a b) = x ∧
      (∀ k, Nonempty (hoObj (z.app _ k) ≅ hoObj (z'.app _ k))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := SSet.const (unitSquareVertex a b)
  have : Mono j := (stdSimplex.isTerminalObj₀.isSplitMono_from j).mono
  let κ : C ⟶ (ihom (Δ[0] : SSet.{u})).obj C := curry (snd _ _)
  have hκ : ∀ c : C _⦋0⦌, κ.app _ c = diagramVertex (SSet.const c) := fun c => by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [diagramVertex, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, ← curry_natural_left]
    refine congrArg curry ?_
    rw [whiskerLeft_snd, yonedaEquiv_symm_zero, comp_const, comp_const]
  have hsrc : κ.app _ (z.app _ (unitSquareVertex a b)) =
      ((pre j).app C).app _ (diagramVertex z) := by
    rw [hκ, pre_app_diagramVertex, SSet.const_comp]
  obtain ⟨w, E, ⟨J⟩, hE⟩ := (isIsofibration_pre (Y := C) j).2.2.2 (diagramVertex z) _
    ((e.map κ).ofEq hsrc rfl) ⟨(I.map κ).ofEq rfl⟩
  refine ⟨homOfVertex w, ?_, fun k => ?_, fun h => ?_⟩
  · have h : ((pre j).app C).app _ w = diagramVertex (SSet.const x) :=
      (E.map ((pre j).app C)).tgt_eq.symm.trans
        ((congrArg (((ihom (Δ[0] : SSet.{u})).obj C).δ 0) hE).trans
          ((e.map κ).tgt_eq.trans (hκ x)))
    have h' := congrArg (fun F => (homOfVertex F).app _ v) h
    rw [homOfVertex_pre_app_vertex, homOfVertex_diagramVertex_eq] at h'
    simpa [j] using h'
  · have : IsIso (Truncated.HomotopyCategory.homMk (E.map (evalAt C k)).toTruncated) :=
      isIso_homMk_of_invStruct (J.map _)
    exact ⟨eqToIso (congrArg hoObj (evalAt_app_diagramVertex z k).symm) ≪≫ @asIso _ _ _ _ _ this ≪≫
      eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app w k))⟩
  · refine isPushoutSquare_of_invertible (z' := z)
      (J.inv.ofEq (diagramVertex_homOfVertex_eq w).symm rfl) ?_ h
    exact ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩

end InfinityCat

end
