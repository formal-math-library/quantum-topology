import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Components of a homotopy fibre product along a Kan fibration

A commutative square with a Kan fibration as one side maps onto all path components of the homotopy
fibre product when every vertex of the strict fibre product is joined to the image of a vertex by a
path in a fibre.

## Main result

* `HigherCat.surjective_mapπ₀_hoPullback_lift`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen Limits

namespace HigherCat

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- **Vertices of a square meet all components of the homotopy fibre product** along a Kan fibration
if they do so in the strict fibre product, up to paths in the fibres. -/
theorem surjective_mapπ₀_hoPullback_lift [Fibration f] [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (w : a ≫ f = b ≫ g)
    (h : ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌), f.app _ x = g.app _ y → ∃ v : W _⦋0⦌, b.app _ v = y ∧
      ∃ e : SSet.Edge (a.app _ v) x, f.app _ e.edge = Z.σ 0 (g.app _ y)) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift w)) := by
  have sq := IsPullback.of_hasPullback f g
  intro c
  obtain ⟨d, rfl⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.2 c
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
  obtain ⟨v, hv, e, he⟩ := h _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) d)
  obtain ⟨s, hs, hs'⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋1⦌)))
    e.edge (Y.σ 0 ((pullback.snd f g).app _ d)) (he.trans (SSet.σ_naturality_apply g 0 _).symm)
  have hY (i : Fin 2) : (pullback.snd f g).app _ ((pullback f g).δ i s) =
      (pullback.snd f g).app _ d :=
    (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hs').trans (by
      fin_cases i
      exacts [(SSet.Edge.id _).tgt_eq, (SSet.Edge.id _).src_eq]))
  have key : hoPullback.lift w = sq.lift a b w ≫ hoPullback.lift sq.w := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (sq.lift_fst _ _ _).symm (sq.lift_snd _ _ _).symm
  rw [key]
  refine ⟨SSet.π₀.mk v, SSet.π₀.sound
    ((SSet.Edge.mk s ?_ ?_ : SSet.Edge ((sq.lift a b w).app _ v) d).map _)⟩
  · refine Types.ext_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
    · refine (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hs).trans (e.src_eq.trans ?_))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst a b w) _) v).symm
    · exact (hY 1).trans (hv.symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd a b w) _) v).symm)
  · refine Types.ext_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋0⦌))) ?_ (hY 0)
    exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hs).trans e.tgt_eq)

end HigherCat
