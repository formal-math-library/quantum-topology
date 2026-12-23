import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.Stable.Additive.Coproduct
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare

/-!
# Squares on a zero vertex as coproducts and products

For edges that are the sides into the last corner of a pushout square on a zero vertex, maps out
of the corner are pairs of maps out of the two middle corners, and dually for pullback squares
with zero last corner.

## Main results

* `InfinityCat.existsUnique_desc`, `InfinityCat.existsUnique_lift`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A pushout square on a zero vertex, read on its sides. -/
theorem existsUnique_desc (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x y Z t : C _⦋0⦌} (a : Edge x Z) (b : Edge y Z)
    (ha : z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge)
    (hb : z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge)
    (p : hoObj x ⟶ hoObj t) (q : hoObj y ⟶ hoObj t) :
    ∃! m : hoObj Z ⟶ hoObj t, homMk a.toTruncated ≫ m = p ∧ homMk b.toTruncated ≫ m = q := by
  obtain rfl : x = z.app _ (unitSquareVertex 1 0) :=
    a.src_eq.symm.trans ((congrArg (C.δ 1) ha.symm).trans ((unitSquareEdge 1 0 1 1).map z).src_eq)
  obtain rfl : y = z.app _ (unitSquareVertex 0 1) :=
    b.src_eq.symm.trans ((congrArg (C.δ 1) hb.symm).trans ((unitSquareEdge 0 1 1 1).map z).src_eq)
  obtain rfl : Z = z.app _ (unitSquareVertex 1 1) :=
    a.tgt_eq.symm.trans ((congrArg (C.δ 0) ha.symm).trans ((unitSquareEdge 1 0 1 1).map z).tgt_eq)
  obtain rfl : a = (unitSquareEdge 1 0 1 1).map z := Edge.ext ha.symm
  obtain rfl : b = (unitSquareEdge 0 1 1 1).map z := Edge.ext hb.symm
  obtain ⟨L⟩ := nonempty_isColimit_binaryCofan z h₀ h
  refine ⟨L.desc (BinaryCofan.mk p q), ⟨L.fac (BinaryCofan.mk p q) ⟨WalkingPair.left⟩,
    L.fac (BinaryCofan.mk p q) ⟨WalkingPair.right⟩⟩, fun m hm => ?_⟩
  refine BinaryCofan.IsColimit.hom_ext L (hm.1.trans ?_) (hm.2.trans ?_)
  · exact (L.fac (BinaryCofan.mk p q) ⟨WalkingPair.left⟩).symm
  · exact (L.fac (BinaryCofan.mk p q) ⟨WalkingPair.right⟩).symm

/-- A pullback square with zero last corner, read on its sides. -/
theorem existsUnique_lift (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₁ : IsZeroVertex C (z.app _ (unitSquareVertex 1 1)))
    (h : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x y Z t : C _⦋0⦌} (a : Edge Z x) (b : Edge Z y)
    (ha : z.app _ (unitSquareEdge 0 0 1 0).edge = a.edge)
    (hb : z.app _ (unitSquareEdge 0 0 0 1).edge = b.edge)
    (p : hoObj t ⟶ hoObj x) (q : hoObj t ⟶ hoObj y) :
    ∃! m : hoObj t ⟶ hoObj Z, m ≫ homMk a.toTruncated = p ∧ m ≫ homMk b.toTruncated = q := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨P, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨Q, rfl⟩ := TwoCells.exists_homMk_eq q
  have h₀ : IsZeroVertex C.op ((opSquare z).app _ (unitSquareVertex 0 0)) := by
    rw [opSquare_app_vertex, isZeroVertex_op_iff]
    exact h₁
  obtain ⟨m, ⟨hma, hmb⟩, huniq⟩ := existsUnique_desc (opSquare z) h₀
    ((isPullbackSquare_iff_opSquare z).1 h) (t := (opObjEquiv.symm t : C.op _⦋0⦌))
    (oppositeEdge a) (oppositeEdge b)
    (by
      refine Eq.trans ?_ (congrArg opObjEquiv.symm ha)
      refine congrArg (fun v => opObjEquiv.symm (z.app (op ⦋1⦌) v)) (Prod.ext ?_ ?_) <;>
        exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (by
      refine Eq.trans ?_ (congrArg opObjEquiv.symm hb)
      refine congrArg (fun v => opObjEquiv.symm (z.app (op ⦋1⦌) v)) (Prod.ext ?_ ?_) <;>
        exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (homotopyHom (oppositeEdge P)) (homotopyHom (oppositeEdge Q))
  obtain ⟨M, rfl⟩ := TwoCells.exists_homMk_eq m
  refine ⟨homMk (unoppositeEdge M).toTruncated,
    ⟨(homotopyHom_comp_eq_iff_opposite (unoppositeEdge M) a P).2 hma,
      (homotopyHom_comp_eq_iff_opposite (unoppositeEdge M) b Q).2 hmb⟩, fun n hn => ?_⟩
  obtain ⟨N, rfl⟩ := TwoCells.exists_homMk_eq n
  exact (homotopyHom_eq_iff_opposite N (unoppositeEdge M)).2 (huniq _
    ⟨(homotopyHom_comp_eq_iff_opposite N a P).1 hn.1,
      (homotopyHom_comp_eq_iff_opposite N b Q).1 hn.2⟩)

end InfinityCat
