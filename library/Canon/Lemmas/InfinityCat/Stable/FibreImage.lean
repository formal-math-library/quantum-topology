import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Fibres after a functor preserving colimits

A functor of stable infinity-categories that preserves small colimits carries a fibre to a fibre,
so a class of objects of the target closed under fibres pulls back to one closed under fibres.

See more: Lurie, *Higher algebra*, Proposition 1.1.4.1.

## Main results

* `InfinityCat.prop_app_of_isPullbackSquare`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A class closed under fibres contains the image of a fibre of two objects with images in it. -/
theorem prop_app_of_isPullbackSquare {C D : SSet.{u}} (hC : IsStableCategory C)
    (hD : IsStableCategory D) {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    [∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n)] (Q : D _⦋0⦌ → Prop)
    (hQ : ∀ (a b z y : D _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
      (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      SSet.IsZeroVertex D z → SSet.IsPullbackSquare τ₁ τ₂ → Q b → Q y → Q a)
    {a b z y : C _⦋0⦌} {f'' : Edge a z} {g : Edge z y} {g'' : Edge a b} {f : Edge b y}
    {h : Edge a y} {τ₁ : Edge.CompStruct f'' g h} {τ₂ : Edge.CompStruct g'' f h}
    (hz : SSet.IsZeroVertex C z) (hsq : SSet.IsPullbackSquare τ₁ τ₂) (hb : Q (F.app _ b))
    (hy : Q (F.app _ y)) : Q (F.app _ a) := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨q, q₁, q₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨hbq, hzq, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂
  have hq := (NerveSquare.isPullbackSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂).2 hsq
  have hd : ((unitSquareEdge 0 0 1 1).map q).edge = h.edge := by
    rw [← τ₁.d₁, ← q₁]
    exact ((unitSquareTriangle 0 1).map q).d₁.symm
  have ha : q.app _ (unitSquareVertex 0 0) = a :=
    ((unitSquareEdge 0 0 1 1).map q).src_eq.symm.trans ((congrArg (C.δ 1) hd).trans h.src_eq)
  have hyq : q.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 0 0 1 1).map q).tgt_eq.symm.trans ((congrArg (C.δ 0) hd).trans h.tgt_eq)
  have himage := (isPullbackSquare_iff_isPushoutSquare_of_stable hD (q ≫ F)).2
    (isPushoutSquare_comp_of_preserves ((preservesSmallColimits_iff F).1 hF _ inferInstance)
      ((isPullbackSquare_iff_isPushoutSquare_of_stable hC q).1 hq))
  rw [← ha]
  refine hQ _ _ _ _ _ _ _ _ _ _ _ ?_ himage ?_ ?_
  · exact isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero
      ((congrArg (SSet.IsZeroVertex C) hzq).mpr hz)
  · exact (congrArg (fun v => Q (F.app _ v)) hbq).mpr hb
  · exact (congrArg (fun v => Q (F.app _ v)) hyq).mpr hy

end InfinityCat
