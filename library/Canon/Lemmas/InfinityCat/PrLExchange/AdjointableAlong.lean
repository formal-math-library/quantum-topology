/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.AdjointableFamily
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CartesianHomotopyIndex
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare
import Canon.Lemmas.InfinityCat.Descent.TransportCartesian
import Canon.Lemmas.InfinityCat.PrLExchange.SquarePasting

/-!
# Right adjointable squares from functors with right adjoints

A square in the base of a fibration is right adjointable if the functors of its sides form a square
whose functors have right adjoints with an invertible mate.

## Main results

* `InfinityCat.isRightAdjointableSquare_of_along`
* `InfinityCat.IsRightAdjointableSquare.of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- The corners of a square. -/
abbrev SquareCorner : Type u :=
  ULift.{u} (Fin 2 × Fin 2)

/-- The corner `(i, j)`. -/
abbrev squareCorner (i j : Fin 2) : SquareCorner.{u} :=
  ⟨(i, j)⟩

/-- The sides and the diagonal of a square. -/
def cornerLe {i j k l : Fin 2} (h : i ≤ k := by decide) (h' : j ≤ l := by decide) :
    squareCorner.{u} i j ⟶ squareCorner k l :=
  homOfLE (show (i, j) ≤ (k, l) from ⟨h, h'⟩)

/-- The sides of a square lie over those of the category of corners. -/
theorem isoNerve_unitSquareEdge (i j k l : Fin 2) (h : i ≤ k) (h' : j ≤ l) :
    (prodStdSimplex.isoNerve.{u} 1 1).hom.app _ (unitSquareEdge i j k l h h').edge =
      ComposableArrows.mk₁ (cornerLe.{u} h h') :=
  nerve_ext_of_thin fun a => by
    fin_cases a <;> rfl

variable {P : Type u} [Category.{u} P] (m : SquareCorner.{u} ⥤ P) {g₀ : nerve P ⟶ S}

/-- **A square is right adjointable** if its functors form a right adjointable square. -/
theorem isRightAdjointableSquare_of_along [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : ∀ (y : X _⦋0⦌) (f : S _⦋1⦌), S.δ 0 f = q.app _ y →
      f = g₀.app _ (nerve.edgeMk
        (m.map (cornerLe (i := 0) (j := 1) (k := 1) (l := 1)))).edge →
        ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = f ∧ SSet.IsCartesianEdge q e)
    [InnerFibration (pullback.snd q g₀)]
    (h : IsRightAdjointableAlong (pullback.snd q g₀)
      (m.map (cornerLe (i := 0) (j := 0) (k := 1) (l := 0)))
      (m.map (cornerLe (i := 0) (j := 0) (k := 0) (l := 1)))
      (m.map (cornerLe (i := 1) (j := 0) (k := 1) (l := 1)))
      (m.map (cornerLe (i := 0) (j := 1) (k := 1) (l := 1)))) :
    IsRightAdjointableSquare q ((prodStdSimplex.isoNerve.{u} 1 1).hom ≫ nerveMap m ≫ g₀) := by
  let e := prodStdSimplex.isoNerve.{u} 1 1
  let τ := e.hom ≫ nerveMap m ≫ g₀
  let p := pullback.snd q g₀
  have sq : IsPullback (pullback.fst q g₀) p q g₀ := IsPullback.of_hasPullback _ _
  have : Quasicategory (pullback q g₀) := quasicategory_of_innerFibration p
  refine isRightAdjointableSquare_of_forall hq fun g hg hgc => ?_
  obtain ⟨s, hs, hs₀, hc⟩ := hq.exists_coCartesian_homotopy g τ hg.symm
  refine ⟨s, hs, hs₀, hc, ?_⟩
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ pullback q g₀ :=
    pullback.lift s (e.hom ≫ nerveMap m) (hs.trans (Category.assoc _ _ _).symm)
  have hz : z ≫ p = e.hom ≫ nerveMap m := pullback.lift_snd _ _ _
  have hzs : z ≫ pullback.fst q g₀ = s := pullback.lift_fst _ _ _
  have hzp (i j k l : Fin 2) (h₁ : i ≤ k) (h₂ : j ≤ l) :
      p.app _ ((unitSquareEdge i j k l h₁ h₂).map z).edge =
        ComposableArrows.mk₁ (m.map (cornerLe h₁ h₂)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) _).trans
      ((congrArg ((nerveMap m).app _) (isoNerve_unitSquareEdge i j k l h₁ h₂)).trans
        (CategoryTheory.nerveMap_app_mk₁ m _))
  have hzt (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌) :
      (pullback.fst q g₀).app _ (z.app _ x) = s.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hzs _) x
  have c (i : Fin 2) : IsCoCartesianEdge p
      ((unitSquareEdge i 0 i 1 le_rfl (by decide)).map z).edge := by
    exact .of_isPullback sq ((congrArg (IsCoCartesianEdge q) ((hzt _).trans
      (yonedaEquiv_const_comp s i).symm)).mpr (hc _))
  have d : SSet.IsCartesianEdge p ((unitSquareEdge 0 0 1 0).map z).edge := by
    exact IsCartesianEdge.of_isPullback sq ((congrArg (SSet.IsCartesianEdge q) ((hzt _).trans
      ((yonedaEquiv_ι_comp s 0).symm.trans (congrArg SSet.yonedaEquiv hs₀)))).mpr hgc)
  have hk := InfinityCat.IsCartesianEdge.isStronglyCartesian_homMk d _
    (hzp 0 0 1 0 (by decide) le_rfl)
  have key := h.preservesCartesianAlong _ inferInstance _ _ _
    ((c 0).isStronglyCocartesian_homMk _ (hzp 0 0 0 1 le_rfl (by decide)))
    ((c 1).isStronglyCocartesian_homMk _ (hzp 1 0 1 1 le_rfl (by decide)))
    (isHomLift_homMk p ((unitSquareEdge 0 1 1 1).map z) _ (hzp 0 1 1 1 (by decide) le_rfl))
    (homMk_square_comm z).symm
  have h₀₁ : (0 : Fin 2) ≤ 1 := Fin.zero_le _
  let a₀ := (unitSquareEdge.{u} 0 1 1 1 h₀₁ le_rfl).map z
  let a := a₀.edge
  have ha : (pullback.fst q g₀).app _ a = SSet.yonedaEquiv (ι₁ ≫ s) :=
    (hzt _).trans (yonedaEquiv_ι_comp s 1).symm
  have hpa : q.app _ ((pullback.fst q g₀).app _ a) = g₀.app _ (p.app _ a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) a
  obtain ⟨b, hb₀, hbq, hb⟩ := hq'
    ((pullback.fst q g₀).app _ ((pullback q g₀).δ 0 a))
    (g₀.app _ (p.app _ a)) (by
      rw [← hpa, δ_naturality_apply, δ_naturality_apply])
    (congrArg (g₀.app _) (hzp 0 1 1 1 h₀₁ le_rfl))
  obtain ⟨b', hb', hb'p⟩ := exists_app_of_isPullback sq b (p.app _ a) hbq
  have h₀ : (pullback q g₀).δ 0 b' = (pullback q g₀).δ 0 a :=
    app_ext_of_isPullback sq (by rw [δ_naturality_apply, hb', hb₀])
      (by rw [δ_naturality_apply, hb'p, δ_naturality_apply])
  have ν : SSet.IsCartesianEdge p a :=
    isCartesianEdge_of_isCartesian_homMk (ν := a₀)
      (e := Edge.mk b' rfl (h₀.trans a₀.tgt_eq))
      (hzp 0 1 1 1 h₀₁ le_rfl) (hb'p.trans (hzp 0 1 1 1 h₀₁ le_rfl))
      (IsCartesianEdge.of_isPullback sq (hb'.symm ▸ hb))
  rw [← ha]
  exact IsCartesianEdge.app_of_isPullback sq hq.1 ν hb hbq hb₀

/-- Right adjointable squares of a family restrict to those of a base change. -/
theorem IsRightAdjointableSquare.of_isPullback {X' S' : SSet.{u}} {t : X' ⟶ X} {q' : X' ⟶ S'}
    {j : S' ⟶ S} [Quasicategory S] [Quasicategory S'] (hq : IsCoCartesianFibration q)
    (sq : IsPullback t q' q j) (hc : ∀ (y : X _⦋0⦌) (f : S' _⦋1⦌), S.δ 0 (j.app _ f) = q.app _ y →
      ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = j.app _ f ∧ SSet.IsCartesianEdge q e)
    {τ : Δ[1] ⊗ Δ[1] ⟶ S'} (h : IsRightAdjointableSquare q (τ ≫ j)) :
    IsRightAdjointableSquare q' τ := by
  intro σ hσ hσc h₁
  have key := h (σ ≫ t) (by rw [Category.assoc, sq.w, ← Category.assoc, hσ]) (fun i => ?_) ?_
  · rw [← Category.assoc, SSet.yonedaEquiv_comp,
      Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq] at key
    exact key
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    let a := SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ)
    have ha : q.app _ (t.app _ a) = j.app _ (q'.app _ a) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) a
    obtain ⟨b, hb₀, hbq, hb⟩ := hc (t.app _ (X'.δ 0 a)) (q'.app _ a) (by
      rw [← ha, δ_naturality_apply, δ_naturality_apply])
    exact IsCartesianEdge.app_of_isPullback sq hq.1 (hσc i) hb hbq hb₀
  · rw [← Category.assoc, SSet.yonedaEquiv_comp,
      Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq]
    exact h₁

end InfinityCat

end
