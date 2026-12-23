import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.SpanDiagram.Exchange
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# Right adjointable squares of a coCartesian fibration

A square in the base of a coCartesian fibration is right adjointable if pulling back along two
opposite sides commutes with pushing forward along the other two.  It suffices to find, over the
square and for every object over one corner, one square of the total space all of whose sides are
Cartesian or coCartesian.

## Main results

* `InfinityCat.IsCoCartesianFibration.isCoCartesianEdge_of_exchange`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

section Thin

variable {P : Type u} [Category.{v} P] [Quiver.IsThin P] {X : SSet.{max u v}} {p : X ⟶ nerve P}

/-- Exchange for squares over a thin category. -/
theorem isCoCartesianEdge_of_exchange_square [InnerFibration p] [Quasicategory X]
    {σ σ' : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ X} (h : σ' ≫ p = σ ≫ p)
    (hx : σ'.app _ (unitSquareVertex 1 0) = σ.app _ (unitSquareVertex 1 0))
    (h₀ : SSet.IsCartesianEdge p (σ.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : SSet.IsCartesianEdge p (σ.app _ (unitSquareEdge 0 1 1 1).edge))
    (hc : IsCoCartesianEdge p (σ.app _ (unitSquareEdge 1 0 1 1).edge))
    (h₀' : SSet.IsCartesianEdge p (σ'.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁' : SSet.IsCartesianEdge p (σ'.app _ (unitSquareEdge 0 1 1 1).edge))
    (hc₀' : IsCoCartesianEdge p (σ'.app _ (unitSquareEdge 0 0 0 1).edge))
    (hc₁' : IsCoCartesianEdge p (σ'.app _ (unitSquareEdge 1 0 1 1).edge)) :
    IsCoCartesianEdge p (σ.app _ (unitSquareEdge 0 0 0 1).edge) := by
  have hp (i j : Fin 2) : p.app _ (σ'.app _ (unitSquareVertex i j)) =
      p.app _ (σ.app _ (unitSquareVertex i j)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
  have hcomm {a b c x x' : X _⦋0⦌} (hx : x = x') {e : Edge a x} {f' : Edge x c} {f : Edge a b}
      {g : Edge b c} (hc : HomotopyCategory.homMk e.toTruncated ≫
          HomotopyCategory.homMk f'.toTruncated =
        HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated) :
      HomotopyCategory.homMk (e.ofEq rfl hx).toTruncated ≫
          HomotopyCategory.homMk (f'.ofEq hx rfl).toTruncated =
        HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated := by
    subst hx
    exact hc
  exact isCoCartesianEdge_of_exchange (homMk_square_comm σ) h₀ hc h₁
    (hcomm hx (homMk_square_comm σ')) h₀' hc₀' hc₁' h₁' (hp 0 0) (hp 0 1) (hp 1 1)

end Thin

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- **Exchange**: of two squares over one square and with one object `(1, 0)`, both with Cartesian
edges in the first direction and a coCartesian last edge in the second, both have a coCartesian
first edge or none. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_of_exchange (hq : IsCoCartesianFibration q)
    {σ σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (h : σ' ≫ q = σ ≫ q)
    (hx : σ'.app _ (unitSquareVertex 1 0) = σ.app _ (unitSquareVertex 1 0))
    (h₀ : SSet.IsCartesianEdge q (σ.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : SSet.IsCartesianEdge q (σ.app _ (unitSquareEdge 0 1 1 1).edge))
    (hc : IsCoCartesianEdge q (σ.app _ (unitSquareEdge 1 0 1 1).edge))
    (h₀' : SSet.IsCartesianEdge q (σ'.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁' : SSet.IsCartesianEdge q (σ'.app _ (unitSquareEdge 0 1 1 1).edge))
    (hc₀' : IsCoCartesianEdge q (σ'.app _ (unitSquareEdge 0 0 0 1).edge))
    (hc₁' : IsCoCartesianEdge q (σ'.app _ (unitSquareEdge 1 0 1 1).edge)) :
    IsCoCartesianEdge q (σ.app _ (unitSquareEdge 0 0 0 1).edge) := by
  let e : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ nerve (ULift.{u} (Fin 2 × Fin 2)) :=
    prodStdSimplex.isoNerve 1 1
  let g := e.inv ≫ σ ≫ q
  have sq : IsPullback (pullback.fst q g) (pullback.snd q g) q g := IsPullback.of_hasPullback q g
  have := (IsCoCartesianFibration.of_isPullback sq hq).1
  have : Quasicategory (pullback q g) := quasicategory_of_innerFibration (pullback.snd q g)
  have exists_lift (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hτ : τ ≫ q = σ ≫ q) :
      ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ pullback q g,
        s ≫ pullback.snd q g = e.hom ∧ s ≫ pullback.fst q g = τ :=
    ⟨pullback.lift τ e.hom (by rw [hτ, Iso.hom_inv_id_assoc]), pullback.lift_snd _ _ _,
      pullback.lift_fst _ _ _⟩
  obtain ⟨s, hs, hσ⟩ := exists_lift σ rfl
  obtain ⟨s', hs', rfl⟩ := exists_lift σ' h
  have hσ {n : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj n) :
      σ.app _ x = (pullback.fst q g).app _ (s.app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) x).symm
  rw [hσ, Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq]
  rw [hσ] at h₀ h₁ hc hx
  exact isCoCartesianEdge_of_exchange_square (hs'.trans hs.symm)
    (app_ext_of_isPullback sq hx
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hs'.trans hs.symm) _) _))
    (IsCartesianEdge.of_isPullback sq h₀) (IsCartesianEdge.of_isPullback sq h₁)
    (.of_isPullback sq hc) (IsCartesianEdge.of_isPullback sq h₀')
    (IsCartesianEdge.of_isPullback sq h₁') (.of_isPullback sq hc₀') (.of_isPullback sq hc₁')

end InfinityCat
