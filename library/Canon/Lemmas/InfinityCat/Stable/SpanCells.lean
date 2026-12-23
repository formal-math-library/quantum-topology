import Canon.Lemmas.InfinityCat.Stable.SquareShapes
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# The cells of the span of the square

A simplex of the span with two equal neighbouring vertices is degenerate, and the others are
three vertices and two edges.

## Main definitions and results

* `InfinityCat.spanVertex`, `InfinityCat.spanEdge₁`, `InfinityCat.spanEdge₂`: the cells.
* `InfinityCat.squareSpan_induction`: a property of all simplices of the span holds as soon as it
  holds on the degenerate ones and on the cells.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A vertex of the span. -/
def spanVertex (i j : Fin 2) (h : i = 0 ∨ j = 0 := by decide) :
    (squareSpan : SSet.{u}) _⦋0⦌ :=
  ⟨unitSquareVertex i j, h.imp (fun h _ => h) fun h _ => h⟩

/-- The edge of the span to the right of its first corner. -/
def spanEdge₁ : (squareSpan : SSet.{u}) _⦋1⦌ :=
  ⟨(unitSquareEdge 0 0 1 0).edge, Or.inr fun l => by fin_cases l <;> rfl⟩

/-- The edge of the span below its first corner. -/
def spanEdge₂ : (squareSpan : SSet.{u}) _⦋1⦌ :=
  ⟨(unitSquareEdge 0 0 0 1).edge, Or.inl fun l => by fin_cases l <;> rfl⟩

/-- The coordinates of a simplex of the span determine it. -/
theorem squareSpan_ext {d : SimplexCategoryᵒᵖ} {x y : (squareSpan : SSet.{u}).obj d}
    (h : ∀ l, stdSimplex.asOrderHom x.1.1 l = stdSimplex.asOrderHom y.1.1 l ∧
      stdSimplex.asOrderHom x.1.2 l = stdSimplex.asOrderHom y.1.2 l) : x = y :=
  Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (h l).1)
    (SSet.stdSimplex.ext _ _ fun l => (h l).2))

/-- A simplex of the span with two equal neighbouring vertices is degenerate. -/
theorem mem_degenerate_squareSpan {a : ℕ} (κ : (squareSpan : SSet.{u}) _⦋a + 1⦌) (i : Fin (a + 1))
    (h₁ : stdSimplex.asOrderHom κ.1.1 i.castSucc = stdSimplex.asOrderHom κ.1.1 i.succ)
    (h₂ : stdSimplex.asOrderHom κ.1.2 i.castSucc = stdSimplex.asOrderHom κ.1.2 i.succ) :
    κ ∈ (squareSpan : SSet.{u}).degenerate (a + 1) := by
  have e : κ = (squareSpan : SSet.{u}).σ i ((squareSpan : SSet.{u}).δ i.succ κ) := by
    refine squareSpan_ext fun l => ?_
    show _ = stdSimplex.asOrderHom κ.1.1 (i.succ.succAbove (i.predAbove l)) ∧
      _ = stdSimplex.asOrderHom κ.1.2 (i.succ.succAbove (i.predAbove l))
    rcases eq_or_ne l i.succ with rfl | hl
    · rw [Fin.predAbove_succ_self, Fin.succAbove_succ_self]
      exact ⟨h₁.symm, h₂.symm⟩
    · rw [Fin.succ_succAbove_predAbove hl]
      exact ⟨rfl, rfl⟩
  rw [e]
  exact SSet.σ_mem_degenerate _ i _

/-- **The simplices of the span.**  They are degenerate or one of three vertices and two edges. -/
theorem squareSpan_induction {Q : ∀ (a : ℕ), (squareSpan : SSet.{u}) _⦋a⦌ → Prop}
    (hdeg : ∀ a κ, κ ∈ (squareSpan : SSet.{u}).degenerate a → Q a κ)
    (h₀ : Q 0 (spanVertex 0 0)) (h₁ : Q 0 (spanVertex 1 0)) (h₂ : Q 0 (spanVertex 0 1))
    (e₁ : Q 1 spanEdge₁) (e₂ : Q 1 spanEdge₂) : ∀ a κ, Q a κ
  | 0, κ => by
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : Fin 2, (x = 0 ∨ y = 0) ∧
        stdSimplex.asOrderHom κ.1.1 0 = x ∧ stdSimplex.asOrderHom κ.1.2 0 = y :=
      ⟨_, _, κ.2.imp (fun h => h 0) fun h => h 0, rfl, rfl⟩
    have key : κ = spanVertex x y hxy := squareSpan_ext fun l => by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨hx, hy⟩
    subst key
    clear hx hy
    match x, y, hxy with
    | 0, 0, _ => exact h₀
    | 1, 0, _ => exact h₁
    | 0, 1, _ => exact h₂
    | 1, 1, h => exact absurd h (by decide)
  | 1, κ => by
    obtain ⟨x, x', hx, hx'⟩ : ∃ x x', stdSimplex.asOrderHom κ.1.1 0 = x ∧
        stdSimplex.asOrderHom κ.1.1 1 = x' := ⟨_, _, rfl, rfl⟩
    obtain ⟨y, y', hy, hy'⟩ : ∃ y y', stdSimplex.asOrderHom κ.1.2 0 = y ∧
        stdSimplex.asOrderHom κ.1.2 1 = y' := ⟨_, _, rfl, rfl⟩
    by_cases h : x = x' ∧ y = y'
    · refine hdeg _ _ (mem_degenerate_squareSpan κ 0 ?_ ?_)
      exacts [hx.trans (h.1.trans hx'.symm), hy.trans (h.2.trans hy'.symm)]
    have hxx : x ≤ x' := hx ▸ hx' ▸ (stdSimplex.asOrderHom κ.1.1).monotone (Fin.zero_le _)
    have hyy : y ≤ y' := hy ▸ hy' ▸ (stdSimplex.asOrderHom κ.1.2).monotone (Fin.zero_le _)
    have hs : (x = 0 ∧ x' = 0) ∨ (y = 0 ∧ y' = 0) :=
      κ.2.imp (fun g => ⟨hx.symm.trans (g 0), hx'.symm.trans (g 1)⟩)
        fun g => ⟨hy.symm.trans (g 0), hy'.symm.trans (g 1)⟩
    have hc : (x = 0 ∧ x' = 1 ∧ y = 0 ∧ y' = 0) ∨ (x = 0 ∧ x' = 0 ∧ y = 0 ∧ y' = 1) := by
      revert h hxx hyy hs
      clear hx hx' hy hy'
      revert x x' y y'
      decide
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · convert e₁
      refine squareSpan_ext fun l => ?_
      fin_cases l
      exacts [⟨hx, hy⟩, ⟨hx', hy'⟩]
    · convert e₂
      refine squareSpan_ext fun l => ?_
      fin_cases l
      exacts [⟨hx, hy⟩, ⟨hx', hy'⟩]
  | a + 2, κ => by
    suffices ∃ i : Fin (a + 2), stdSimplex.asOrderHom κ.1.1 i.castSucc =
        stdSimplex.asOrderHom κ.1.1 i.succ ∧ stdSimplex.asOrderHom κ.1.2 i.castSucc =
          stdSimplex.asOrderHom κ.1.2 i.succ by
      obtain ⟨i, hi₁, hi₂⟩ := this
      exact hdeg _ _ (mem_degenerate_squareSpan κ i hi₁ hi₂)
    have key : ∀ u v w : Fin 2, u ≤ v → v ≤ w → u = v ∨ v = w := by decide
    let i₀ : Fin (a + 2) := 0
    let i₁ : Fin (a + 2) := 1
    have e : i₁.castSucc = i₀.succ := rfl
    have hle₀ : i₀.castSucc ≤ i₀.succ := Fin.castSucc_le_succ _
    have hle₁ : i₀.succ ≤ i₁.succ := Fin.succ_le_succ_iff.2 (Fin.zero_le _)
    rcases κ.2 with h | h
    · rcases key _ _ _ ((stdSimplex.asOrderHom κ.1.2).monotone hle₀)
        ((stdSimplex.asOrderHom κ.1.2).monotone hle₁) with g | g
      · exact ⟨i₀, (h _).trans (h _).symm, g⟩
      · exact ⟨i₁, (h _).trans (h _).symm, (congrArg _ e).trans g⟩
    · rcases key _ _ _ ((stdSimplex.asOrderHom κ.1.1).monotone hle₀)
        ((stdSimplex.asOrderHom κ.1.1).monotone hle₁) with g | g
      · exact ⟨i₀, g, (h _).trans (h _).symm⟩
      · exact ⟨i₁, (congrArg _ e).trans g, (h _).trans (h _).symm⟩

end InfinityCat
