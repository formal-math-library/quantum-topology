/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LinearSymbol

/-!
# Thom maps of sums of lines are injective

The exterior product with the class of a linear symbol on a sum of `n` lines, between
representations of total dimension `2 ^ n`, is injective: in suitable bases the symbol extends a
linear symbol on the lines after the first by the first line, so the product is the product with
the Bott element of the first line after the product with the class of that symbol.

## Main results

* `KTheory.linesConsHomeomorph`: a sum of lines as the product of the first with the others.
* `KTheory.IsLinearSymbol.exists_bottMul_factor`: one line factors off.
* `KTheory.IsLinearSymbol.exteriorMul_injective`: the injectivity.
-/

open Filter Matrix Topology
open scoped OnePoint ComplexConjugate

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}

/-- A sum of lines is the product of the first line with the sum of the others. -/
def linesConsHomeomorph (χ : Fin (n + 1) → (G →ₜ* Circle)) :
    WeightLine (χ 0) × LinesSpace (fun i => χ i.succ) ≃ₜ LinesSpace χ where
  toEquiv := Fin.consEquiv fun i => WeightLine (χ i)
  continuous_toFun :=
    continuous_pi fun i => Fin.cases continuous_fst
      (fun j => (continuous_apply j).comp continuous_snd) i
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

/-- The splitting of a sum of lines is equivariant. -/
theorem linesConsHomeomorph_smul (χ : Fin (n + 1) → (G →ₜ* Circle)) (g : G)
    (x : WeightLine (χ 0) × LinesSpace (fun i => χ i.succ)) :
    linesConsHomeomorph χ (g • x) = g • linesConsHomeomorph χ x :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The coordinates of a point given by its first line and the others. -/
theorem linesCoord_linesConsHomeomorph (χ : Fin (n + 1) → (G →ₜ* Circle))
    (x : WeightLine (χ 0) × LinesSpace (fun i => χ i.succ)) :
    linesCoord (linesConsHomeomorph χ x) =
      Fin.cons (WeightLine.toComplex (χ 0) x.1) (linesCoord x.2) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

namespace IsLinearSymbol

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R))
  (hσ : ∀ g, Continuous (σ g))

universe v

/-- **One line factors off.**  The exterior product with the class of a linear symbol on `n + 1`
lines, in coordinates that split off the first line, is the product with the Bott element of
that line after the exterior product with the class of a linear symbol on the others. -/
theorem exists_bottMul_factor [CompleteSpace R] {χ : Fin (n + 1) → (G →ₜ* Circle)} {ι κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ}
    {π : G →* Matrix κ κ ℂ} {L : (Fin (n + 1) → ℂ) →ₗ[ℝ] Matrix κ ι ℂ}
    (h : IsLinearSymbol χ ρ π L) (hcard : Fintype.card ι + Fintype.card κ = 2 ^ (n + 1)) :
    ∃ (p : ι → Prop) (_ : DecidablePred p) (ρ' : G →* Matrix {i // p i} {i // p i} ℂ)
      (π' : G →* Matrix {i // ¬p i} {i // ¬p i} ℂ)
      (M : (Fin n → ℂ) →ₗ[ℝ] Matrix {i // ¬p i} {i // p i} ℂ)
      (hM : IsLinearSymbol (fun i => χ i.succ) ρ' π' M),
      Fintype.card {i // p i} + Fintype.card {i // ¬p i} = 2 ^ n ∧
      ∀ y, equivariantK0.map (collapseCurry (WeightLine (χ 0)) (LinesSpace fun i => χ i.succ))
          (collapseCurry_onePointAction (WeightLine (χ 0)) (LinesSpace fun i => χ i.succ) σ hσ)
        (equivariantK0.map (onePointPullback (linesConsHomeomorph χ))
          (onePointPullback_onePointAction (linesConsHomeomorph_smul χ) σ hσ)
          (exteriorMul (LinesSpace χ) σ hσ
            (h.isProperSymbol.symbolClass h.continuous_source h.continuous_target) y)) =
        bottMul (χ 0) (onePointAction _ σ hσ) (continuous_onePointAction _ σ hσ)
          (exteriorMul _ σ hσ
            (hM.isProperSymbol.symbolClass hM.continuous_source hM.continuous_target) y) := by
  obtain ⟨p, hp, ρ', π', M, U, W, hM, hU, hU', hW, hW', hρU, hπW, hLU⟩ := h.exists_splitting
  have hcard' : Fintype.card {i // p i} + Fintype.card {i // ¬p i} = 2 ^ n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl p)]
    rw [← h.card_eq, pow_succ] at hcard
    omega
  set e := linesConsHomeomorph χ
  have he := linesConsHomeomorph_smul χ
  have hclass : (hM.isProperSymbol.lineSymbol (χ 0)).symbolClass
      (continuous_blockRep hM.continuous_source
        (continuous_charTwist (χ 0) hM.continuous_target))
      (continuous_blockRep (continuous_charTwist (χ 0) hM.continuous_source)
        hM.continuous_target) =
      (h.isProperSymbol.comp_homeomorph e he).symbolClass h.continuous_source
        h.continuous_target := by
    have hnorm : (fun x => linesNorm (linesCoord (e x))) =
        lineNorm (χ 0) (fun x : LinesSpace fun i => χ i.succ => linesNorm (linesCoord x)) :=
      funext fun x => by
        rw [linesCoord_linesConsHomeomorph, linesNorm_cons]
        rfl
    suffices ∀ q, q = lineNorm (χ 0) (fun x : LinesSpace fun i => χ i.succ =>
          linesNorm (linesCoord x)) → ∀ hs : IsProperSymbol ρ π
            (fun x => L (linesCoord (e x))) q,
        (hM.isProperSymbol.lineSymbol (χ 0)).symbolClass
          (continuous_blockRep hM.continuous_source
            (continuous_charTwist (χ 0) hM.continuous_target))
          (continuous_blockRep (continuous_charTwist (χ 0) hM.continuous_source)
            hM.continuous_target) =
          hs.symbolClass h.continuous_source h.continuous_target from
      this _ hnorm _
    rintro q rfl hs
    exact hs.symbolClass_conj (hM.isProperSymbol.lineSymbol (χ 0)) U W hU hU' hW hW' hρU hπW
      (fun x => by rw [linesCoord_linesConsHomeomorph]; exact hLU _ _) _ _ _ _
  have key : ∀ y, equivariantK0.map (collapseCurry (WeightLine (χ 0))
      (LinesSpace fun i => χ i.succ))
        (collapseCurry_onePointAction (WeightLine (χ 0)) (LinesSpace fun i => χ i.succ) σ hσ)
      (equivariantK0.map (onePointPullback e) (onePointPullback_onePointAction he σ hσ)
        (exteriorMul (LinesSpace χ) σ hσ
          (h.isProperSymbol.symbolClass h.continuous_source h.continuous_target) y)) =
      bottMul (χ 0) (onePointAction _ σ hσ) (continuous_onePointAction _ σ hσ)
        (exteriorMul _ σ hσ
          (hM.isProperSymbol.symbolClass hM.continuous_source hM.continuous_target) y) :=
    fun y => (congrArg _ ((map_onePointPullback_exteriorMul σ hσ e he _ y).trans
      (congrArg (fun b => exteriorMul _ σ hσ b y)
        ((h.isProperSymbol.map_symbolClass_comp e he h.continuous_source
          h.continuous_target).trans hclass.symm)))).trans
      (hM.isProperSymbol.exteriorMul_lineSymbol (χ 0) σ hσ hM.continuous_source
        hM.continuous_target y)
  exact ⟨p, hp, ρ', π', M, hM, hcard', key⟩

/-- The exterior product with the class of a linear symbol on `n` lines between representations
of total dimension `2 ^ n` is injective. -/
theorem exteriorMul_injective [CompleteSpace R] :
    ∀ {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} {ι κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
      [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
      {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L),
      Fintype.card ι + Fintype.card κ = 2 ^ n →
      Function.Injective (exteriorMul (LinesSpace χ) σ hσ
        (h.isProperSymbol.symbolClass h.continuous_source h.continuous_target)) := by
  intro n
  induction n with
  | zero =>
    intro χ ι κ _ _ _ _ ρ π L h hcard
    exact h.isProperSymbol.exteriorMul_injective_of_subsingleton σ hσ _ _ hcard
  | succ n ih =>
    intro χ ι κ _ _ _ _ ρ π L h hcard
    obtain ⟨p, hp, ρ', π', M, hM, hcard', key⟩ := h.exists_bottMul_factor σ hσ hcard
    intro y₁ y₂ hy
    refine ih hM hcard' (bottMul_injective (χ 0) (onePointAction _ σ hσ)
      (continuous_onePointAction _ σ hσ) ?_)
    rw [← key, ← key, hy]

end IsLinearSymbol

end KTheory
