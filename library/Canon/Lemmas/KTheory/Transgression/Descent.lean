/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexBoundary

/-!
# Cocycles that bound by descent

Let simplices lift along a map `q : Q → Y`.  A cocycle of `Y` whose pull-back to `Q` bounds a
cochain `β` is itself a coboundary when the values of `β` on simplices with one image differ by a
function on pairs of paths that is additive up to a function on the triples of points of a fibre.

## Main results

* `Supplements.mem_singularCoboundaries_of_descent`
-/

open AlgebraicTopology SingularSimplex

noncomputable section

namespace Supplements

/-- A vertex of a face. -/
theorem simplexFace_vertex {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    simplexFace i (stdSimplex.vertex k) = stdSimplex.vertex (i.succAbove k) :=
  stdSimplex.map_vertex _ _

variable {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)}

/-- **Descent**: a cocycle of the base bounds when it bounds upstairs a cochain that changes along
the fibres by a coboundary in the sense of Čech. -/
theorem mem_singularCoboundaries_of_descent
    (hq : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), Y)),
      ∃ τ : C(stdSimplex ℝ (Fin (n + 1)), Q), q.comp τ = σ)
    {ω : singularCochain Y ℤ 3} {β : singularCochain Q ℤ 2}
    (hβ : singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω)
    (γ : C(stdSimplex ℝ (Fin 2), Q) → C(stdSimplex ℝ (Fin 2), Q) → ℤ) (f : Q → Q → Q → ℤ)
    (h₁ : ∀ x y : C(stdSimplex ℝ (Fin 3), Q), q.comp x = q.comp y →
      β (ofMap y) - β (ofMap x) = ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        γ (x.comp (simplexFace i)) (y.comp (simplexFace i)))
    (h₂ : ∀ x y z : C(stdSimplex ℝ (Fin 2), Q), q.comp x = q.comp y → q.comp y = q.comp z →
      γ x y + γ y z - γ x z =
        f (x (stdSimplex.vertex 1)) (y (stdSimplex.vertex 1)) (z (stdSimplex.vertex 1)) -
          f (x (stdSimplex.vertex 0)) (y (stdSimplex.vertex 0)) (z (stdSimplex.vertex 0)))
    (h₃ : ∀ x y z w : Q, q x = q y → q y = q z → q z = q w →
      f y z w - f x z w + f x y w - f x y z = 0) :
    ω ∈ singularCoboundariesB ℤ Y ℤ 3 := by
  choose s hs using fun y : Y => hq 0 (ContinuousMap.const _ y)
  have hs : ∀ y, q (s y default) = y := fun y => congrArg (fun k => k default) (hs y)
  choose s₁ hs₁ using hq 1
  choose s₂ hs₂ using hq 2
  let g : Q → Q → ℤ := fun x y => f (s (q x) default) x y
  let γ' : C(stdSimplex ℝ (Fin 2), Q) → C(stdSimplex ℝ (Fin 2), Q) → ℤ := fun x y =>
    γ x y - (g (x (stdSimplex.vertex 1)) (y (stdSimplex.vertex 1)) -
      g (x (stdSimplex.vertex 0)) (y (stdSimplex.vertex 0)))
  have hg : ∀ x y z : Q, q x = q y → q y = q z → f x y z = g x y + g y z - g x z :=
    fun x y z hxy hyz => by
      have h := h₃ (s (q x) default) x y z (hs _) hxy hyz
      have e : g y z = f (s (q x) default) y z := congrArg (fun t => f (s t default) y z) hxy.symm
      rw [e]
      linarith
  have hadd : ∀ x y z, q.comp x = q.comp y → q.comp y = q.comp z → γ' x y + γ' y z = γ' x z :=
    fun x y z hxy hyz => by
      have h := h₂ x y z hxy hyz
      have hp : ∀ p, q (x p) = q (y p) := fun p => congrArg (fun k => k p) hxy
      have hp' : ∀ p, q (y p) = q (z p) := fun p => congrArg (fun k => k p) hyz
      rw [hg _ _ _ (hp _) (hp' _), hg _ _ _ (hp _) (hp' _)] at h
      simp only [γ']
      linarith
  let b : singularCochain Q ℤ 1 := fun e => γ' (s₁ (q.comp (toMap e))) (toMap e)
  have hb : ∀ x y : C(stdSimplex ℝ (Fin 2), Q), q.comp x = q.comp y →
      γ' x y = b (ofMap y) - b (ofMap x) := fun x y hxy => by
    have h := hadd (s₁ (q.comp x)) x y (hs₁ _) hxy
    have e : b (ofMap y) = γ' (s₁ (q.comp x)) y := congrArg (fun t => γ' (s₁ t) y) hxy.symm
    have e' : b (ofMap x) = γ' (s₁ (q.comp x)) x := rfl
    rw [e, e', ← h]
    abel
  let β' : singularCochain Q ℤ 2 := β - singularCoboundary ℤ Q ℤ 1 b
  have hδ : ∀ x : C(stdSimplex ℝ (Fin 3), Q), singularCoboundary ℤ Q ℤ 1 b (ofMap x) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • b (ofMap (x.comp (simplexFace i))) := fun x => rfl
  have hβ' : ∀ x y : C(stdSimplex ℝ (Fin 3), Q), q.comp x = q.comp y →
      β' (ofMap y) = β' (ofMap x) := fun x y hxy => by
    let G : Fin 3 → ℤ := fun k => g (x (stdSimplex.vertex k)) (y (stdSimplex.vertex k))
    have e : ∀ i : Fin 3, γ (x.comp (simplexFace i)) (y.comp (simplexFace i)) =
        b (ofMap (y.comp (simplexFace i))) - b (ofMap (x.comp (simplexFace i))) +
          (G (i.succAbove 1) - G (i.succAbove 0)) := fun i => by
      rw [← hb _ _ (congrArg (fun k => k.comp (simplexFace i)) hxy)]
      simp only [γ', G, ContinuousMap.comp_apply, simplexFace_vertex, sub_add_cancel]
    have h := h₁ x y hxy
    have h₀ : (0 : Fin 3).succAbove 1 = 2 ∧ (0 : Fin 3).succAbove 0 = 1 ∧
        (1 : Fin 3).succAbove 1 = 2 ∧ (1 : Fin 3).succAbove 0 = 0 ∧
        (2 : Fin 3).succAbove 1 = 1 ∧ (2 : Fin 3).succAbove 0 = 0 := by decide
    simp only [Fin.sum_univ_three, e, h₀] at h
    simp only [β', Pi.sub_apply, hδ, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow,
      one_pow, one_smul, neg_smul] at h ⊢
    linarith
  let ε : singularCochain Y ℤ 2 := fun σ => β' (ofMap (s₂ (toMap σ)))
  have hε : β' = singularCochainMap ℤ ℤ 2 q ε := funext fun σ => by
    obtain ⟨σ, rfl⟩ : ∃ σ', ofMap σ' = σ := ⟨_, ofMap_toMap σ⟩
    exact hβ' _ _ (hs₂ (q.comp σ))
  refine ⟨ε, funext fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := hq 3 (toMap σ)
  have e : singularCochainMap ℤ ℤ 3 q (singularCoboundary ℤ Y ℤ 2 ε) =
      singularCochainMap ℤ ℤ 3 q ω := by
    rw [singularCochainMap_singularCoboundary, ← hε, ← hβ, map_sub, singularCoboundary_sq_apply,
      sub_zero]
  have e' : ofMap (q.comp τ) = σ := by rw [hτ, ofMap_toMap]
  rw [← e']
  exact congrFun e (ofMap τ)

end Supplements
