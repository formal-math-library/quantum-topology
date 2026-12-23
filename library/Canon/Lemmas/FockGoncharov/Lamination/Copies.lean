/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Lamination.Taut
import Canon.Lemmas.Skein.Pushoff
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Parallel copies of the curves of a lamination

A curve of a lamination whose weight is a natural number `m` can be replaced by `m` parallel curves
of weight one. This file replaces all the curves of a collection at once and moves the result into
normal position.

## Main statements

* `FockGoncharov.exists_parallel_copies`: parallel copies of the curves of a curve system.
* `FockGoncharov.WeightedCurves.exists_isNormalSystem`: a collection with natural numbers as weights
  gives a normal curve system in which every homotopy class is met as often as its weight says.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E}

/-- **Parallel copies.** The curves `γ i` of a curve system can be replaced by `m i` parallel copies
each. -/
theorem exists_parallel_copies (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : Surface.IsCurveSystem γ) (m : Fin n → ℕ) :
    ∃ η : Fin (∑ i, m i) → ℝ → S, Surface.IsCurveSystem η ∧
      ∀ x, UnorientedHomotopic (η (finSigmaFinEquiv x)) (γ x.1) := by
  obtain ⟨b, hb, hb0⟩ := Skein.exists_isBandFamily_bandLevel_eq o hγ.isSmoothSimpleClosedCurve
    hγ.pairwise_disjoint_range
  -- the levels of the copies in the bands
  let l (x : Σ i, Fin (m i)) : ℝ := (x.2 : ℝ) / (2 * m x.1)
  have hm (x : Σ i, Fin (m i)) : (0 : ℝ) < m x.1 := by exact_mod_cast x.2.pos
  have hl (x : Σ i, Fin (m i)) : |l x| ≤ 1 := by
    have h1 : (x.2 : ℝ) ≤ m x.1 := by exact_mod_cast x.2.2.le
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith [hm x])]
    linarith [hm x]
  refine ⟨fun j s => b (finSigmaFinEquiv.symm j).1 (s, l (finSigmaFinEquiv.symm j)),
    ⟨fun j => hb.contMDiff_level _ _, fun j => hb.periodic_level _ _,
      fun j s => hb.mfderiv_level_ne_zero _ (hl _) s, fun i j s s' h => ?_,
      fun j s => hb.2.2.2.2 _ _ _ (hl _)⟩, fun x => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hb.2.2.2.1 _ _ _ _ _ _ (hl _) (hl _) h
    refine ⟨finSigmaFinEquiv.symm.injective ?_, h3⟩
    have hmi := hm (finSigmaFinEquiv.symm i)
    revert h1 h2 hmi
    generalize finSigmaFinEquiv.symm i = x
    generalize finSigmaFinEquiv.symm j = y
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    rintro rfl h2 hmi
    have h4 : (x : ℝ) = y := by
      have := (div_left_inj' (by positivity)).1 h2
      exact this
    rw [Fin.ext (by exact_mod_cast h4 : (x : ℕ) = y)]
  · dsimp only
    rw [Equiv.symm_apply_apply]
    have h1 : Surface.LoopHomotopic (fun s => b x.1 (s, l x)) fun s => b x.1 (s, 0) :=
      ⟨fun p => b x.1 (p.2, (1 - p.1) * l x), (hb.1 x.1).continuous.comp (by fun_prop),
        fun s => by simp, fun s => by simp, fun u s => hb.2.1 _ _ _⟩
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    refine h1.unorientedHomotopic.trans (Surface.LoopHomotopic.of_range_subset_range
      (hb.contMDiff_level _ _).continuous (hb.periodic_level _ _)
      (fun s s' h => (hb.2.2.2.1 _ _ _ _ _ _ h0 h0 h).2.2) (hγ.contMDiff _).continuous
      (hγ.periodic _) (fun s s' h => (hγ.eq_imp _ _ _ _ h).2) (hb0 x.1).le)

/-- **Curves of weight one.** If the weights of a collection of curves are natural numbers, then
there is a normal curve system in which every homotopy class occurs as often as its total weight
says. -/
theorem WeightedCurves.exists_isNormalSystem [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (L : WeightedCurves S)
    (m : Fin L.size → ℕ) (hm : ∀ i, L.weight i = m i) :
    ∃ (n : ℕ) (η : Fin n → ℝ → S), lam.IsNormalSystem η ∧
      ∀ N : (ℝ → S) → ℚ, (∀ γ γ', UnorientedHomotopic γ γ' → N γ = N γ') →
        ∑ j, N (η j) = ∑ i, L.weight i * N (L.curve i) := by
  obtain ⟨η₀, hη₀, hc⟩ := exists_parallel_copies o L.isCurveSystem m
  obtain ⟨η, hη, hH⟩ := exists_isNormalSystem_loopHomotopic h hη₀ fun j x hx => by
    obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective j
    obtain ⟨ε, -, hε⟩ := (hc y).symm.trans hx.unorientedHomotopic
    exact L.isCurveSystem.not_nullHomotopic o L.isSmoothMulticurve y.1 x hε
  refine ⟨_, η, hη, fun N hN => ?_⟩
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (x : Fin (m i)) : N (η (finSigmaFinEquiv ⟨i, x⟩)) = N (L.curve i) :=
    (hN _ _ (hH _).unorientedHomotopic).symm.trans (hN _ _ (hc ⟨i, x⟩))
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm, nsmul_eq_mul]

end FockGoncharov
