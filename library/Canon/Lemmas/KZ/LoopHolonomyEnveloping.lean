/-
The iterated-integral holonomy of piecewise smooth loops.
-/
import Canon.KZ.Holonomy
import Canon.Lemmas.KZ.LoopEnvelopingHopf
import Canon.Lemmas.KZ.LoopHolonomySeries

/-!
# The holonomy of a piecewise smooth loop

The series of iterated integrals along a piecewise smooth loop of configurations is the value of
the holonomy at its class; in particular it depends only on the class, and every class has a
piecewise smooth loop.

## Main results

* `KZ.holonomySeries_eq_envelopingHolonomy`, `KZ.exists_isPiecewiseSmooth_representative`.
-/

open Set ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open scoped unitInterval ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- The iterated integral of the pulled back forms is the iterated integral of their word. -/
theorem iteratedIntegral_pullbackCoeff (c : ℝ → Fin n → ℂ) : ∀ (k : ℕ)
    (w : Fin k → IncreasingPair n) (t : ℝ),
    iteratedIntegral k (fun i => pullbackCoeff n c (w i)) 0 t =
      FlatTransport.wordInt increasingPairForm c 0 k w t := by
  intro k
  induction k with
  | zero => exact fun w t => rfl
  | succ k ih =>
    intro w t
    rw [FlatTransport.wordInt_succ, iteratedIntegral]
    refine intervalIntegral.integral_congr fun s _ => ?_
    change iteratedIntegral k (fun i => pullbackCoeff n c (Fin.init w i)) 0 s * _ = _
    rw [ih (Fin.init w) s, increasingPairForm_apply]
    rfl

/-- **The holonomy series of a piecewise smooth loop is the holonomy of its class.** -/
theorem holonomySeries_eq_envelopingHolonomy (γ : Path x x)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) :
    holonomySeries n (pathPoints γ) = envelopingHolonomy x (MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  obtain ⟨N, τ, hτ, h0, h1, h⟩ := hγ
  refine GradedCompletion.ext fun k => (chordsEquiv ℂ n).injective ?_
  rw [chordsEquiv_component_envelopingHolonomy, component_loopHolonomy_eq_sum γ
    (τ := fun i => τ ⟨min i N, by omega⟩)
    (fun i j hij => hτ (Fin.mk_le_mk.2 (min_le_min_right N hij))) (N := N) (by simpa using h0)
    (by simpa [Fin.last] using h1) (fun i hi => ?_) k]
  · rw [component_apply, holonomySeries, PowerSeries.coeff_mk, seriesTerm, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, iteratedIntegral_pullbackCoeff, map_list_prod, List.map_ofFn]
    refine congrArg (fun l : List _ => _ • l.prod) (congrArg List.ofFn (funext fun i => ?_))
    rw [chordFamily_of_ne ℂ n (w i).2.ne, HorizontalAlgebra.chord]
    exact chordsEquiv_genChord _
  · have h' := h ⟨i, hi⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h'
    simp only [Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    exact h'.of_le (WithTop.coe_le_coe.2 le_top)

/-- Every class of loops has a piecewise smooth representative. -/
theorem exists_isPiecewiseSmooth_representative (g : LoopGroup x) :
    ∃ γ : Path x x, IsPiecewiseSmooth (pathPoints γ) 0 1 ∧
      g = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨δ, N, hN, hg, h⟩ := exists_piecewise_smooth_representative g
  refine ⟨δ, ⟨N, fun i => (i : ℝ) / N, fun i j hij => ?_, by simp, ?_, fun i => ?_⟩, hg⟩
  · have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg N)
  · simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne')]
  · simpa using h i.val i.isLt

end KZ

end
