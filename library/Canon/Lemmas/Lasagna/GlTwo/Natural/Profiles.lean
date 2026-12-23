/-
Time profiles of a cobordism.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.OfCobordism
import Mathlib.Analysis.Convex.Basic

/-!
# Profiles in time

A family over the time can be restricted to an open set of times.  Two monotone profiles with the
same ends are joined by their linear interpolations, transversal where one of the two moves, so
that their cobordisms have one map.

## Main definitions and results

* `LevelFamily.restrict`, `LevelFamily.IsTransversal.restrict`;
* `LevelFamily.isTransversal_interpolate`, `Lasagna.GlTwo.SpaceTheory.map_eq_of_profiles`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A family over fewer parameters. -/
def restrict (W : LevelFamily Q) (O : Set Q) (hO : IsOpen O) : LevelFamily Q where
  dom := W.dom ∩ O
  isOpen_dom' := W.isOpen_dom'.inter hO
  carrier := W.carrier
  proper' K hK := W.proper' K (hK.trans inter_subset_left)
  IsEquation := W.IsEquation
  isEquation' := W.isEquation'
  exists_equation' p hp hd := W.exists_equation' p hp hd.1
  compatible' := W.compatible'

/-- A path that stays among the fewer parameters stays transversal. -/
theorem IsTransversal.restrict {W : LevelFamily Q} {γ : ℝ → Q} (h : W.IsTransversal γ) {O : Set Q}
    (hO : IsOpen O) (hγ : ∀ t, γ t ∈ O) : (W.restrict O hO).IsTransversal γ :=
  ⟨h.1, h.2.1, fun t => ⟨h.2.2.1 t, hγ t⟩, h.2.2.2⟩

variable {W : LevelFamily ℝ} {σ σ' : ℝ → ℝ}

/-- Interpolations of monotone profiles are transversal. -/
theorem isTransversal_interpolate (hσ : W.IsTransversal σ) (hσ' : W.IsTransversal σ')
    (hdom : Convex ℝ W.dom) (hd : ∀ t, 0 ≤ deriv σ t) (hd' : ∀ t, 0 ≤ deriv σ' t)
    (hzero : ∀ t, deriv σ t = 0 → deriv σ' t = 0 → σ t = σ' t) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    W.IsTransversal fun t => (1 - u) * σ t + u * σ' t := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using hσ
  rcases hu.2.eq_or_lt with rfl | hu1
  · simpa using hσ'
  obtain ⟨ε, hε, hb, ht⟩ := hσ.2.1
  obtain ⟨ε', hε', hb', ht'⟩ := hσ'.2.1
  refine isTransversal_of_deriv ((contDiff_const.mul hσ.1).add (contDiff_const.mul hσ'.1))
    ⟨min ε ε', lt_min hε hε', fun t h => ?_, fun t h => ?_⟩
    (fun t => hdom (hσ.2.2.1 t) (hσ'.2.2.1 t) (by linarith) hu0.le (by ring)) fun t => ?_
  · rw [hb t (h.trans_le (min_le_left _ _)), hb' t (h.trans_le (min_le_right _ _))]
  · rw [ht t (by linarith [min_le_left ε ε']), ht' t (by linarith [min_le_right ε ε'])]
  have e : deriv (fun s => (1 - u) * σ s + u * σ' s) t = (1 - u) * deriv σ t + u * deriv σ' t :=
    (((hσ.1.differentiable (by simp) t).hasDerivAt.const_mul (1 - u)).add
      ((hσ'.1.differentiable (by simp) t).hasDerivAt.const_mul u)).deriv
  by_cases h : deriv σ t = 0 ∧ deriv σ' t = 0
  · refine Or.inr ?_
    rw [← hzero t h.1 h.2, ← add_mul, sub_add_cancel, one_mul]
    exact hσ.isRegular h.1
  · refine Or.inl (ne_of_gt ?_)
    rw [e]
    rcases not_and_or.1 h with h' | h'
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (by linarith) (lt_of_le_of_ne (hd t) (Ne.symm h'))) (mul_nonneg hu0.le (hd' t))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hd t))
        (mul_pos hu0 (lt_of_le_of_ne (hd' t) (Ne.symm h')))

end LevelFamily

open LevelFamily

/-- Cobordisms along monotone profiles with the same ends have one map, in the family and in any
family that a map of parameters leads to. -/
theorem SpaceTheory.map_eq_of_profiles {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily ℝ}
    {W' : LevelFamily Q} {f : ℝ → Q} (hf : ContDiff ℝ ∞ f)
    (htr : ∀ ρ : ℝ → ℝ, W.IsTransversal ρ → W'.IsTransversal fun t => f (ρ t))
    {σ σ' : ℝ → ℝ} (hσ : W.IsTransversal σ) (hσ' : W.IsTransversal σ') (hdom : Convex ℝ W.dom)
    (h0 : σ' 0 = σ 0) (h1 : σ' 1 = σ 1) (hd : ∀ t, 0 ≤ deriv σ t) (hd' : ∀ t, 0 ≤ deriv σ' t)
    (hzero : ∀ t, deriv σ t = 0 → deriv σ' t = 0 → σ t = σ' t)
    {L M : SpaceLink} {S S' : Knot.LinkCobordism L.2 M.2}
    (hS : W'.IsPathCobordism (fun t => f (σ t)) S)
    (hS' : W'.IsPathCobordism (fun t => f (σ' t)) S') : A.map S = A.map S' := by
  obtain ⟨ε, hε, hb, ht⟩ := hσ.2.1
  obtain ⟨ε', hε', hb', ht'⟩ := hσ'.2.1
  refine A.map_isotopic' _ _ (isotopicB_of_homotopy (W := W') (H := fun u t => f ((1 - u) * σ t + u * σ' t))
    (hf.comp (((contDiff_const.sub contDiff_fst).mul (hσ.1.comp contDiff_snd)).add
      (contDiff_fst.mul (hσ'.1.comp contDiff_snd))))
    (fun u hu => htr _ (isTransversal_interpolate hσ hσ' hdom hd hd' hzero hu))
    ⟨min ε ε', lt_min hε hε', fun u t => ⟨fun h => ?_, fun h => ?_⟩⟩ S S'
    (by simpa using hS) (by simpa using hS'))
  · rw [hb t (h.trans_le (min_le_left _ _)), hb' t (h.trans_le (min_le_right _ _)), h0]
    congr 1
    ring
  · rw [ht t (by linarith [min_le_left ε ε']), ht' t (by linarith [min_le_right ε ε']), h1]
    congr 1
    ring

end Lasagna.GlTwo

end
