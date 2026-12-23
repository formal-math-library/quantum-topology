/-
Bounded increasing functions of the line through given points.
-/
import Canon.Lemmas.Tangle.ProductClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bounded increasing interpolation

A finite increasing list of pairs of numbers, with second entries strictly inside an interval, is
the graph at its places of a smooth function of the line with positive derivative and values in
the interval.

## Main results

* `LatticeConjectures.Skein.exists_bounded_interpolation`: the interpolation.
-/

open Set
open scoped ContDiff

namespace LatticeConjectures.Skein

/-- Smooth functions with positive derivative and values in a given open interval take any
increasing values inside it at any increasing places. -/
theorem exists_bounded_interpolation {lo hi : ℝ} (hlh : lo < hi) (l : List (ℝ × ℝ))
    (hl : l.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2) (hmem : ∀ p ∈ l, p.2 ∈ Ioo lo hi) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 < deriv a x) ∧ (∀ x, a x ∈ Ioo lo hi) ∧
      ∀ p ∈ l, a p.1 = p.2 := by
  have hd : 0 < hi - lo := sub_pos.2 hlh
  have hpi := Real.pi_pos
  let lift : ℝ → ℝ := fun y => Real.tan (Real.pi * ((y - lo) / (hi - lo) - 1 / 2))
  have harg : ∀ y ∈ Ioo lo hi, Real.pi * ((y - lo) / (hi - lo) - 1 / 2) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun y hy => by
    have h1 : 0 < (y - lo) / (hi - lo) := div_pos (sub_pos.2 hy.1) hd
    have h2 : (y - lo) / (hi - lo) < 1 := by rw [div_lt_one hd]; linarith [hy.2]
    constructor <;> nlinarith
  have hlift : ∀ y ∈ Ioo lo hi, ∀ y' ∈ Ioo lo hi, y < y' → lift y < lift y' :=
    fun y hy y' hy' h => Real.tan_lt_tan_of_lt_of_lt_pi_div_two (harg y hy).1 (harg y' hy').2
      (mul_lt_mul_of_pos_left (by gcongr) hpi)
  set xs := l.map Prod.fst
  set ys := l.map fun p => lift p.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ t ∈ xs ++ ys, m < t := by
    obtain ⟨m, hm⟩ := (xs ++ ys).toFinset.bddBelow
    exact ⟨m - 1, fun t ht => by linarith [hm (List.mem_toFinset.2 ht)]⟩
  have hcons : ∀ zs : List ℝ, (∀ t ∈ zs, m < t) → zs.Pairwise (· < ·) →
      (m :: zs).Pairwise (· < ·) := fun zs h h' => List.pairwise_cons.2 ⟨h, h'⟩
  obtain ⟨g, hg, -, hgm⟩ := TangleB.exists_isIncrDiffeo_map_eq xs ys m (by simp [xs, ys])
    (hcons xs (fun t ht => hm t (List.mem_append_left _ ht))
      (List.pairwise_map.2 (hl.imp fun h => h.1)))
    (hcons ys (fun t ht => hm t (List.mem_append_right _ ht))
      (List.pairwise_map.2 (hl.imp_of_mem fun {p q} hp hq h =>
        hlift _ (hmem p hp) _ (hmem q hq) h.2)))
  refine ⟨fun x => lo + (hi - lo) * (Real.arctan (g x) / Real.pi + 1 / 2), ?_, fun x => ?_,
    fun x => ?_, fun p hp => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul
      (((Real.contDiff_arctan.comp hg.1).div_const _).add contDiff_const))
  · have h : HasDerivAt g (deriv g x) x :=
      ((hg.1.differentiable (by simp)) x).hasDerivAt
    rw [(((((h.arctan).div_const Real.pi).add_const (1 / 2 : ℝ)).const_mul (hi - lo)).const_add
      lo).deriv]
    have := hg.2.1 x
    positivity
  · have h1 := Real.neg_pi_div_two_lt_arctan (g x)
    have h2 := Real.arctan_lt_pi_div_two (g x)
    have h3 : 0 < Real.arctan (g x) / Real.pi + 1 / 2 := by
      have : -(1 / 2) < Real.arctan (g x) / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
      linarith
    have h4 : Real.arctan (g x) / Real.pi + 1 / 2 < 1 := by
      have : Real.arctan (g x) / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
      linarith
    constructor <;> nlinarith
  · have hgp : g p.1 = lift p.2 := by
      have h : l.map (fun q => g q.1) = l.map fun q => lift q.2 := by
        simpa [xs, ys, Function.comp_def] using hgm
      exact (List.map_inj_left.1 h) p hp
    obtain ⟨ha, hb⟩ := harg p.2 (hmem p hp)
    change lo + (hi - lo) * (Real.arctan (g p.1) / Real.pi + 1 / 2) = p.2
    rw [hgp, Real.arctan_tan ha hb]
    field_simp
    ring

end LatticeConjectures.Skein
