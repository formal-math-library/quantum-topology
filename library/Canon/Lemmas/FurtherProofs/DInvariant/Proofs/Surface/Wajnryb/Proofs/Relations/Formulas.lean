import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.BandTwists
import Canon.Surface.Wajnryb.Proofs.Relations.BandSigns
import Canon.Surface.Wajnryb.Proofs.Relations.GapTwist

/-!
# The formulas of the twists on the standard generators

The planar twist round the holes from the `i`-th to before the `j`-th conjugates the loops round
these holes by a power of their product `m` and multiplies the loops across them by it. The twist
along a positive band about the circle over the gap before the `k`-th hole fixes the loops across
the holes, and multiplies the loops round the two neighbouring holes by a power of
`(s (k - 1))⁻¹ * s k`, where `s g = 1`. One left-handed turn is `n = 1` for the first twist and
`n = -1` for the second.

## Main results

* `FurtherProofs.DInvariant.Canon.StandardSurface.loopAction_twist_x`,
  `FurtherProofs.DInvariant.Canon.StandardSurface.loopAction_twist_s`
* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_gapTwist`: a band about the gap circle
  with the formulas.
* `FurtherProofs.DInvariant.Canon.StandardSurface.loops_s_eq_one`: the convention `s g = 1` holds
  for the loops. -/

noncomputable section

open Set

open scoped Manifold ContDiff Real

open Canon.CharacterVariety.HandlebodyDensity

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon _root_.Canon.StandardSurface

open HandlebodyProfile RegularFunction

open Canon.Skein.Torus (planeManifoldOrientation)

variable {g i j k : ℕ}

/-- Beyond the last hole the loops across are trivial. -/
theorem loops_s_eq_one (hk : g ≤ k) : (loops g).s k = 1 := by
  show (crossing g (true, true) (true, false) k)⁻¹ = 1
  rw [crossing_eq_one_of_le hk, inv_one]

/-- The planar twist on the loops round the holes. -/
theorem loopAction_twist_x (h : i < j) (hj : j ≤ g) (n : ℤ) (k : ℕ) :
    loopAction (twist g h hj n) (twist_base h hj n) ((loops g).x k) =
      if i ≤ k ∧ k < j then
        ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j) ^ (-n) * (loops g).x k *
          ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j) ^ n
      else (loops g).x k := by
  have hA := (mapOfEq_twist_loops h hj n k).1
  have hA' := (mapOfEq_twist_loops h hj n (k + 1)).1
  simp only [prefixProd_upperLoop, inv_inv]
  simp only [loopAction, loops, upperLoop, map_mul, map_inv, hA, hA']
  rcases lt_trichotomy (k + 1) i with hk | hk | hk
  · simp only [show ¬(i ≤ k ∧ k < j) by omega, show ¬(i ≤ k + 1 ∧ k + 1 < j) by omega, if_false]
  · subst hk
    simp only [show ¬(k + 1 ≤ k ∧ k < j) by omega, show k + 1 ≤ k + 1 ∧ k + 1 < j by omega,
      if_false, and_self, if_true]
    group
  · rcases lt_trichotomy (k + 1) j with hk' | hk' | hk'
    · simp only [show i ≤ k ∧ k < j by omega, show i ≤ k + 1 ∧ k + 1 < j by omega, and_self,
        if_true]
      group
    · subst hk'
      simp only [show i ≤ k ∧ k < k + 1 by omega, show ¬(i ≤ k + 1 ∧ k + 1 < k + 1) by omega,
        if_false, and_self, if_true]
      generalize crossing g (true, true) (false, true) i = a
      generalize crossing g (true, true) (false, true) (k + 1) = b
      obtain ⟨m, rfl⟩ : ∃ m, b = m⁻¹ * a := ⟨a * b⁻¹, by group⟩
      rw [show a * (m⁻¹ * a)⁻¹ = m by group]
      group
    · simp only [show ¬(i ≤ k ∧ k < j) by omega, show ¬(i ≤ k + 1 ∧ k + 1 < j) by omega, if_false]

/-- The planar twist on the loops across the holes. -/
theorem loopAction_twist_s (h : i < j) (hj : j ≤ g) (n : ℤ) (k : ℕ) :
    loopAction (twist g h hj n) (twist_base h hj n) ((loops g).s k) =
      if i ≤ k ∧ k < j then
        (loops g).s k * ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j) ^ n
      else (loops g).s k := by
  simp only [prefixProd_upperLoop, inv_inv]
  simp only [loopAction, loops, arcLoop, map_inv, (mapOfEq_twist_loops h hj n k).2]
  split_ifs with hk
  · group
  · rw [one_mul]

/-- **The twist over a gap.** A positive band about the circle over the gap before the `k`-th
hole with the formulas of its twists. -/
theorem exists_gapTwist (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ (e : ℝ × ℝ → Surface g) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) e ∧
      range e ⊆ gap g k ∧ (range fun u : ℝ => e (u, 0)) = gap g k ∩ {p | incl p 1 = 0} ∧
      ∀ n : ℤ, ∃ hb : bandTwist he n (base g) = base g,
        (∀ l, loopAction (bandTwist he n) hb ((loops g).s l) = (loops g).s l) ∧
        ∀ l, loopAction (bandTwist he n) hb ((loops g).x l) =
          if l + 1 = k then (loops g).x l * (((loops g).s (k - 1))⁻¹ * (loops g).s k) ^ (-n)
          else if l = k then (((loops g).s (k - 1))⁻¹ * (loops g).s k) ^ n * (loops g).x l
          else (loops g).x l := by
  obtain ⟨e, he, hr, hcore, hs, hn⟩ := exists_gapBand hk hk0
  refine ⟨e, he, isOrientationPreserving_of_gapSigns he hk hs, hr, hcore, fun n => ?_⟩
  obtain ⟨hb, hfix, hA⟩ := hn n
  have hw : crossing g (true, true) (true, false) (k - 1) *
      crossing g (true, false) (true, true) k = ((loops g).s (k - 1))⁻¹ * (loops g).s k := by
    simp only [loops, arcLoop, inv_inv, mul_right_inj]
    exact (switch_inv _ _).symm
  rw [hw] at hA
  have hfix' : ∀ q q' l, l ≠ k ∨ q.1 = q'.1 →
      loopAction (bandTwist he n) hb (crossing g q q' l) = crossing g q q' l := hfix
  have hA' : loopAction (bandTwist he n) hb (crossing g (true, true) (false, true) k) =
      (((loops g).s (k - 1))⁻¹ * (loops g).s k) ^ n * crossing g (true, true) (false, true) k := hA
  refine ⟨hb, fun l => ?_, fun l => ?_⟩
  · show loopAction _ _ (arcLoop g l) = arcLoop g l
    rw [arcLoop, map_inv, hfix' (true, true) (true, false) l (.inr rfl)]
  · show loopAction _ _ (upperLoop g l) = _
    rw [upperLoop, map_mul, map_inv, show (loops g).x l = upperLoop g l from rfl, upperLoop]
    split_ifs with h1 h2
    · rw [hfix' _ _ l (.inl (by omega)), h1, hA', zpow_neg]
      group
    · subst h2
      rw [hA', hfix' _ _ (l + 1) (.inl (by omega)), mul_assoc]
    · rw [hfix' _ _ l (.inl h2), hfix' _ _ (l + 1) (.inl h1)]

end FurtherProofs.DInvariant.Canon.StandardSurface

end
