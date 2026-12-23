import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LevelSum
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.RationalFunction

/-!
# The coloured Jones invariant and the state sums of each level

An admissible state of one level is admissible at every larger one, and a fundamental shadow link
has at most one state for each colouring of its components.  So from some level on the state sum of
its shadow is the sum over the stable states, and these numbers determine the invariant.

## Main results

* `FundamentalShadowLink.eventually_isLevelState_iff`: the states of the large levels.
* `FurtherTheory.eventually_gleamedStateSum_shadow`: the values of the invariant.
* `FurtherTheory.eval_eq_coloredJonesInvariant_iff`: the rational function with these values.
-/

noncomputable section

open Filter TuraevViro
open scoped Real

variable {g : ℕ} (D : FundamentalShadowLink g) (c : ConnectedComponents D.link → ℕ)

namespace FundamentalShadowLink

variable {D c} in
/-- An admissible state stays admissible when the level grows. -/
theorem ShadowSum.IsLevelState.mono {r r' : ℕ} (h : r ≤ r') {s : D.Region → ℕ}
    (hs : IsLevelState D.Adjoins D.edgeRegions r c s) :
    IsLevelState D.Adjoins D.edgeRegions r' c s := by
  have hl : QuantumGroup.levelColors r ⊆ QuantumGroup.levelColors r' :=
    Finset.range_subset_range.2 (Nat.sub_le_sub_right h 1)
  refine ⟨fun Y => hl (hs.1 Y), hs.2.1, fun e => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs.2.2 e
  exact ⟨hl h1, hl h2, hl h3, h4, h5, h6, h7, h8.trans (by omega)⟩

/-- **From some level on** the admissible states are the stable ones. -/
theorem eventually_isLevelState_iff : ∀ᶠ r in atTop, ∀ s,
    ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s ↔
      ShadowSum.IsStableState D.Adjoins D.edgeRegions c s := by
  have h1 {r s} (hs : ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s) :
      s = c ∘ D.regionComponent :=
    funext fun Y => hs.2.1 Y _ ((D.adjoins_iff Y _).2 rfl)
  have h2 {r s} (hs : ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s) :
      ShadowSum.IsStableState D.Adjoins D.edgeRegions c s :=
    eventually_atTop.2 ⟨r, fun _ h => hs.mono h⟩
  by_cases h : ShadowSum.IsStableState D.Adjoins D.edgeRegions c (c ∘ D.regionComponent)
  · filter_upwards [h] with r hr s
    refine ⟨h2, fun hs => ?_⟩
    obtain ⟨r', hr'⟩ := hs.exists
    rwa [h1 hr']
  · refine Eventually.of_forall fun r s => ⟨h2, fun hs => ?_⟩
    obtain ⟨r', hr'⟩ := hs.exists
    exact absurd (h1 hr' ▸ hs) h

end FundamentalShadowLink

namespace FurtherTheory

/-- **The state sums of the shadow** at all large levels are values of the coloured Jones invariant
of the link. -/
theorem eventually_gleamedStateSum_shadow : ∀ᶠ r : ℕ in atTop,
    D.shadow.gleamedStateSum (fun _ => 0) c r =
      coloredJonesInvariant D c (Complex.exp (π * Complex.I / r)) := by
  obtain ⟨J, ⟨hJ, hu⟩, -⟩ := existsUnique_ratFunc_coloredJonesInvariant D c
  have ht : Tendsto (fun r : ℕ => Units.mk0 (Complex.exp (π * Complex.I / (4 * r)))
      (Complex.exp_ne_zero _)) atTop cofinite := by
    rw [← Units.val_injective.comap_cofinite_eq, tendsto_comap_iff]
    refine (tendsto_exp_cofinite.comp (tendsto_id.const_mul_atTop' two_pos)).congr fun r => ?_
    simp only [Function.comp_apply, id_eq, Nat.cast_mul, Nat.cast_two, Units.val_mk0, ← mul_assoc]
    norm_num
  filter_upwards [D.eventually_isLevelState_iff c, ht.eventually hu] with r hr hru
  have e : {s | FundamentalShadowLink.ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s} =
    {s | FundamentalShadowLink.ShadowSum.IsStableState D.Adjoins D.edgeRegions c s} := Set.ext hr
  rw [D.gleamedStateSum_shadow, e]
  refine hru.trans ?_
  rw [hJ, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  rw [mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]

/-- **The coloured Jones invariant is the rational function whose values are the state sums**: an
element of `ℚ(t)` is the invariant of the link if and only if, at every large level `r`, its value
at `t = e^{πi/r}` is the state sum of level `r` of the shadow. -/
theorem eval_eq_coloredJonesInvariant_iff (J : RatFunc ℚ) :
    (∀ t : ℂ, J.eval (algebraMap ℚ ℂ) t = coloredJonesInvariant D c t) ↔
      ∀ᶠ r : ℕ in atTop, J.eval (algebraMap ℚ ℂ) (Complex.exp (π * Complex.I / r)) =
        D.shadow.gleamedStateSum (fun _ => 0) c r := by
  refine ⟨fun h => (eventually_gleamedStateSum_shadow D c).mono fun r hr => (h _).trans hr.symm,
    fun h => ?_⟩
  obtain ⟨K, ⟨hK, -⟩, -⟩ := existsUnique_ratFunc_coloredJonesInvariant D c
  have h1 : ∀ᶠ a : ℂ in cofinite,
      J.eval (algebraMap ℚ ℂ) (a ^ 2) - K.eval (algebraMap ℚ ℂ) (a ^ 2) = 0 := by
    refine ((isRationalExpr_eval_sq J).sub (isRationalExpr_eval_sq K)).eventually_eq_zero
      (tendsto_exp_cofinite.frequently (Eventually.frequently ?_))
    filter_upwards [h, eventually_gleamedStateSum_shadow D c] with r hr hr'
    rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, hr,
      hr', hK, sub_self]
  have h2 : (fun t => K.eval (algebraMap ℚ ℂ) t) =ᶠ[cofinite]
      fun t => J.eval (algebraMap ℚ ℂ) t := by
    refine ((eventually_cofinite.1 h1).image (· ^ 2)).subset fun t ht => ?_
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t two_pos
    exact ⟨a, fun h => ht (sub_eq_zero.1 h).symm, rfl⟩
  intro t
  rw [hK, ← congrFun (toMeromorphicNFOn_eq_eval h2) t,
    congrFun (toMeromorphicNFOn_eq_eval EventuallyEq.rfl) t]

end FurtherTheory
