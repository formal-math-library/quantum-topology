/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Bend
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.UnitInterval

/-!
# A star moved onto a smaller one along the rays

Two sizes `g` and `k` about one point.  An isotopy moves points inwards on their rays and at its end
takes the union of the units of the two sizes onto the unit of `k`.  Only points that are smaller
for `g` than for `k` and near the unit of `g` move.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsSize`: sizes.

## Main results

* `FurtherTheorems.GraphHQFT.exists_isotopy_ray`: the isotopy.
-/

open Set Filter Topology FieldTheoryResults.CutExterior
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A size**: a continuous function that grows linearly on the rays from the origin. -/
structure IsSize (g : V → ℝ) : Prop where
  continuous : Continuous g
  smul : ∀ (a : ℝ) v, 0 ≤ a → g (a • v) = a * g v

theorem IsSize.map_zero {g : V → ℝ} (hg : IsSize g) : g 0 = 0 := by
  simpa using hg.smul 0 0 le_rfl

/-- The move along the rays that bends the size `g` from the knot `a` to the knot `b`. -/
def rayMove (g : V → ℝ) (h a b : ℝ) (v : V) : V :=
  (bend (1 / 6) a b h (g v) / g v) • v

variable {g k : V → ℝ} {h a b : ℝ} (hg : IsSize g) (hpos : ∀ v ≠ 0, 0 < g v)

include hpos in
theorem rayMove_of_eq {v : V} (hv : bend (1 / 6) a b h (g v) = g v) : rayMove g h a b v = v := by
  rcases eq_or_ne v 0 with rfl | h
  · exact smul_zero _
  · rw [rayMove, hv, div_self (hpos v h).ne', one_smul]

include hg hpos

/-- The move is continuous in the point and in the knots. -/
theorem continuous_rayMove {T : Type*} [TopologicalSpace T] {A B : T × V → ℝ}
    (hA : ContinuousOn A {p | p.2 ≠ 0}) (hB : ContinuousOn B {p | p.2 ≠ 0})
    (h₁ : ∀ p, p.2 ≠ 0 → A p ∈ Ioo (1 / 6) h) :
    Continuous fun p : T × V => rayMove g h (A p) (B p) p.2 := by
  have hgc : Continuous fun p : T × V => g p.2 := hg.continuous.comp continuous_snd
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · refine continuousAt_snd.congr ?_
    filter_upwards [hgc.continuousAt.eventually_lt continuousAt_const
      (show g p.2 < 1 / 6 by rw [hp, hg.map_zero]; norm_num)] with q hq
    by_cases hq₀ : q.2 = 0
    · rw [hq₀, rayMove, smul_zero]
    · exact (rayMove_of_eq hpos (bend_of_le (h₁ q hq₀).1 hq.le)).symm
  · have hc : Continuous fun q : {p : T × V | p.2 ≠ 0} =>
        bend (1 / 6) (A q) (B q) h (g q.1.2) :=
      continuous_bend continuous_const hA.domRestrict hB.domRestrict continuous_const
        (hgc.comp continuous_subtype_val) (fun q => (sub_pos.2 (h₁ q q.2).1).ne')
          fun q => (sub_pos.2 (h₁ q q.2).2).ne'
    have hd : ContinuousOn (fun p : T × V => rayMove g h (A p) (B p) p.2) {p | p.2 ≠ 0} :=
      ((continuousOn_iff_continuous_domRestrict.2 hc).div hgc.continuousOn
        fun q hq => (hpos q.2 hq).ne').smul continuousOn_snd
    exact hd.continuousAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp)

/-- The inverse exchanges the knots. -/
theorem rayMove_rayMove {v : V} (ha : a ∈ Ioo (1 / 6) h) (hb : b ∈ Ioo (1 / 6) h) :
    rayMove g h b a (rayMove g h a b v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [rayMove]
  have hp : 0 < bend (1 / 6) a b h (g v) := by
    refine lt_of_not_ge fun hle => (hpos v hv).not_ge ?_
    exact (bend_le_iff ha.1 ha.2 hb.1 hb.2 (.inl (by norm_num))).1 hle
  rw [rayMove, rayMove, hg.smul _ _ (div_pos hp (hpos v hv)).le, div_mul_cancel₀ _ (hpos v hv).ne',
    bend_bend ha.1 ha.2 hb.1 hb.2, smul_smul, div_mul_div_cancel₀ hp.ne', div_self (hpos v hv).ne',
    one_smul]

/-- **A star moved onto a smaller one along the rays.** -/
theorem exists_isotopy_ray (hk : IsSize k) (hle : ∀ v, k v ≤ 3 * g v) (hh : 1 < h) :
    ∃ F : I → V ≃ₜ V, Continuous (fun p : I × V => F p.1 p.2) ∧ (∀ v, F 0 v = v) ∧
      (∀ t v, ∃ a ∈ Ioc (0 : ℝ) 1, F t v = a • v) ∧
      (∀ t v, h ≤ g v ∨ k v ≤ g v → F t v = v) ∧ ∀ v, k (F 1 v) ≤ 1 ↔ k v ≤ 1 ∨ g v ≤ 1 := by
  set r : V → ℝ := fun v => g v / max (g v) (k v) with hr
  set B : I × V → ℝ := fun p => 1 - p.1 + p.1 * r p.2 with hBdef
  have hm : ∀ v ≠ 0, 0 < max (g v) (k v) := fun v hv => (hpos v hv).trans_le (le_max_left _ _)
  have hr₁ : ∀ v ≠ 0, r v ∈ Ioc (1 / 6) 1 := fun v hv => by
    refine ⟨?_, (div_le_one (hm v hv)).2 (le_max_left _ _)⟩
    rw [hr, lt_div_iff₀ (hm v hv)]
    have := max_le (show g v ≤ 3 * g v by linarith [hpos v hv]) (hle v)
    linarith [hpos v hv]
  have hrs : ∀ (a : ℝ) v, 0 < a → r (a • v) = r v := fun a v ha => by
    simp only [hr, hg.smul a v ha.le, hk.smul a v ha.le, ← mul_max_of_nonneg _ _ ha.le]
    exact mul_div_mul_left _ _ ha.ne'
  have hB₁ : ∀ p, p.2 ≠ 0 → B p ∈ Ioc (1 / 6) 1 := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hr₁ p.2 hp
    have h₃ := p.1.2.1
    have h₄ := p.1.2.2
    constructor <;> simp only [hBdef] <;> nlinarith
  have hB : ∀ p, p.2 ≠ 0 → B p ∈ Ioo (1 / 6) h := fun p hp =>
    ⟨(hB₁ p hp).1, (hB₁ p hp).2.trans_lt hh⟩
  have h1 : (1 : ℝ) ∈ Ioo (1 / 6) h := ⟨by norm_num, hh⟩
  have hBc : ContinuousOn B {p | p.2 ≠ 0} := by
    have hrc : ContinuousOn r {0}ᶜ := hg.continuous.continuousOn.div
      (hg.continuous.max hk.continuous).continuousOn fun v hv => (hm v hv).ne'
    have h₁ : Continuous fun p : I × V => (p.1 : ℝ) := by fun_prop
    exact (continuous_const.sub h₁).continuousOn.add
      (h₁.continuousOn.mul (hrc.comp continuousOn_snd fun p hp => hp))
  have hc := continuous_rayMove hg hpos (A := fun _ => 1) continuousOn_const hBc fun _ _ => h1
  have hc' := continuous_rayMove hg hpos (B := fun _ => 1) hBc continuousOn_const hB
  have ha : ∀ {a b : ℝ} {v}, v ≠ 0 → a ∈ Ioo (1 / 6) h → b ∈ Ioo (1 / 6) h →
      0 < bend (1 / 6) a b h (g v) / g v := fun {a b v} hv ha hb => by
    refine div_pos (lt_of_not_ge fun hle => (hpos v hv).not_ge ?_) (hpos v hv)
    exact (bend_le_iff ha.1 ha.2 hb.1 hb.2 (.inl (by norm_num))).1 hle
  have hinv : ∀ {a b : ℝ} {t : I} {v}, v ≠ 0 → a ∈ Ioo (1 / 6) h → b ∈ Ioo (1 / 6) h →
      B (t, rayMove g h a b v) = B (t, v) := fun {a b t v} hv h₁ h₂ => by
    simp only [hBdef, rayMove, hrs _ _ (ha hv h₁ h₂)]
  refine ⟨fun t =>
    { toFun v := rayMove g h 1 (B (t, v)) v
      invFun v := rayMove g h (B (t, v)) 1 v
      left_inv v := ?_
      right_inv v := ?_
      continuous_toFun := hc.comp (Continuous.prodMk_right t)
      continuous_invFun := hc'.comp (Continuous.prodMk_right t) }, hc, fun v => ?_, fun t v => ?_,
    fun t v hv => ?_, fun v => ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [rayMove]
    · beta_reduce
      rw [hinv hv h1 (hB (t, v) hv)]
      exact rayMove_rayMove hg hpos h1 (hB (t, v) hv)
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [rayMove]
    · beta_reduce
      rw [hinv hv (hB (t, v) hv) h1]
      exact rayMove_rayMove hg hpos (hB (t, v) hv) h1
  · refine rayMove_of_eq hpos ?_
    have : B (0, v) = 1 := by simp [hBdef]
    rw [this]
    exact bend_self _ _ _ _
  · rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨1, ⟨one_pos, le_rfl⟩, by simp [rayMove]⟩
    · refine ⟨_, ⟨ha hv h1 (hB (t, v) hv), (div_le_one (hpos v hv)).2 ?_⟩, rfl⟩
      rw [bend]
      nlinarith [(hB₁ (t, v) hv).2,
        le_max_left 0 (min ((g v - 1 / 6) / (1 - 1 / 6)) ((h - g v) / (h - 1)))]
  · refine rayMove_of_eq hpos ?_
    rcases hv with hv | hv
    · exact bend_of_ge hh hv
    rcases eq_or_ne v 0 with rfl | h₀
    · exact bend_of_le (by norm_num) (by rw [hg.map_zero]; norm_num)
    · have : B (t, v) = 1 := by
        simp only [hBdef, hr, max_eq_left hv, div_self (hpos v h₀).ne']
        ring
      rw [this]
      exact bend_self _ _ _ _
  · show k (rayMove g h 1 (B (1, v)) v) ≤ 1 ↔ _
    have hB1 : B (1, v) = r v := by simp [hBdef]
    rcases eq_or_ne v 0 with rfl | h₀
    · simp [rayMove, hk.map_zero]
    have key := bend_le_knot_iff (x := g v) h1.1 h1.2 (hB (1, v) h₀).1 (hB (1, v) h₀).2
    rw [rayMove, hk.smul _ _ (ha h₀ h1 (hB (1, v) h₀)).le]
    rcases le_or_gt (k v) (g v) with hv | hv
    · have : r v = 1 := by simp only [hr, max_eq_left hv, div_self (hpos v h₀).ne']
      rw [hB1, this, bend_self, div_self (hpos v h₀).ne', one_mul]
      exact ⟨.inl, fun h => h.elim id hv.trans⟩
    · have hkv := (hpos v h₀).trans hv
      have hrv : r v = g v / k v := by simp only [hr, max_eq_right hv.le]
      rw [or_iff_right_of_imp (fun h => hv.le.trans h), ← key, div_mul_eq_mul_div,
        div_le_one (hpos v h₀), hB1, hrv, le_div_iff₀ hkv]

end FurtherTheorems.GraphHQFT

end
