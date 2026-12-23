/-
The collar of the end of the level of a slab surface.
-/
import Canon.Lemmas.Duality.Oriented.EndLagrangian
import Canon.Lemmas.LevineTristram.EndLevel
import Canon.Lemmas.LevineTristram.SpaceTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# The collar of the end

A point `p` of the level `{im w = 0, re w < 0}` has the coordinates `u = log (-re w p)` and
`v = D p ≥ 0`, the height outside the slab; the value `u - v` decreases to `-∞` towards the end.
Below a number `U` where the flow between the small levels works, its levels are carried onto
each other: `u` by affine maps fixing `U`, realised by the flow, then `v` is moved to match.

## Main results

* `Knot.exists_endCollar`: the collar of the end, and loops in the levels at the heights `0`
  and `1` move to the end.
-/

open Set Filter Topology AlgebraicTopology
open scoped ContDiff unitInterval

noncomputable section

namespace Knot

/-- The affine map of `(-∞, U]` which fixes `U` and carries `L` to `L'`, the identity above. -/
def levelAdjust (U L L' u : ℝ) : ℝ := if u ≤ U then U + (u - U) * ((U - L') / (U - L)) else u

section levelAdjust

variable {U L L' L'' u : ℝ}

/-- Adjusting to the same level does nothing. -/
theorem levelAdjust_self (hL : L < U) : levelAdjust U L L u = u := by
  simp [levelAdjust, div_self (sub_pos.2 hL).ne']

/-- Adjusting keeps `(-∞, U]`. -/
theorem levelAdjust_le_iff (hL : L < U) (hL' : L' < U) : levelAdjust U L L' u ≤ U ↔ u ≤ U := by
  unfold levelAdjust
  split_ifs with h
  · exact iff_of_true (by nlinarith [div_pos (sub_pos.2 hL') (sub_pos.2 hL)]) h
  · exact Iff.rfl

/-- Adjustments compose. -/
theorem levelAdjust_trans (hL : L < U) (hL' : L' < U) :
    levelAdjust U L' L'' (levelAdjust U L L' u) = levelAdjust U L L'' u := by
  by_cases h : u ≤ U
  · rw [levelAdjust, if_pos ((levelAdjust_le_iff hL hL').2 h), levelAdjust, if_pos h,
      levelAdjust, if_pos h]
    field_simp [(sub_pos.2 hL).ne', (sub_pos.2 hL').ne']
    ring
  · simp [levelAdjust, h]

/-- Adjusting takes the level to the level. -/
theorem levelAdjust_left (hL : L < U) : levelAdjust U L L' L = L' := by
  rw [levelAdjust, if_pos hL.le]
  field_simp [(sub_pos.2 hL).ne']
  ring

/-- Adjusting keeps the side of the level. -/
theorem le_levelAdjust (hL : L < U) (hL' : L' < U) (hu : L ≤ u) : L' ≤ levelAdjust U L L' u := by
  unfold levelAdjust
  split_ifs with h
  · have h1 : (U - u) * ((U - L') / (U - L)) ≤ U - L' := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hL), mul_comm (U - u)]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 hL').le
    linarith
  · linarith [not_le.1 h]

/-- Adjusting is continuous. -/
theorem continuous_levelAdjust {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (hlt : ∀ x, f x < U) :
    Continuous fun x => levelAdjust U (f x) (g x) (h x) := by
  unfold levelAdjust
  refine Continuous.if_le (continuous_const.add ((hh.sub continuous_const).mul
    ((continuous_const.sub hg).div (continuous_const.sub hf) fun x => (sub_pos.2 (hlt x)).ne')))
    hh hh continuous_const fun x hx => by simp [hx]

end levelAdjust

/-- A flow between the small levels, up to the bound `exp U`. -/
structure LevelFlow (w : SpaceTime → ℂ) where
  /-- The logarithm of the bound. -/
  bound : ℝ
  /-- The flow. -/
  flow : ℝ → SpaceTime → SpaceTime
  /-- The function is continuous. -/
  continuous_fun : Continuous w
  /-- The function does not change below the slab. -/
  apply_of_nonpos : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)
  /-- The function does not change above the slab. -/
  apply_of_one_le : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1)
  /-- The flow is continuous. -/
  continuous_flow : Continuous fun q : ℝ × SpaceTime => flow q.1 q.2
  /-- At time `0` it is the identity. -/
  flow_zero : ∀ p, flow 0 p = p
  /-- Times add. -/
  flow_add : ∀ r s p, flow (r + s) p = flow r (flow s p)
  /-- Outside the slab the height is kept. -/
  height_eq : ∀ s p, (p.2 ≤ 0 ∨ 1 ≤ p.2) → (flow s p).2 = p.2
  /-- The slab is kept. -/
  height_mem : ∀ s p, p.2 ∈ Icc (0 : ℝ) 1 → (flow s p).2 ∈ Icc (0 : ℝ) 1
  /-- It adds real numbers to small values. -/
  apply_flow : ∀ s p, p.2 ∈ Icc (0 : ℝ) 1 → |(w p).im| ≤ Real.exp bound →
    |(w p).re| ≤ Real.exp bound → |(w p).re + s| ≤ Real.exp bound → w (flow s p) = w p + s

/-- The coordinate `log (-re w)`. -/
def levelLog (w : SpaceTime → ℂ) (p : SpaceTime) : ℝ := Real.log (-(w p).re)

/-- The value of the end: `log (-re w) - D`. -/
def levelValue (w : SpaceTime → ℂ) (p : SpaceTime) : ℝ := levelLog w p - slabHeight p.2

/-- The coordinate determines the value on the level. -/
theorem apply_eq_neg_exp {w : SpaceTime → ℂ} {p : SpaceTime} (hp : (w p).im = 0 ∧ (w p).re < 0) :
    w p = ((-Real.exp (levelLog w p) : ℝ) : ℂ) :=
  Complex.ext (by rw [Complex.ofReal_re, levelLog, Real.exp_log (neg_pos.2 hp.2), neg_neg])
    (by simpa using hp.1)

/-- A point with value `-exp u` has the coordinate `u`. -/
theorem levelLog_of_apply {w : SpaceTime → ℂ} {p : SpaceTime} {u : ℝ}
    (hp : w p = ((-Real.exp u : ℝ) : ℂ)) :
    ((w p).im = 0 ∧ (w p).re < 0) ∧ levelLog w p = u := by
  simp [levelLog, hp, Real.exp_pos, Complex.exp_ofReal_re, Complex.exp_ofReal_im]

/-- The end is a level of the value. -/
theorem mem_endLevel_iff {w : SpaceTime → ℂ} {c : ℝ} (hc : 0 < c) {p : SpaceTime} :
    p ∈ endLevel w c ↔ ((w p).im = 0 ∧ (w p).re < 0) ∧ levelValue w p = Real.log c := by
  refine ⟨fun hp => ⟨endLevel_subset hc hp, ?_⟩, fun ⟨hp, hv⟩ => mem_endLevel.2 ⟨hp.1, ?_⟩⟩
  · rw [levelValue, levelLog, (mem_endLevel.1 hp).2, neg_neg,
      Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, add_sub_cancel_right]
  · rw [apply_eq_neg_exp hp, Complex.ofReal_re,
      show levelLog w p = Real.log c + slabHeight p.2 by rw [levelValue] at hv; linarith,
      Real.exp_add, Real.exp_log hc]

namespace LevelFlow

variable {w : SpaceTime → ℂ} (Φ : LevelFlow w)

/-- The flow moves the coordinate of a point in the slab to a given value. -/
theorem apply_flow_exp {y : SpaceTime} {u u' : ℝ} (hy : y.2 ∈ Icc (0 : ℝ) 1)
    (hw : w y = ((-Real.exp u : ℝ) : ℂ)) (h : u' = u ∨ u ≤ Φ.bound ∧ u' ≤ Φ.bound) :
    w (Φ.flow (Real.exp u - Real.exp u') y) = ((-Real.exp u' : ℝ) : ℂ) := by
  rcases h with rfl | ⟨h, h'⟩
  · rw [sub_self, Φ.flow_zero, hw]
  rw [Φ.apply_flow _ _ hy]
  · rw [hw]
    push_cast
    ring
  all_goals rw [hw]
  · simpa [Complex.exp_ofReal_im] using (Real.exp_pos _).le
  · simpa [Complex.exp_ofReal_re, abs_of_pos (Real.exp_pos u)] using h
  · rw [Complex.ofReal_re, show -Real.exp u + (Real.exp u - Real.exp u') = -Real.exp u' by ring,
      abs_neg, abs_of_pos (Real.exp_pos u')]
    exact Real.exp_le_exp.2 h'

include Φ in
/-- The value at an unclamped point is that at the nearest point of the slab. -/
theorem apply_unclamp {y : SpaceTime} {v : ℝ} (hv : (y.2, v) ∈ slabPairs) :
    w (y.1, slabUnclamp (y.2, v)) = w y := by
  rw [← eq_slabClamp Φ.apply_of_nonpos Φ.apply_of_one_le, slabClamp_unclamp hv]

/-- The pairs are kept by the flow. -/
theorem flow_pairs {y : SpaceTime} {s v : ℝ} (hy : y.2 ∈ Icc (0 : ℝ) 1) (hv : 0 ≤ v)
    (h : v = 0 ∨ y.2 = 0 ∨ y.2 = 1) : ((Φ.flow s y).2, v) ∈ slabPairs := by
  refine ⟨Φ.height_mem s y hy, hv, ?_⟩
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((Φ.height_eq s y (Or.inl h.le)).trans h))
  · exact Or.inr (Or.inr ((Φ.height_eq s y (Or.inr h.ge)).trans h))

/-- The point of the slab reached on the way to the level `L'`. -/
def shifted (L' : ℝ) (p : SpaceTime) : SpaceTime :=
  Φ.flow (Real.exp (levelLog w p) -
    Real.exp (levelAdjust Φ.bound (levelValue w p) L' (levelLog w p))) (p.1, slabClamp p.2)

/-- The point of the level `L'` on the line of `p`. -/
def move (L' : ℝ) (p : SpaceTime) : SpaceTime :=
  ((Φ.shifted L' p).1, slabUnclamp ((Φ.shifted L' p).2,
    levelAdjust Φ.bound (levelValue w p) L' (levelLog w p) - L'))

variable {p : SpaceTime} (hp : (w p).im = 0 ∧ (w p).re < 0) (hL : levelValue w p < Φ.bound) {L' : ℝ}
  (hL' : L' < Φ.bound)

include hp hL hL'

omit hp in
/-- The pair of the moved point. -/
theorem shifted_pairs : ((Φ.shifted L' p).2,
    levelAdjust Φ.bound (levelValue w p) L' (levelLog w p) - L') ∈ slabPairs := by
  have hu : levelValue w p ≤ levelLog w p := by
    linarith [slabHeight_nonneg p.2, show levelValue w p = levelLog w p - slabHeight p.2 from rfl]
  refine Φ.flow_pairs (slabClamp_mem _) (sub_nonneg.2 (le_levelAdjust hL hL' hu)) ?_
  rcases (slabPairs_mem p.2).2.2 with (h : slabHeight p.2 = 0) | h
  · left
    rw [show levelLog w p = levelValue w p by simp [levelValue, h], levelAdjust_left hL, sub_self]
  · exact Or.inr h

/-- The value at the moved point. -/
theorem apply_move : w (Φ.move L' p) =
    ((-Real.exp (levelAdjust Φ.bound (levelValue w p) L' (levelLog w p)) : ℝ) : ℂ) := by
  rw [move, Φ.apply_unclamp (Φ.shifted_pairs hL hL'), shifted]
  refine Φ.apply_flow_exp (slabClamp_mem _) ?_ ?_
  · rw [eq_slabClamp Φ.apply_of_nonpos Φ.apply_of_one_le, apply_eq_neg_exp hp]
  · by_cases h : levelLog w p ≤ Φ.bound
    · exact Or.inr ⟨h, (levelAdjust_le_iff hL hL').2 h⟩
    · exact Or.inl (by simp [levelAdjust, h])

/-- The moved point is on the level. -/
theorem move_mem : (w (Φ.move L' p)).im = 0 ∧ (w (Φ.move L' p)).re < 0 :=
  (levelLog_of_apply (Φ.apply_move hp hL hL')).1

/-- The coordinate of the moved point. -/
theorem levelLog_move :
    levelLog w (Φ.move L' p) = levelAdjust Φ.bound (levelValue w p) L' (levelLog w p) :=
  (levelLog_of_apply (Φ.apply_move hp hL hL')).2

/-- The value of the moved point. -/
theorem levelValue_move : levelValue w (Φ.move L' p) = L' := by
  rw [levelValue, Φ.levelLog_move hp hL hL', move, slabHeight_unclamp (Φ.shifted_pairs hL hL'),
    sub_sub_cancel]

/-- Moves compose. -/
theorem move_move (L'' : ℝ) : Φ.move L'' (Φ.move L' p) = Φ.move L'' p := by
  have hadj : levelAdjust Φ.bound (levelValue w (Φ.move L' p)) L'' (levelLog w (Φ.move L' p)) =
      levelAdjust Φ.bound (levelValue w p) L'' (levelLog w p) := by
    rw [Φ.levelValue_move hp hL hL', Φ.levelLog_move hp hL hL', levelAdjust_trans hL hL']
  have hsh : Φ.shifted L'' (Φ.move L' p) = Φ.shifted L'' p := by
    conv_lhs => rw [shifted, hadj, Φ.levelLog_move hp hL hL']
    rw [show ((Φ.move L' p).1, slabClamp (Φ.move L' p).2) = Φ.shifted L' p from Prod.ext rfl
      (slabClamp_unclamp (Φ.shifted_pairs hL hL')), shifted, shifted, ← Φ.flow_add]
    congr 1
    ring
  rw [move, hadj, hsh]
  rfl

omit hp hL' in
/-- Moving to its own value fixes a point. -/
theorem move_self : Φ.move (levelValue w p) p = p := by
  rw [move, shifted, levelAdjust_self hL, sub_self, Φ.flow_zero]
  exact Prod.ext rfl (by
    rw [show levelLog w p - levelValue w p = slabHeight p.2 by simp [levelValue]]
    exact slabUnclamp_clamp p.2)

end LevelFlow

variable {w : SpaceTime → ℂ}

/-- The coordinate is continuous on the level. -/
theorem continuous_levelLog (hw : Continuous w) {X : Type*} [TopologicalSpace X]
    {f : X → SpaceTime} (hf : Continuous f) (hM : ∀ x, (w (f x)).re < 0) :
    Continuous fun x => levelLog w (f x) :=
  ((Complex.continuous_re.comp (hw.comp hf)).neg).log fun x => (neg_pos.2 (hM x)).ne'

/-- The value is continuous on the level. -/
theorem continuous_levelValue (hw : Continuous w) {X : Type*} [TopologicalSpace X]
    {f : X → SpaceTime} (hf : Continuous f) (hM : ∀ x, (w (f x)).re < 0) :
    Continuous fun x => levelValue w (f x) :=
  (continuous_levelLog hw hf hM).sub (contDiff_slabHeight.continuous.comp (continuous_snd.comp hf))

/-- Moves are continuous. -/
theorem LevelFlow.continuous_move (Φ : LevelFlow w) {X : Type*} [TopologicalSpace X]
    {f : X → SpaceTime} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hM : ∀ x, (w (f x)).im = 0 ∧ (w (f x)).re < 0) (hL : ∀ x, levelValue w (f x) < Φ.bound)
    (hgL : ∀ x, g x < Φ.bound) : Continuous fun x => Φ.move (g x) (f x) := by
  have hu := continuous_levelLog Φ.continuous_fun hf fun x => (hM x).2
  have ha := continuous_levelAdjust (continuous_levelValue Φ.continuous_fun hf fun x => (hM x).2)
    hg hu hL
  have hs : Continuous fun x => Φ.shifted (g x) (f x) :=
    Φ.continuous_flow.comp (((Real.continuous_exp.comp hu).sub (Real.continuous_exp.comp ha)).prodMk
      ((continuous_fst.comp hf).prodMk (continuous_slabClamp.comp (continuous_snd.comp hf))))
  exact (continuous_fst.comp hs).prodMk (continuousOn_slabUnclamp.comp_continuous
    ((continuous_snd.comp hs).prodMk (ha.sub hg))
    fun x => Φ.shifted_pairs (hL x) (hgL x))

/-- **The collar of the end.**  For small `c` the end `Knot.endLevel w c` has a collar in the
level which is closed towards the end, with compact complement, and loops in the levels at the
heights `0` and `1` move to it. -/
theorem exists_endCollar (hw : ContDiff ℝ ∞ w)
    (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hsurj : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ Ioo 0 δ,
      ∃ collar : C(ℝ × endLevel w c, {p : SpaceTime | (w p).im = 0 ∧ (w p).re < 0}),
        IsOpenEmbedding collar ∧ (∀ a : ℝ, IsClosed (collar '' (Iic a ×ˢ univ))) ∧
        IsCompact (End.band collar)ᶜ ∧
        ∀ γ : C(Circle, {p : SpaceTime | (w p).im = 0 ∧ (w p).re < 0}),
          ((∀ z, (γ z).1.2 = 0) ∨ ∀ z, (γ z).1.2 = 1) →
            ∃ d : C(Circle, endLevel w c), γ.Homotopic ((End.slice collar (-1)).comp d) := by
  obtain ⟨δ, Θ, hδ, hΘ, hΘ0, hΘadd, hvert, hslab, hΘw⟩ := exists_levelFlow hw hlo hhi hfar hsurj
  let Φ : LevelFlow w := ⟨Real.log δ, Θ, hw.continuous, hlo, hhi, hΘ, hΘ0, hΘadd, hvert, hslab,
    fun s p hp => by
      rw [Real.exp_log hδ]
      exact hΘw s p ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩
  refine ⟨δ, hδ, fun c ⟨hc, hcδ⟩ => ?_⟩
  let M : Set SpaceTime := {p | (w p).im = 0 ∧ (w p).re < 0}
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = Real.log c := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (Φ.bound - L₀) / Real.exp 1 := ⟨_, rfl⟩
  have hL₀U : L₀ < Φ.bound := hL₀ ▸ Real.log_lt_log hc hcδ
  have hk0 : 0 < k := hk ▸ div_pos (sub_pos.2 hL₀U) (Real.exp_pos 1)
  let line : ℝ → ℝ := fun s => Φ.bound - k * Real.exp (-s)
  have hline : ∀ s, line s < Φ.bound := fun s => sub_lt_self _ (mul_pos hk0 (Real.exp_pos _))
  have hline1 : line (-1) = L₀ := by
    simp only [line, neg_neg, hk]
    field_simp [Real.exp_ne_zero]
    ring
  have hlineMono : StrictMono line := fun a b hab => sub_lt_sub_left
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg hab)) hk0) _
  have hlineInv : ∀ L, L < Φ.bound → line (-Real.log ((Φ.bound - L) / k)) = L := fun L hL => by
    simp only [line, neg_neg, Real.exp_log (div_pos (sub_pos.2 hL) hk0)]
    field_simp
    ring
  have hV : ∀ v : endLevel w c, ((w v).im = 0 ∧ (w v).re < 0) ∧ levelValue w v = L₀ :=
    fun v => hL₀ ▸ (mem_endLevel_iff hc).1 v.2
  have hVU : ∀ v : endLevel w c, levelValue w v < Φ.bound := fun v => (hV v).2 ▸ hL₀U
  let collar : C(ℝ × endLevel w c, M) :=
    ⟨fun q => ⟨Φ.move (line q.1) q.2, Φ.move_mem (hV q.2).1 (hVU q.2) (hline q.1)⟩,
      (Φ.continuous_move (continuous_subtype_val.comp continuous_snd)
        ((continuous_const.sub (continuous_const.mul
          (Real.continuous_exp.comp continuous_neg))).comp continuous_fst)
        (fun q => (hV q.2).1) (fun q => hVU q.2) fun q => hline q.1).subtype_mk _⟩
  have hcv : ∀ q, levelValue w (collar q) = line q.1 := fun q =>
    Φ.levelValue_move (hV q.2).1 (hVU q.2) (hline q.1)
  have hone : ∀ v : endLevel w c, (collar (-1, v) : SpaceTime) = v := fun v => by
    show Φ.move (line (-1)) v = v
    rw [hline1, ← (hV v).2, Φ.move_self (hVU v)]
  have hvalue : Continuous fun p : M => levelValue w p :=
    continuous_levelValue hw.continuous continuous_subtype_val fun p => p.2.2
  let W : Set M := {p | levelValue w p < Φ.bound}
  have hW : IsOpen W := isOpen_lt hvalue continuous_const
  have hback : ∀ p : W, Φ.move L₀ p.1 ∈ endLevel w c := fun p =>
    (mem_endLevel_iff hc).2 ⟨Φ.move_mem p.1.2 p.2 hL₀U,
      hL₀ ▸ Φ.levelValue_move p.1.2 p.2 hL₀U⟩
  have hright : ∀ p : W, collar (-Real.log ((Φ.bound - levelValue w p.1) / k),
      ⟨Φ.move L₀ p.1, hback p⟩) = p.1 := fun p => Subtype.ext <| by
    show Φ.move (line _) (Φ.move L₀ p.1) = p.1
    rw [hlineInv _ p.2, Φ.move_move p.1.2 p.2 hL₀U, Φ.move_self p.2]
  let e : ℝ × endLevel w c ≃ₜ W :=
    { toFun := fun q => ⟨collar q, show levelValue w _ < _ from (hcv q).symm ▸ hline q.1⟩
      invFun := fun p => (-Real.log ((Φ.bound - levelValue w p.1) / k), ⟨Φ.move L₀ p.1, hback p⟩)
      left_inv := fun q => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show -Real.log ((Φ.bound - levelValue w (collar q)) / k) = q.1
          rw [hcv, show Φ.bound - line q.1 = k * Real.exp (-q.1) by simp [line],
            mul_div_cancel_left₀ _ hk0.ne', Real.log_exp, neg_neg]
        · show Φ.move L₀ (Φ.move (line q.1) q.2) = q.2
          rw [Φ.move_move (hV q.2).1 (hVU q.2) (hline q.1), ← (hV q.2).2,
            Φ.move_self (hVU q.2)]
      right_inv := fun p => Subtype.ext (hright p)
      continuous_toFun := collar.continuous.subtype_mk _
      continuous_invFun := by
        have hsub : Continuous fun p : W => ((p : M) : SpaceTime) :=
          continuous_subtype_val.comp continuous_subtype_val
        have h1 : Continuous fun p : W => Φ.bound - levelValue w p.1 :=
          continuous_const.sub (hvalue.comp continuous_subtype_val)
        have h2 : ∀ p : W, 0 < (Φ.bound - levelValue w p.1) / k := fun p =>
          div_pos (sub_pos.2 p.2) hk0
        exact ((h1.div_const k).log fun p => (h2 p).ne').neg.prodMk
          ((Φ.continuous_move hsub continuous_const (fun p => p.1.2) (fun p => p.2)
            fun _ => hL₀U).subtype_mk _) }
  have hemb : IsOpenEmbedding collar := hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have himage : ∀ S : Set ℝ, collar '' (S ×ˢ univ) = {p : M | levelValue w p ∈ line '' S} := by
    refine fun S => Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
      exact ⟨s, hs, (hcv (s, v)).symm⟩
    · rintro ⟨s, hs, hsp : line s = levelValue w p⟩
      obtain ⟨⟨s', v⟩, h⟩ := e.surjective ⟨p, show levelValue w p < _ from hsp ▸ hline s⟩
      have hp : collar (s', v) = p := congrArg Subtype.val h
      refine ⟨(s', v), ⟨?_, mem_univ _⟩, hp⟩
      rwa [show s' = s from hlineMono.injective (by rw [hsp, ← hp, hcv])]
  refine ⟨collar, hemb, fun a => ?_, ?_, fun γ hγ => ?_⟩
  · suffices h : collar '' (Iic a ×ˢ univ) = {p : M | levelValue w p ≤ line a} by
      rw [h]
      exact isClosed_le hvalue continuous_const
    rw [himage]
    refine Set.ext fun p => ⟨fun ⟨s, hs, h⟩ => h.symm.le.trans (hlineMono.monotone hs), fun h => ?_⟩
    exact ⟨_, hlineMono.le_iff_le.1 ((hlineInv _ (h.trans_lt (hline a))).le.trans h),
      hlineInv _ (h.trans_lt (hline a))⟩
  · have hband : (End.band collar)ᶜ = {p : M | line 0 ≤ levelValue w p} := by
      refine Set.ext fun p => ?_
      rw [End.band, himage, mem_compl_iff]
      refine ⟨fun h => ?_, fun h ⟨s, hs, hsp⟩ => ?_⟩
      · by_contra h'
        have hlt : levelValue w p < line 0 := not_le.1 h'
        exact h ⟨_, hlineMono.lt_iff_lt.1 ((hlineInv _ (hlt.trans (hline 0))).trans_lt hlt),
          hlineInv _ (hlt.trans (hline 0))⟩
      · exact absurd (hlineMono hs) (not_lt.2 (hsp ▸ h))
    rw [hband, IsEmbedding.subtypeVal.isCompact_iff]
    refine (congrArg IsCompact ?_).mpr
      (isCompact_slabRegion hw hlo hhi hfar (Real.exp_pos (line 0)))
    refine Set.ext fun p => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rintro ⟨q, hq : line 0 ≤ levelValue w q, rfl⟩
      refine ⟨q.2.1, ?_⟩
      rw [← Real.exp_add, apply_eq_neg_exp q.2, Complex.ofReal_re, neg_add_nonpos_iff,
        Real.exp_le_exp]
      simp only [levelValue] at hq
      linarith
    · have hM : (w p).im = 0 ∧ (w p).re < 0 := ⟨h1, by
        nlinarith [mul_pos (Real.exp_pos (line 0)) (Real.exp_pos (slabHeight p.2))]⟩
      refine ⟨⟨p, hM⟩, ?_, rfl⟩
      rw [← Real.exp_add, apply_eq_neg_exp hM, Complex.ofReal_re, neg_add_nonpos_iff,
        Real.exp_le_exp] at h2
      show line 0 ≤ levelValue w p
      simp only [levelValue]
      linarith
  · have hmem : ∀ z, (γ z : SpaceTime).2 ∈ Icc (0 : ℝ) 1 ∧ ((γ z).1.2 = 0 ∨ (γ z).1.2 = 1) :=
      fun z => by rcases hγ with h | h <;> simp [h z]
    let u : I × Circle → ℝ := fun q => (1 - (q.1 : ℝ)) * levelLog w (γ q.2) +
      q.1 * max (levelLog w (γ q.2)) L₀
    let v : I × Circle → ℝ := fun q => q.1 * (max (levelLog w (γ q.2)) L₀ - L₀)
    let y : I × Circle → SpaceTime := fun q =>
      Φ.flow (Real.exp (levelLog w (γ q.2)) - Real.exp (u q)) (γ q.2)
    have hpair : ∀ q, ((y q).2, v q) ∈ slabPairs := fun q => Φ.flow_pairs (hmem q.2).1
      (mul_nonneg q.1.2.1 (sub_nonneg.2 (le_max_right _ _))) (Or.inr (hmem q.2).2)
    have hwq : ∀ q, w ((y q).1, slabUnclamp ((y q).2, v q)) = ((-Real.exp (u q) : ℝ) : ℂ) := by
      intro q
      rw [Φ.apply_unclamp (hpair q)]
      refine Φ.apply_flow_exp (hmem q.2).1 (apply_eq_neg_exp (γ q.2).2) ?_
      rcases le_total L₀ (levelLog w (γ q.2)) with h | h
      · exact Or.inl (by simp only [u, max_eq_left h]; ring)
      · refine Or.inr ⟨h.trans hL₀U.le, ?_⟩
        simp only [u, max_eq_right h]
        nlinarith [q.1.2.1, q.1.2.2]
    have hlog : Continuous fun q : I × Circle => levelLog w (γ q.2) :=
      continuous_levelLog hw.continuous
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)) fun q => (γ q.2).2.2
    have hu : Continuous u :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hlog).add
        ((continuous_subtype_val.comp continuous_fst).mul (hlog.max continuous_const))
    have hy : Continuous y := Φ.continuous_flow.comp
      (((Real.continuous_exp.comp hlog).sub (Real.continuous_exp.comp hu)).prodMk
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))
    have hF : Continuous fun q => (((y q).1, slabUnclamp ((y q).2, v q)) : SpaceTime) :=
      (continuous_fst.comp hy).prodMk (continuousOn_slabUnclamp.comp_continuous
        ((continuous_snd.comp hy).prodMk ((continuous_subtype_val.comp continuous_fst).mul
          ((hlog.max continuous_const).sub continuous_const))) hpair)
    have hend : ∀ z,
        (((y (1, z)).1, slabUnclamp ((y (1, z)).2, v (1, z))) : SpaceTime) ∈ endLevel w c := by
      intro z
      obtain ⟨h1, h2⟩ := levelLog_of_apply (hwq (1, z))
      refine (mem_endLevel_iff hc).2 ⟨h1, hL₀ ▸ ?_⟩
      rw [levelValue, h2, slabHeight_unclamp (hpair (1, z))]
      simp [u, v]
    refine ⟨⟨fun z => ⟨_, hend z⟩,
      (hF.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩, ⟨
      { toFun := fun q => ⟨_, (levelLog_of_apply (hwq q)).1⟩
        continuous_toFun := hF.subtype_mk _
        map_zero_left := fun z => Subtype.ext ?_
        map_one_left := fun z => Subtype.ext (hone ⟨_, hend z⟩).symm }⟩⟩
    show (((y (0, z)).1, slabUnclamp ((y (0, z)).2, v (0, z))) : SpaceTime) = _
    have h0 : y (0, z) = (γ z : SpaceTime) := by simp [y, u, Φ.flow_zero]
    rw [h0]
    refine Prod.ext rfl ?_
    simp [v, slabUnclamp, endGrowthInv_zero]

end Knot

end
