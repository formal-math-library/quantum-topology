/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Shrink

/-!
# An isotopy of the boundary extended along a collar

For an open collar `c : [0, ∞) × S → W` over a compact `S` and an isotopy of `S`, the space moves
over the end of the isotopy at the bottom of the collar, over less of it above, and not at all from
height one on.

## Main definitions

* `FurtherTheorems.GraphHQFT.twist`: the motion.

## Main results

* `FurtherTheorems.GraphHQFT.bijective_twist`: it is bijective at all times.
-/

open Set Function Topology Manifold
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W S : Type*} [TopologicalSpace W] [TopologicalSpace S]
  {c : EuclideanHalfSpace 1 × S → W} (hc : IsOpenEmbedding c) (h : C(I × S, S))

/-- The time at a height: less and less up to height one. -/
def twistTime (l : I) (s : ℝ) : I :=
  projIcc 0 1 zero_le_one (l * (1 - s))

/-- A point of the collar moved over its base. -/
def twistPoint (l : I) (p : EuclideanHalfSpace 1 × S) : EuclideanHalfSpace 1 × S :=
  (p.1, h (twistTime l (halfLineCoord p.1), p.2))

theorem twistTime_zero (l : I) : twistTime l 0 = l := by
  rw [twistTime, sub_zero, mul_one]
  exact projIcc_val zero_le_one l

theorem twistTime_eq_zero {l : I} {s : ℝ} (hs : l = 0 ∨ 1 ≤ s) : twistTime l s = 0 := by
  refine projIcc_of_le_left zero_le_one ?_
  rcases hs with rfl | hs
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos l.2.1 (by linarith)

theorem continuous_twistPoint :
    Continuous fun z : I × EuclideanHalfSpace 1 × S => twistPoint h z.1 z.2 := by
  have hs : Continuous fun z : I × EuclideanHalfSpace 1 × S => halfLineCoord z.2.1 :=
    continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd)
  refine (continuous_fst.comp continuous_snd).prodMk (h.continuous.comp
    (Continuous.prodMk (continuous_projIcc.comp ?_) (continuous_snd.comp continuous_snd)))
  exact (continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub hs)

variable (c) in
/-- The motion as a function. -/
def twistFun (z : I × W) : W :=
  extend c (fun p => c (twistPoint h z.1 p)) id z.2

include hc in
theorem twistFun_apply (l : I) (p : EuclideanHalfSpace 1 × S) :
    twistFun c h (l, c p) = c (twistPoint h l p) :=
  hc.injective.extend_apply _ _ p

omit [TopologicalSpace W] in
theorem twistFun_of_notMem {w : W} (hw : w ∉ range c) (l : I) : twistFun c h (l, w) = w :=
  extend_apply' _ _ _ hw

variable (h0 : ∀ p, h (0, p) = p)

include hc h0 in
theorem twistFun_eq_self {l : I} {w : W} (hw : l = 0 ∨ w ∉ c '' {p | halfLineCoord p.1 < 1}) :
    twistFun c h (l, w) = w := by
  by_cases hr : w ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    rw [twistFun_apply hc, twistPoint, twistTime_eq_zero, h0]
    exact hw.imp_right fun hw => le_of_not_gt fun h => hw ⟨p, h, rfl⟩
  · exact twistFun_of_notMem h hr l

variable [CompactSpace S] [T2Space W]

/-- **The isotopy extended along the collar.** -/
def twist : C(I × W, W) where
  toFun := twistFun c h
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨l, w⟩ := z
    by_cases hz : w ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      rw [show (l, c p) = Prod.map id c (l, p) from rfl,
        ← (IsOpenEmbedding.id.prodMap hc).continuousAt_iff]
      exact ((hc.continuous.comp (continuous_twistPoint h)).congr fun q =>
        (twistFun_apply hc h q.1 q.2).symm).continuousAt
    · refine continuousAt_snd.congr (Filter.eventuallyEq_iff_exists_mem.2
        ⟨_, ((FieldTheoryResults.CollarShrink.isClosed_image_le_one hc).isOpen_compl.preimage
          continuous_snd).mem_nhds fun ⟨p, _, e⟩ => hz ⟨p, e⟩, fun q hq => ?_⟩)
      exact (twistFun_eq_self hc h h0 (.inr fun ⟨p, hp, e⟩ =>
        hq ⟨p, show halfLineCoord p.1 ≤ 1 from le_of_lt hp, e⟩)).symm

theorem twist_apply (l : I) (p : EuclideanHalfSpace 1 × S) :
    twist hc h h0 (l, c p) = c (twistPoint h l p) :=
  twistFun_apply hc h l p

/-- At the bottom the motion is the isotopy. -/
theorem twist_bottom (l : I) (q : S) :
    twist hc h h0 (l, c (halfLineMk 0, q)) = c (halfLineMk 0, h (l, q)) := by
  rw [twist_apply, twistPoint, halfLineCoord_mk_of_nonneg le_rfl, twistTime_zero]

theorem twist_eq_self {l : I} {w : W} (hw : l = 0 ∨ w ∉ c '' {p | halfLineCoord p.1 < 1}) :
    twist hc h h0 (l, w) = w :=
  twistFun_eq_self hc h h0 hw

/-- **The motion is bijective at all times.** -/
theorem bijective_twist (hb : ∀ t, Bijective fun p => h (t, p)) (l : I) :
    Bijective fun w => twist hc h h0 (l, w) := by
  have hout : ∀ {w}, w ∉ range c → twist hc h h0 (l, w) = w := fun hw =>
    twistFun_of_notMem h hw l
  constructor
  · intro w w' e
    dsimp only at e
    by_cases hw : w ∈ range c <;> by_cases hw' : w' ∈ range c
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨p', rfl⟩ := hw'
      rw [twist_apply, twist_apply] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hc.injective e)
      rw [e₁] at e₂
      exact congrArg c (Prod.ext e₁ ((hb _).1 e₂))
    · obtain ⟨p, rfl⟩ := hw
      rw [twist_apply, hout hw'] at e
      exact absurd ⟨_, e⟩ hw'
    · obtain ⟨p', rfl⟩ := hw'
      rw [twist_apply, hout hw] at e
      exact absurd ⟨_, e.symm⟩ hw
    · rwa [hout hw, hout hw'] at e
  · intro w
    by_cases hw : w ∈ range c
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨q, hq⟩ := (hb (twistTime l (halfLineCoord p.1))).2 p.2
      exact ⟨c (p.1, q), (twist_apply hc h h0 l _).trans (congrArg c (Prod.ext rfl hq))⟩
    · exact ⟨w, hout hw⟩

end FurtherTheorems.GraphHQFT

end
