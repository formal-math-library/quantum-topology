/-
The times on a part of a neck which is made longer.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Longer necks: the times

A neck becomes longer when the times run slower on a part of it.  The new times are those of a flow
of the line which stands still before this part and has the speed one after it.

## Main definitions

* `FurtherProofs.InstantonKnot.TimeChange`: a change of the times after zero.
* `FurtherProofs.InstantonKnot.Slab r`: a part of a neck of length `2 r`.
* `FurtherProofs.InstantonKnot.Slab.flow`: the times on a neck which becomes longer.
* `FurtherProofs.InstantonKnot.Slab.left`, `FurtherProofs.InstantonKnot.Slab.right`: the changes
  of the times which are counted from the two ends of the neck.
-/

open scoped ContDiff NNReal Topology
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A flow of the line whose speed is zero until `c` and one after `d`. -/
private theorem exists_flow {c d : ℝ} (h : c < d) : ∃ θ : ℝ → ℝ → ℝ,
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => θ p.1 p.2) ∧ (∀ t, θ 0 t = t) ∧
      (∀ a b t, θ (a + b) t = θ a (θ b t)) ∧ (∀ a, ∀ t ≤ c, θ a t = t) ∧
        ∀ a, 0 ≤ a → ∀ t, d ≤ t → θ a t = t + a := by
  set v : ℝ → ℝ := fun t => Real.smoothTransition ((t - c) / (d - c)) with hv
  have h0 : 0 < d - c := sub_pos.2 h
  have v0 (t : ℝ) (ht : t ≤ c) : v t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  have v1 (t : ℝ) (ht : d ≤ t) : v t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith))
  have hvs : ContDiff ℝ ∞ v :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hc : HasCompactSupport (deriv v) := by
    refine HasCompactSupport.intro (K := Icc c d) isCompact_Icc fun t ht => ?_
    rcases lt_or_ge t c with h1 | h1
    · have h2 : v =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h1] with u hu using v0 u (le_of_lt hu)
      rw [h2.deriv_eq, deriv_const]
    · have h2 : v =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 fun h3 => ht ⟨h1, h3⟩)] with u hu
          using v1 u (le_of_lt hu)
      rw [h2.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (hvs.continuous_deriv (by simp)).bounded_above_of_compact_support hc
  have hK : LipschitzWith C.toNNReal v :=
    lipschitzWith_of_nnnorm_deriv_le (hvs.differentiable (by simp)) fun t => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t).trans (Real.le_coe_toNNReal C)
  have hv1 (t : ℝ) : ‖v t‖ ≤ (1 : ℝ≥0) := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  obtain ⟨θ, hθ, θ0, θd, θa⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hvs hK hv1
  refine ⟨θ, hθ, θ0, θa, fun a t ht => SmoothFlow.flow_eq_self_of_eq_zero hK θ0
    (fun x s => θd s x) a (v0 t ht), fun a ha t ht => ?_⟩
  have hm : MonotoneOn (fun a => θ a t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun a _ => (θd a t).continuousAt.continuousWithinAt)
      (fun a _ => (θd a t).differentiableAt.differentiableWithinAt) fun a _ => ?_
    rw [(θd a t).deriv]
    exact Real.smoothTransition.nonneg _
  have hd (b : ℝ) (hb : 0 ≤ b) : HasDerivAt (fun a => θ a t - a) 0 b := by
    have h1 : d ≤ θ b t := ht.trans (by simpa [θ0] using hm self_mem_Ici hb hb)
    have h2 := (θd b t).fun_sub (hasDerivAt_id' b)
    rwa [v1 _ h1, sub_self] at h2
  have h2 := constant_of_has_deriv_right_zero (f := fun a => θ a t - a)
    (fun b hb => (hd b hb.1).continuousAt.continuousWithinAt)
    (fun b hb => (hd b hb.1).hasDerivWithinAt) a ⟨ha, le_rfl⟩
  rw [θ0] at h2
  linarith

/-- A change of the times which keeps those before zero. -/
structure TimeChange where
  /-- The new times. -/
  toFun : ℝ → ℝ
  /-- The old times. -/
  invFun : ℝ → ℝ
  contDiff_toFun : ContDiff ℝ ∞ toFun
  contDiff_invFun : ContDiff ℝ ∞ invFun
  left_inv (t : ℝ) : invFun (toFun t) = t
  right_inv (t : ℝ) : toFun (invFun t) = t
  eq_self (t : ℝ) : t ≤ 0 → toFun t = t

namespace TimeChange

variable (κ : TimeChange)

theorem hasDerivAt (t : ℝ) : HasDerivAt κ.toFun (deriv κ.toFun t) t :=
  (κ.contDiff_toFun.differentiable (by simp) t).hasDerivAt

/-- The new times run forward. -/
theorem deriv_pos (t : ℝ) : 0 < deriv κ.toFun t := by
  have h0 (t : ℝ) : deriv κ.toFun t ≠ 0 := fun h => by
    have h1 := ((κ.contDiff_invFun.differentiable (by simp) _).hasDerivAt.comp t
      (κ.hasDerivAt t)).congr_of_eventuallyEq (f₁ := id) (.of_forall fun t => (κ.left_inv t).symm)
    rw [h, mul_zero] at h1
    exact zero_ne_one (h1.unique (hasDerivAt_id t))
  have h1 : deriv κ.toFun (-1) = 1 := by
    have h2 : κ.toFun =ᶠ[𝓝 (-1)] id := by
      filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
        using κ.eq_self t (le_of_lt ht)
    rw [h2.deriv_eq, deriv_id]
  by_contra! h2
  have h3 := (isPreconnected_univ.image _ (κ.contDiff_toFun.continuous_deriv
    (by simp)).continuousOn).ordConnected.out ⟨t, mem_univ t, rfl⟩ ⟨-1, mem_univ _, h1⟩
      ⟨h2, zero_le_one⟩
  obtain ⟨u, -, hu⟩ := h3
  exact h0 u hu

theorem strictMono : StrictMono κ.toFun := strictMono_of_deriv_pos κ.deriv_pos

theorem invFun_eq_self {t : ℝ} (ht : t ≤ 0) : κ.invFun t = t := by
  conv_lhs => rw [← κ.eq_self t ht, κ.left_inv]

/-- Before zero the times run as before. -/
theorem deriv_eq_one {t : ℝ} (ht : t ≤ 0) : deriv κ.toFun t = 1 := by
  have h1 : HasDerivWithinAt κ.toFun 1 (Iic 0) t :=
    (hasDerivWithinAt_id t _).congr (fun u hu => κ.eq_self u hu) (κ.eq_self t ht)
  exact (uniqueDiffOn_Iic 0 t ht).eq_deriv _ (κ.hasDerivAt t).hasDerivWithinAt h1

/-- Times after a time before zero stay there. -/
theorem lt_toFun {c t : ℝ} (hc : c ≤ 0) (ht : c < t) : c < κ.toFun t :=
  (κ.eq_self c hc).symm.trans_lt (κ.strictMono ht)

/-- How much slower the old times run. -/
def slowness (t : ℝ) : ℝ := (deriv κ.toFun t)⁻¹

theorem contDiff_slowness : ContDiff ℝ ∞ κ.slowness :=
  ((contDiff_infty_iff_deriv.1 κ.contDiff_toFun).2).inv fun t => (κ.deriv_pos t).ne'

theorem slowness_pos (t : ℝ) : 0 < κ.slowness t := inv_pos.2 (κ.deriv_pos t)

theorem slowness_eq_one {t : ℝ} (ht : t ≤ 0) : κ.slowness t = 1 := by
  rw [slowness, κ.deriv_eq_one ht, inv_one]

/-- The change back. -/
@[simps]
def symm : TimeChange where
  toFun := κ.invFun
  invFun := κ.toFun
  contDiff_toFun := κ.contDiff_invFun
  contDiff_invFun := κ.contDiff_toFun
  left_inv := κ.right_inv
  right_inv := κ.left_inv
  eq_self _ := κ.invFun_eq_self

end TimeChange

/-- A part of a neck of length `2 r`: the times between `lower` and `upper`. -/
structure Slab (r : ℝ) where
  /-- The time at which it begins. -/
  lower : ℝ
  /-- The time at which it ends. -/
  upper : ℝ
  nonneg : 0 ≤ lower
  lt : lower < upper
  le : upper ≤ 2 * r

namespace Slab

variable {r : ℝ} (S : Slab r)

/-- **The times on a neck which becomes longer.**  The times before the slab stand still, and those
after it have the speed one. -/
def flow : ℝ → ℝ → ℝ := (exists_flow S.lt).choose

theorem contDiff_flow : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.flow p.1 p.2 :=
  (exists_flow S.lt).choose_spec.1

@[simp]
theorem flow_zero (t : ℝ) : S.flow 0 t = t := (exists_flow S.lt).choose_spec.2.1 t

/-- The flow. -/
theorem flow_add (a b t : ℝ) : S.flow (a + b) t = S.flow a (S.flow b t) :=
  (exists_flow S.lt).choose_spec.2.2.1 a b t

theorem flow_neg_flow (a t : ℝ) : S.flow (-a) (S.flow a t) = t := by
  rw [← S.flow_add, neg_add_cancel, S.flow_zero]

theorem flow_flow_neg (a t : ℝ) : S.flow a (S.flow (-a) t) = t := by
  rw [← S.flow_add, add_neg_cancel, S.flow_zero]

variable {a t : ℝ}

theorem flow_of_le (ht : t ≤ S.lower) : S.flow a t = t :=
  (exists_flow S.lt).choose_spec.2.2.2.1 a t ht

theorem flow_of_ge (ha : 0 ≤ a) (ht : S.upper ≤ t) : S.flow a t = t + a :=
  (exists_flow S.lt).choose_spec.2.2.2.2 a ha t ht

/-- The change of the times on the left half. -/
@[simps]
def left (a : ℝ) : TimeChange where
  toFun := S.flow a
  invFun := S.flow (-a)
  contDiff_toFun := S.contDiff_flow.comp (contDiff_const.prodMk contDiff_id)
  contDiff_invFun := S.contDiff_flow.comp (contDiff_const.prodMk contDiff_id)
  left_inv := S.flow_neg_flow a
  right_inv := S.flow_flow_neg a
  eq_self _ ht := S.flow_of_le (ht.trans S.nonneg)

/-- The change of the times on the right half. -/
@[simps]
def right (ha : 0 ≤ a) : TimeChange where
  toFun t := 2 * r + a - S.flow a (2 * r - t)
  invFun t := 2 * r - S.flow (-a) (2 * r + a - t)
  contDiff_toFun := contDiff_const.sub (S.contDiff_flow.comp
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id)))
  contDiff_invFun := contDiff_const.sub (S.contDiff_flow.comp
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id)))
  left_inv t := by rw [sub_sub_cancel, S.flow_neg_flow, sub_sub_cancel]
  right_inv t := by rw [sub_sub_cancel, S.flow_flow_neg, sub_sub_cancel]
  eq_self t ht := by
    rw [S.flow_of_ge ha (S.le.trans (by linarith))]
    ring

/-- Before and after the slab the old times run as the new ones. -/
theorem slowness_eq_one (ha : 0 ≤ a) (ht : t ∉ Ioo S.lower S.upper) :
    (S.left a).slowness t = 1 := by
  rw [TimeChange.slowness, inv_eq_one]
  rcases le_or_gt t S.lower with h | h
  · have h1 : HasDerivWithinAt (S.left a).toFun 1 (Iic S.lower) t :=
      (hasDerivWithinAt_id t _).congr (fun u hu => S.flow_of_le hu) (S.flow_of_le h)
    exact (uniqueDiffOn_Iic S.lower t h).eq_deriv _ ((S.left a).hasDerivAt t).hasDerivWithinAt h1
  · have h0 : S.upper ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
    have h1 : HasDerivWithinAt (S.left a).toFun 1 (Ici S.upper) t :=
      ((hasDerivWithinAt_id t _).add_const a).congr (fun u hu => S.flow_of_ge ha hu)
        (S.flow_of_ge ha h0)
    exact (uniqueDiffOn_Ici S.upper t h0).eq_deriv _ ((S.left a).hasDerivAt t).hasDerivWithinAt h1

/-- The speed of a neck which becomes longer twice. -/
theorem slowness_add (a b t : ℝ) : (S.left (a + b)).slowness t =
    (S.left b).slowness (S.flow a t) * (S.left a).slowness t := by
  have h1 := ((S.left b).hasDerivAt (S.flow a t)).comp t ((S.left a).hasDerivAt t)
  have h2 : (S.left b).toFun ∘ S.flow a = (S.left (a + b)).toFun := funext fun t => by
    simp only [Function.comp_apply, left_toFun, add_comm a, S.flow_add]
  rw [h2] at h1
  rw [TimeChange.slowness, h1.deriv, mul_inv]
  rfl

/-- The slab as a part of the longer neck. -/
@[simps]
def lengthened (ha : 0 ≤ a) : Slab (r + a / 2) where
  lower := S.lower
  upper := S.upper
  nonneg := S.nonneg
  lt := S.lt
  le := S.le.trans (by linarith)

end Slab

end FurtherProofs.InstantonKnot
