/-
Functions glued from functions near the nodes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Nodes
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Profile

/-!
# Functions over the nodes

Every parameter belongs to a last node whose zone has begun.  Functions that are given near the
nodes and agree with one function off the zones are glued.  So we get the fingers of a curve.

## Main definitions

* `FurtherProofs.ContactClass.nodeIndex`: the last node.
* `FurtherProofs.ContactClass.fingerFold`, `fingerRise`, `fingerBump`: the profiles of the
  fingers at all nodes.

## Main results

* `FurtherProofs.ContactClass.IsNodes.eventually_eq`: functions are glued.
-/

open Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The last node whose zone begins before `u`. -/
def nodeIndex (b r : ℤ → ℝ) (u : ℝ) : ℤ :=
  Classical.epsilon fun k => u ∈ Ico (b k - 5 * r k) (b (k + 1) - 5 * r (k + 1))

variable {t : ℝ → ℝ} {S : Set ℝ} {m : ℕ} {b r : ℤ → ℝ} {Θ W : ℝ → ℝ}

namespace IsNodes

/-- The zones follow each other. -/
theorem strictMono (h : IsNodes t S m b r Θ W) : StrictMono fun k => b k - 5 * r k :=
  strictMono_int_of_lt_succ fun k => by linarith [h.lt k, h.radius_pos k]

/-- The zones are periodic. -/
theorem add_mul (h : IsNodes t S m b r Θ W) (k : ℤ) (i : ℤ) :
    b (k + i * m) = b k + i * (2 * π) ∧ r (k + i * m) = r k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : k + ((i : ℤ) + 1) * m = k + i * m + m := by ring
    rw [e, h.node_add, h.radius_add, ih.1, ih.2]
    push_cast
    exact ⟨by ring, rfl⟩
  | pred i ih =>
    have h1 := h.node_add (k + (-(i : ℤ) - 1) * m)
    have h2 := h.radius_add (k + (-(i : ℤ) - 1) * m)
    have e : k + (-(i : ℤ) - 1) * m + m = k + -(i : ℤ) * m := by ring
    rw [e] at h1 h2
    rw [ih.1] at h1
    rw [ih.2] at h2
    push_cast at h1 ⊢
    exact ⟨by linarith, h2.symm⟩

/-- Every parameter has a last node. -/
theorem mem_Ico (h : IsNodes t S m b r Θ W) (u : ℝ) :
    u ∈ Ico (b (nodeIndex b r u) - 5 * r (nodeIndex b r u))
      (b (nodeIndex b r u + 1) - 5 * r (nodeIndex b r u + 1)) := by
  refine Classical.epsilon_spec
    (p := fun k => u ∈ Ico (b k - 5 * r k) (b (k + 1) - 5 * r (k + 1))) ?_
  have hb : ∀ x : ℝ, ∃ k, x < b k - 5 * r k := fun x => by
    obtain ⟨i, hi⟩ := exists_int_gt ((x - (b 0 - 5 * r 0)) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at hi
    refine ⟨0 + i * m, ?_⟩
    rw [(h.add_mul 0 i).1, (h.add_mul 0 i).2]
    linarith
  have hb' : ∀ x : ℝ, ∃ k, b k - 5 * r k ≤ x := fun x => by
    obtain ⟨i, hi⟩ := exists_int_lt ((x - (b 0 - 5 * r 0)) / (2 * π))
    rw [lt_div_iff₀ (by positivity)] at hi
    refine ⟨0 + i * m, ?_⟩
    rw [(h.add_mul 0 i).1, (h.add_mul 0 i).2]
    linarith
  obtain ⟨B, hB⟩ := hb u
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => b k - 5 * r k ≤ u)
    ⟨B, fun z hz => (h.strictMono.lt_iff_lt.1 (hz.trans_lt hB)).le⟩ (hb' u)
  exact ⟨k, hk, not_le.1 fun h1 => (hmax _ h1).not_gt (lt_add_one k)⟩

/-- The last node is unique. -/
theorem nodeIndex_eq (h : IsNodes t S m b r Θ W) {u : ℝ} {k : ℤ}
    (hu : u ∈ Ico (b k - 5 * r k) (b (k + 1) - 5 * r (k + 1))) : nodeIndex b r u = k := by
  have h1 := h.mem_Ico u
  refine le_antisymm ?_ ?_
  · exact Int.lt_add_one_iff.1 (h.strictMono.lt_iff_lt.1 (h1.1.trans_lt hu.2))
  · exact Int.lt_add_one_iff.1 (h.strictMono.lt_iff_lt.1 (hu.1.trans_lt h1.2))

/-- In a zone the node is the middle of the zone. -/
theorem nodeIndex_eq_of_abs_le (h : IsNodes t S m b r Θ W) {u : ℝ} {k : ℤ}
    (hu : |u - b k| ≤ 5 * r k) : nodeIndex b r u = k :=
  h.nodeIndex_eq ⟨by linarith [(abs_le.1 hu).1], (sub_le_iff_le_add'.1 (abs_le.1 hu).2).trans_lt
      (h.lt k)⟩

/-- The last node is periodic. -/
theorem nodeIndex_add (h : IsNodes t S m b r Θ W) (u : ℝ) :
    nodeIndex b r (u + 2 * π) = nodeIndex b r u + m := by
  have h1 := h.mem_Ico u
  refine h.nodeIndex_eq ?_
  rw [h.node_add, h.radius_add, add_right_comm, h.node_add, h.radius_add]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **Functions are glued** over the nodes if they agree off the zones. -/
theorem eventually_eq (h : IsNodes t S m b r Θ W) {α : Type*} {G : ℤ → ℝ → α} {g : ℝ → α}
    (hG : ∀ k u, 4 * r k ≤ |u - b k| → G k u = g u) (u : ℝ) :
    ∀ᶠ x in 𝓝 u, G (nodeIndex b r x) x = G (nodeIndex b r u) x := by
  have h1 := h.mem_Ico u
  set k := nodeIndex b r u with hk
  rcases h1.1.eq_or_lt with h2 | h2
  · have h3 := h.lt (k - 1)
    rw [sub_add_cancel] at h3
    have h4 := h.radius_pos k
    have h5 := h.radius_pos (k - 1)
    filter_upwards [Ioo_mem_nhds (show b (k - 1) + 5 * r (k - 1) < u from h3.trans_eq h2)
      (show u < b k - 4 * r k by linarith)] with x hx
    have h6 : G k x = g x := hG k x (le_abs'.2 (Or.inl (sub_le_iff_le_add'.2 hx.2.le)))
    rcases le_or_gt (b k - 5 * r k) x with h7 | h7
    · rw [h.nodeIndex_eq ⟨h7, by linarith [hx.2, h.lt k]⟩]
    · rw [h.nodeIndex_eq (k := k - 1) ⟨by linarith [hx.1], by rwa [sub_add_cancel]⟩, h6]
      exact hG _ _ (le_abs'.2 (Or.inr (by linarith [hx.1])))
  · filter_upwards [Ioo_mem_nhds h2 h1.2] with x hx
    rw [h.nodeIndex_eq ⟨hx.1.le, hx.2⟩]

end IsNodes

/-- The parameters of the legs on which the fingers are. -/
def fingerFold (b r : ℤ → ℝ) (u : ℝ) : ℝ :=
  b (nodeIndex b r u) +
    r (nodeIndex b r u) * foldProfile ((u - b (nodeIndex b r u)) / r (nodeIndex b r u))

/-- The way of the fingers along the legs. -/
def fingerRise (b r : ℤ → ℝ) (u : ℝ) : ℝ :=
  riseProfile ((u - b (nodeIndex b r u)) / r (nodeIndex b r u))

/-- The bumps about the tips of the fingers. -/
def fingerBump (b r : ℤ → ℝ) (u : ℝ) : ℝ :=
  bumpProfile ((u - b (nodeIndex b r u)) / r (nodeIndex b r u))

namespace IsNodes

/-- Far from a node the place in its zone is far. -/
theorem le_abs_div (h : IsNodes t S m b r Θ W) {k : ℤ} {u c : ℝ} (hu : c * r k ≤ |u - b k|) :
    c ≤ |(u - b k) / r k| := by
  rwa [abs_div, abs_of_pos (h.radius_pos k), le_div_iff₀ (h.radius_pos k)]

/-- The folds near a parameter. -/
theorem eventually_fold (h : IsNodes t S m b r Θ W) (u : ℝ) : ∀ᶠ x in 𝓝 u, fingerFold b r x =
    b (nodeIndex b r u) +
      r (nodeIndex b r u) * foldProfile ((x - b (nodeIndex b r u)) / r (nodeIndex b r u)) := by
  refine h.eventually_eq (G := fun k x => b k + r k * foldProfile ((x - b k) / r k)) (g := id)
    (fun k x hx => ?_) u
  rw [foldProfile_eq_self (h.le_abs_div hx), mul_div_cancel₀ _ (h.radius_pos k).ne']
  exact add_sub_cancel _ _

/-- The rises near a parameter. -/
theorem eventually_rise (h : IsNodes t S m b r Θ W) (u : ℝ) : ∀ᶠ x in 𝓝 u, fingerRise b r x =
    riseProfile ((x - b (nodeIndex b r u)) / r (nodeIndex b r u)) :=
  h.eventually_eq (G := fun k x => riseProfile ((x - b k) / r k)) (g := 0)
    (fun _ _ hx => riseProfile_eq_zero (h.le_abs_div hx)) u

/-- The bumps near a parameter. -/
theorem eventually_bump (h : IsNodes t S m b r Θ W) (u : ℝ) : ∀ᶠ x in 𝓝 u, fingerBump b r x =
    bumpProfile ((x - b (nodeIndex b r u)) / r (nodeIndex b r u)) :=
  h.eventually_eq (G := fun k x => bumpProfile ((x - b k) / r k)) (g := 0)
    (fun k _ hx => bumpProfile_eq_zero
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.le_abs_div hx))) u

/-- The folds are smooth. -/
theorem contDiff_fold (h : IsNodes t S m b r Θ W) : ContDiff ℝ ∞ (fingerFold b r) :=
  contDiff_iff_contDiffAt.2 fun u => ((contDiff_const.add (contDiff_const.mul
    (contDiff_foldProfile.comp ((contDiff_id.sub contDiff_const).div_const _)))).contDiffAt
      ).congr_of_eventuallyEq (h.eventually_fold u)

/-- The rises are smooth. -/
theorem contDiff_rise (h : IsNodes t S m b r Θ W) : ContDiff ℝ ∞ (fingerRise b r) :=
  contDiff_iff_contDiffAt.2 fun u => ((contDiff_riseProfile.comp
    ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt
      ).congr_of_eventuallyEq (h.eventually_rise u)

/-- The bumps are smooth. -/
theorem contDiff_bump (h : IsNodes t S m b r Θ W) : ContDiff ℝ ∞ (fingerBump b r) :=
  contDiff_iff_contDiffAt.2 fun u => ((contDiff_bumpProfile.comp
    ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt
      ).congr_of_eventuallyEq (h.eventually_bump u)

/-- The derivative of the folds. -/
theorem hasDerivAt_fold (h : IsNodes t S m b r Θ W) (u : ℝ) : HasDerivAt (fingerFold b r)
    (deriv foldProfile ((u - b (nodeIndex b r u)) / r (nodeIndex b r u))) u := by
  set k := nodeIndex b r u
  have h1 : HasDerivAt (fun x => (x - b k) / r k) (1 / r k) u :=
    ((hasDerivAt_id u).sub_const (b k)).div_const (r k)
  have h2 := (((contDiff_foldProfile.differentiable (by simp) _).hasDerivAt.comp u h1).const_mul
    (r k)).const_add (b k)
  refine (h2.congr_of_eventuallyEq (h.eventually_fold u)).congr_deriv ?_
  have := (h.radius_pos k).ne'
  field_simp

/-- The derivative of the rises. -/
theorem hasDerivAt_rise (h : IsNodes t S m b r Θ W) (u : ℝ) : HasDerivAt (fingerRise b r)
    (deriv riseProfile ((u - b (nodeIndex b r u)) / r (nodeIndex b r u)) / r (nodeIndex b r u))
      u := by
  set k := nodeIndex b r u
  have h1 : HasDerivAt (fun x => (x - b k) / r k) (1 / r k) u :=
    ((hasDerivAt_id u).sub_const (b k)).div_const (r k)
  have h2 := (contDiff_riseProfile.differentiable (by simp) _).hasDerivAt.comp u h1
  exact (h2.congr_of_eventuallyEq (h.eventually_rise u)).congr_deriv (by ring)

/-- The folds are periodic. -/
theorem fold_add (h : IsNodes t S m b r Θ W) (u : ℝ) :
    fingerFold b r (u + 2 * π) = fingerFold b r u + 2 * π := by
  rw [fingerFold, fingerFold, h.nodeIndex_add, h.node_add, h.radius_add, add_sub_add_right_eq_sub]
  ring

/-- The rises are periodic. -/
theorem rise_add (h : IsNodes t S m b r Θ W) (u : ℝ) :
    fingerRise b r (u + 2 * π) = fingerRise b r u := by
  rw [fingerRise, fingerRise, h.nodeIndex_add, h.node_add, h.radius_add, add_sub_add_right_eq_sub]

/-- The bumps are periodic. -/
theorem bump_add (h : IsNodes t S m b r Θ W) (u : ℝ) :
    fingerBump b r (u + 2 * π) = fingerBump b r u := by
  rw [fingerBump, fingerBump, h.nodeIndex_add, h.node_add, h.radius_add, add_sub_add_right_eq_sub]

end IsNodes

end FurtherProofs.ContactClass
