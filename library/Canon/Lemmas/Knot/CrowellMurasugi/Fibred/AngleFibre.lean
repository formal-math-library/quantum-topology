/-
The fibres of an equivariant map to the circle are path connected when some loop has degree one.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Fibres of maps to the circle that are equivariant for a flow

Let `p : E → Circle` be turned at unit speed by a flow of the path-connected space `E`.  A path
of `E` with a continuous angle is pushed by the flow into one fibre.  So two points of a fibre are
joined up to the time `2π` map of the flow, and if some loop turns once around the circle that
map preserves every path component of the fibre.

## Main results

* `Knot.isPathConnected_fibre_of_equivariant`: the fibres are path connected.
-/

open Set
open scoped unitInterval

noncomputable section

namespace Knot

variable {E : Type*} [TopologicalSpace E] {Θ : ℝ → E → E} {p : E → Circle} {z : Circle}

/-- A path with a continuous angle, pushed back by the flow into one fibre, joins the images of
its ends. -/
theorem joinedIn_fibre_push (hΘ : Continuous fun q : ℝ × E => Θ q.1 q.2)
    (hequi : ∀ s x, p (Θ s x) = Circle.exp s * p x) {γ : ℝ → E} {θ : ℝ → ℝ}
    (hγ : Continuous γ) (hθ : Continuous θ) (hlift : ∀ t ∈ I, p (γ t) = Circle.exp (θ t) * z) :
    JoinedIn (p ⁻¹' {z}) (Θ (-θ 0) (γ 0)) (Θ (-θ 1) (γ 1)) := by
  refine JoinedIn.ofLine (f := fun t => Θ (-θ t) (γ t))
    (hΘ.comp (hθ.neg.prodMk hγ)).continuousOn rfl rfl ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_preimage, mem_singleton_iff, hequi, hlift t ht, ← mul_assoc, ← Circle.exp_add,
    neg_add_cancel, Circle.exp_zero, one_mul]

/-- **Fibres of an equivariant map are path connected.**  Let `Θ` be a flow of a path-connected
space `E` that turns `p : E → Circle` at unit speed, and let a loop of `E` turn once around the
circle.  Then every fibre of `p` is path connected. -/
theorem isPathConnected_fibre_of_equivariant [PathConnectedSpace E]
    (hΘ : Continuous fun q : ℝ × E => Θ q.1 q.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hp : Continuous p)
    (hequi : ∀ s x, p (Θ s x) = Circle.exp s * p x) {δ : ℝ → E} {θ : ℝ → ℝ} (hδ : Continuous δ)
    (hθ : Continuous θ) (hloop : δ 1 = δ 0) (hdeg : θ 1 = θ 0 + 2 * Real.pi)
    (hlift : ∀ t ∈ I, p (δ t) = Circle.exp (θ t)) (z : Circle) :
    IsPathConnected (p ⁻¹' {z}) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, Circle.exp α = z := ⟨_, Circle.exp_arg z⟩
  have htwo : ∀ {x}, p x = z → p (Θ (2 * Real.pi) x) = z := fun hx => by
    rw [hequi, Circle.exp_two_pi, one_mul, hx]
  -- the time `2 π` map and its inverse preserve the path components of the fibre
  have hmap : ∀ (s : ℝ) {x y}, Circle.exp s = 1 → JoinedIn (p ⁻¹' {z}) x y →
      JoinedIn (p ⁻¹' {z}) (Θ s x) (Θ s y) := fun s x y hs hxy => by
    have hc : Continuous (Θ s) := hΘ.comp (continuous_const.prodMk continuous_id)
    refine (hxy.map hc).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_preimage, mem_singleton_iff, hequi, hs, one_mul]
    exact hw
  -- a point joined with its image under the time `2 π` map
  have hc : ∃ c, p c = z ∧ JoinedIn (p ⁻¹' {z}) c (Θ (2 * Real.pi) c) := by
    have hl : ∀ t ∈ I, p (δ t) = Circle.exp (θ t - α) * z := fun t ht => by
      rw [hlift t ht, ← hα, ← Circle.exp_add, sub_add_cancel]
    have h := joinedIn_fibre_push hΘ hequi hδ (hθ.sub continuous_const) hl
    refine ⟨_, h.target_mem, ?_⟩
    rw [← hadd, hloop]
    rw [hloop] at h
    convert h.symm using 2
    simp only [Pi.sub_apply, hdeg]
    ring
  obtain ⟨c, hcz, hcc⟩ := hc
  -- every point is joined with a translate of `c`
  have hjoin : ∀ y, p y = z →
      ∃ k : ℤ, JoinedIn (p ⁻¹' {z}) c (Θ ((k : ℝ) * (2 * Real.pi)) y) := fun y hy => by
    let γ := (PathConnectedSpace.joined c y).somePath
    have hγc : Continuous γ.extend := γ.continuous_extend
    obtain ⟨Γ, hΓ, hΓ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      ⟨fun t : I => p (γ t) * z⁻¹, (hp.comp γ.continuous).mul continuous_const⟩ 0
      (by simp [hcz])
    have hl : ∀ t ∈ I, p (γ.extend t) = Circle.exp (IccExtend zero_le_one Γ t) * z :=
      fun t ht => by
        rw [IccExtend_of_mem _ _ ht, γ.extend_apply ht]
        have h1 := congrFun hΓ ⟨t, ht⟩
        simp only [Function.comp_apply, ContinuousMap.coe_mk] at h1
        rw [h1, inv_mul_cancel_right]
    have h := joinedIn_fibre_push hΘ hequi hγc (Γ.continuous.Icc_extend' (h := zero_le_one)) hl
    rw [Path.extend_zero, Path.extend_one, IccExtend_left, IccExtend_right] at h
    rw [show Γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 from hΓ0, neg_zero, h0] at h
    have h1 := h.target_mem
    rw [mem_preimage, mem_singleton_iff, hequi, hy, mul_eq_right] at h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
    exact ⟨k, hk ▸ h⟩
  -- so every point is joined with its image
  have hone : ∀ y, p y = z → JoinedIn (p ⁻¹' {z}) y (Θ (2 * Real.pi) y) := fun y hy => by
    obtain ⟨k, hk⟩ := hjoin y hy
    have h1 := hk.symm.trans (hcc.trans (hmap _ Circle.exp_two_pi hk))
    have h2 := hmap (-((k : ℝ) * (2 * Real.pi)))
      (by rw [Circle.exp_neg, Circle.exp_int_mul_two_pi, inv_one]) h1
    have e0 : Θ (-((k : ℝ) * (2 * Real.pi))) (Θ ((k : ℝ) * (2 * Real.pi)) y) = y := by
      rw [← hadd, neg_add_cancel, h0]
    have e1 : Θ (-((k : ℝ) * (2 * Real.pi))) (Θ (2 * Real.pi) (Θ ((k : ℝ) * (2 * Real.pi)) y)) =
        Θ (2 * Real.pi) y := by
      rw [← hadd, ← hadd]
      congr 1
      ring
    rwa [e0, e1] at h2
  have hall : ∀ (k : ℤ) (y), p y = z →
      JoinedIn (p ⁻¹' {z}) y (Θ ((k : ℝ) * (2 * Real.pi)) y) := fun k => by
    induction k using Int.induction_on with
    | zero =>
      intro y hy
      simpa [h0] using JoinedIn.refl (show y ∈ p ⁻¹' {z} from hy)
    | succ k ih =>
      intro y hy
      have h1 := (hone y hy).trans (ih _ (htwo hy))
      rw [← hadd] at h1
      convert h1 using 2
      push_cast
      ring
    | pred k ih =>
      intro y hy
      have hy' : p (Θ (-(2 * Real.pi)) y) = z := by
        rw [hequi, Circle.exp_neg, Circle.exp_two_pi, inv_one, one_mul, hy]
      have h1 := hone _ hy'
      rw [← hadd, add_neg_cancel, h0] at h1
      have h2 := h1.symm.trans (ih _ hy')
      rw [← hadd] at h2
      convert h2 using 2
      push_cast
      ring
  refine ⟨c, hcz, fun {y} hy => ?_⟩
  obtain ⟨k, hk⟩ := hjoin y hy
  exact hk.trans (hall k y hy).symm

end Knot
