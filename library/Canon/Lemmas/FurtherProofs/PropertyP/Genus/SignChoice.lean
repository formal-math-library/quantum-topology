/-
Functions which are continuous up to sign.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Functions which are continuous up to sign

A function without zeros which is continuous up to sign near a point becomes continuous near the
point if it is multiplied with suitable signs.  They are unique up to a constant.

## Main definition

* `FurtherProofs.PropertyP.IsSignChoice w σ x`: the signs `σ` make `w` continuous near `x`.

## Main results

* `FurtherProofs.PropertyP.IsSignChoice.eventually_mul_eq`: uniqueness.
* `FurtherProofs.PropertyP.isSignChoice_of_eventually`: existence.
* `FurtherProofs.PropertyP.continuous_of_isSignChoice`: functions on a product.
-/

open Filter Set Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
  {w : X → V} {σ τ : X → ℤˣ} {x : X}

/-- Near `x` the function `w` is continuous if it is multiplied with the signs `σ`. -/
def IsSignChoice (w : X → V) (σ : X → ℤˣ) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => (σ y : ℤ) • w y) y

theorem isSignChoice_of_eventually {u : X → V} (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y)
    (h : ∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) : ∃ σ, IsSignChoice w σ x := by
  classical
  refine ⟨fun y => if w y = u y then 1 else -1, ?_⟩
  filter_upwards [hu, eventually_eventually_nhds.2 h] with y h1 h2
  refine h1.congr ?_
  filter_upwards [h2] with z hz
  split_ifs with h3
  · simp [h3]
  · simp [hz.resolve_left h3]

namespace IsSignChoice

theorem eventually (h : IsSignChoice w σ x) : ∀ᶠ y in 𝓝 x, IsSignChoice w σ y :=
  eventually_eventually_nhds.2 h

theorem comp (h : IsSignChoice w σ x) {f : Y → X} (hf : Continuous f) {y : Y} (hy : f y = x) :
    IsSignChoice (w ∘ f) (σ ∘ f) y := by
  subst hy
  filter_upwards [hf.continuousAt.eventually h] with z hz
  exact ContinuousAt.comp (g := fun y => (σ y : ℤ) • w y) hz hf.continuousAt

/-- **The signs are unique** up to a constant. -/
theorem eventually_mul_eq [NormedSpace ℝ V] (hσ : IsSignChoice w σ x) (hτ : IsSignChoice w τ x)
    (h0 : w x ≠ 0) :
    ∀ᶠ y in 𝓝 x, σ y * τ y = σ x * τ x := by
  set c := σ x * τ x with hc
  have h1 : ContinuousAt (fun y => (σ y : ℤ) • w y + (c : ℤ) • (τ y : ℤ) • w y) x :=
    hσ.self_of_nhds.add (hτ.self_of_nhds.const_smul (c : ℤ))
  have h2 : (σ x : ℤ) • w x + (c : ℤ) • (τ x : ℤ) • w x ≠ 0 := by
    rw [smul_smul, ← Units.val_mul, hc, mul_assoc, Int.units_mul_self, mul_one, ← two_smul ℝ]
    refine smul_ne_zero two_ne_zero ?_
    rcases Int.units_eq_one_or (σ x) with h | h <;> simpa [h]
  filter_upwards [h1.eventually_ne h2] with y hy
  by_contra h3
  refine hy ?_
  have h4 : c * τ y = -σ y := by
    rw [← neg_eq_iff_eq_neg.2 (Int.units_ne_iff_eq_neg.1 h3), neg_mul, mul_assoc,
      Int.units_mul_self, mul_one]
  rw [smul_smul, ← Units.val_mul, h4, Units.val_neg, neg_smul, add_neg_cancel]

end IsSignChoice

/-! ### Products -/

variable [NormedSpace ℝ V]

/-- A function on a product which is continuous in the second coordinate: near a point signs may be
chosen which depend on the first coordinate only. -/
theorem exists_isSignChoice_fst [LocallyConnectedSpace Y] {w : X × Y → V}
    (h0 : ∀ z, w z ≠ 0) (hY : ∀ x, Continuous fun y => w (x, y)) {x₀ : X} {y₁ : Y}
    {τ : X × Y → ℤˣ} (hτ : IsSignChoice w τ (x₀, y₁)) :
    ∃ W ∈ 𝓝 y₁, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ W,
      ContinuousAt (fun z => (τ (z.1, y₁) : ℤ) • w z) (x, y) := by
  obtain ⟨U, W, hU, hx, hW, hy, hUW⟩ := mem_nhds_prod_iff'.1 hτ.eventually
  have hWy := mem_connectedComponentIn hy
  have h1 (x : X) (hx : x ∈ U) (y : Y) (hy' : y ∈ connectedComponentIn W y₁) :
      τ (x, y) = τ (x, y₁) := by
    refine isPreconnected_connectedComponentIn.constant (f := fun y => τ (x, y)) (fun y hy => ?_)
      hy' hWy
    have h2 : IsSignChoice w τ (x, y) := hUW ⟨hx, connectedComponentIn_subset W y₁ hy⟩
    have h3 : IsSignChoice (fun y => w (x, y)) 1 y := .of_forall fun y => by
      simpa using (hY x).continuousAt
    have h4 := (h2.comp (f := fun y => (x, y)) (Continuous.prodMk_right x) rfl).eventually_mul_eq
      h3 (h0 _)
    refine ((continuousAt_const (y := τ (x, y))).congr
      (h4.mono fun y' hy' => ?_)).continuousWithinAt
    simpa using hy'.symm
  refine ⟨_, hW.connectedComponentIn.mem_nhds hWy, ?_⟩
  filter_upwards [hU.mem_nhds hx] with x hx y hy
  have h2 : IsSignChoice w τ (x, y) := hUW ⟨hx, connectedComponentIn_subset W y₁ hy⟩
  refine h2.self_of_nhds.congr ?_
  filter_upwards [(hU.prod hW.connectedComponentIn).mem_nhds ⟨hx, hy⟩] with z hz
  rw [← h1 z.1 hz.1 z.2 hz.2]

/-- **Functions on a product which are continuous up to sign** are continuous if they are continuous
in the second coordinate and on one slice. -/
theorem continuous_of_isSignChoice [PreconnectedSpace Y] [LocallyConnectedSpace Y] {w : X × Y → V}
    (h0 : ∀ z, w z ≠ 0) (h : ∀ z, ∃ σ, IsSignChoice w σ z)
    (hY : ∀ x, Continuous fun y => w (x, y)) {y₀ : Y} (hX : Continuous fun x => w (x, y₀)) :
    Continuous w := by
  refine continuous_iff_continuousAt.2 fun ⟨x₀, y₁⟩ => ?_
  choose τ hτ using h
  choose W hW hWτ using fun y => exists_isSignChoice_fst h0 hY (hτ (x₀, y))
  let Q (y : Y) : Prop := IsSignChoice (fun x => w (x, y)) 1 x₀
  have h1 (y₁ y : Y) (hy : y ∈ W y₁) :
      Q y ↔ ∀ᶠ x in 𝓝 x₀, τ (x₀, y₁) (x, y₁) = τ (x₀, y₁) (x₀, y₁) := by
    have h2 : ∀ᶠ x in 𝓝 x₀, ContinuousAt (fun x => (τ (x₀, y₁) (x, y₁) : ℤ) • w (x, y)) x :=
      (hWτ y₁).mono fun x hx => (hx y hy).comp (f := fun x => (x, y))
        (Continuous.prodMk_left y).continuousAt
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · refine (IsSignChoice.eventually_mul_eq (σ := fun x => τ (x₀, y₁) (x, y₁)) h2 h3 (h0 _)).mono
        fun x hx => ?_
      simpa using hx
    · filter_upwards [h2, eventually_eventually_nhds.2 h3] with x h4 h5
      refine (h4.const_smul (τ (x₀, y₁) (x₀, y₁) : ℤ)).congr (h5.mono fun x hx => ?_)
      show (τ (x₀, y₁) (x₀, y₁) : ℤ) • (τ (x₀, y₁) (x, y₁) : ℤ) • w (x, y) = _
      rw [hx, smul_smul, ← Units.val_mul, Int.units_mul_self]
      rfl
  have h2 : IsLocallyConstant Q := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [hW y] with y' hy'
    exact propext ((h1 y y' hy').trans (h1 y y (mem_of_mem_nhds (hW y))).symm)
  have h3 : Q y₁ := by
    rw [h2.apply_eq_of_preconnectedSpace y₁ y₀]
    exact .of_forall fun x => by simpa using hX.continuousAt
  have h4 := (h1 y₁ y₁ (mem_of_mem_nhds (hW y₁))).1 h3
  have h5 := (hWτ y₁).self_of_nhds y₁ (mem_of_mem_nhds (hW y₁))
  refine (h5.const_smul (τ (x₀, y₁) (x₀, y₁) : ℤ)).congr ?_
  filter_upwards [continuousAt_fst.eventually h4] with z hz
  show (τ (x₀, y₁) (x₀, y₁) : ℤ) • (τ (x₀, y₁) (z.1, y₁) : ℤ) • w z = w z
  rw [hz, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

end FurtherProofs.PropertyP
