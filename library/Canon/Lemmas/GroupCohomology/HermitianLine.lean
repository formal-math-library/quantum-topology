/-
Frames of 2-cocycles with values in hermitian lines, and the 3-cocycles they give.
-/
import Canon.GroupCohomology.Cocycle3
import Canon.GroupCohomology.HermitianLineCocycle
import Canon.Lemmas.GroupCohomology.TrivialLines
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Frames of 2-cocycles with values in hermitian lines

Every 2-cocycle `τ` with values in hermitian lines has a frame.  Its values on a frame form a
3-cocycle with values in the circle group, and the 3-cocycles of two frames differ by the
coboundary of the phases that carry one frame to the other.  Conversely every 3-cocycle with
values in the circle group is the 3-cocycle of a frame of a 2-cocycle with values in the trivial
lines `ℂ`.

## Main statements

* `groupCohomology.HermitianLineCocycle.nonempty_frame`: frames exist.
* `groupCohomology.HermitianLineCocycle.isMulCocycle₃_frameValue`,
  `groupCohomology.HermitianLineCocycle.exists_circle_frameValue`: the values on a frame are a
  3-cocycle, with values in the circle group.
* `groupCohomology.HermitianLineCocycle.exists_frameValue_eq_mul`: change of frame.
* `groupCohomology.HermitianLineCocycle.θ_eq_frameValue_mul`: the isometries in the coordinates
  of a frame.
* `groupCohomology.HermitianLineCocycle.ofMulCocycle₃`: the 2-cocycle with trivial lines of a
  3-cocycle with values in the circle group, with its frame `oneFrame` and the values
  `frameValue_ofMulCocycle₃` on it.
-/

open scoped ComplexConjugate

namespace groupCohomology

namespace HermitianLineCocycle

variable {G : Type*} [Group G]

/-- Every 2-cocycle with values in hermitian lines has a frame. -/
theorem nonempty_frame (τ : HermitianLineCocycle G) : Nonempty τ.Frame := by
  have h : ∀ x y, ∃ v : τ.K x y, ‖v‖ = 1 := fun x y => by
    have : Nontrivial (τ.K x y) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [τ.finrank_eq_one]; exact one_pos)
    obtain ⟨v, hv⟩ := exists_ne (0 : τ.K x y)
    exact ⟨(‖v‖⁻¹ : ℂ) • v, by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  exact ⟨⟨fun x y => (h x y).choose, fun x y => (h x y).choose_spec⟩⟩

/-- The values of a 2-cocycle with values in hermitian lines on a frame have modulus one. -/
theorem norm_frameValue (τ : HermitianLineCocycle G) (k : τ.Frame) (x y z : G) :
    ‖(τ.frameValue k x y z : ℂ)‖ = 1 := by
  simp only [frameValue, Units.val_mk0]
  rw [τ.norm_θ, k.2, k.2, k.2, k.2]
  norm_num

/-- The values of a 2-cocycle with values in hermitian lines on a frame satisfy the 3-cocycle
equation. -/
theorem isMulCocycle₃_frameValue (τ : HermitianLineCocycle G) (k : τ.Frame) :
    IsMulCocycle₃B (τ.frameValue k) := by
  intro x y z w
  have h := τ.cocycle k.1 k.2 x y z w
  apply Units.ext
  simp only [Units.val_mul, frameValue, Units.val_mk0]
  have hne : ∀ a b c : G,
      τ.θ a b c (k.1 b c) (k.1 (a * b) c) (k.1 a (b * c)) (k.1 a b) ≠ 0 :=
    fun a b c => (τ.frameValue k a b c).ne_zero
  have h1 := hne (x * y) z w
  have h2 := hne x y (z * w)
  field_simp at h
  linear_combination -h

/-- The values of a 2-cocycle with values in hermitian lines on a frame are a 3-cocycle with
values in the circle group. -/
theorem exists_circle_frameValue (τ : HermitianLineCocycle G) (k : τ.Frame) :
    ∃ ω : G → G → G → Circle, IsMulCocycle₃B ω ∧
      ∀ x y z, τ.frameValue k x y z = Circle.toUnits (ω x y z) := by
  refine ⟨fun x y z => ⟨τ.frameValue k x y z,
    mem_sphere_zero_iff_norm.2 (τ.norm_frameValue k x y z)⟩, fun x y z w => ?_,
    fun x y z => Units.ext rfl⟩
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) (τ.isMulCocycle₃_frameValue k x y z w)
  exact Circle.ext h

/-- The 3-cocycles of two frames of a 2-cocycle with values in hermitian lines differ by the
coboundary of the phases that carry the first frame to the second. -/
theorem exists_frameValue_eq_mul (τ : HermitianLineCocycle G) (k k' : τ.Frame) :
    ∃ c : G → G → Circle, (∀ x y, k'.1 x y = (c x y : ℂ) • k.1 x y) ∧ ∀ x y z,
      τ.frameValue k' x y z = τ.frameValue k x y z *
        Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) := by
  have h : ∀ x y, ∃ c : Circle, k'.1 x y = (c : ℂ) • k.1 x y := by
    intro x y
    have hu0 : k.1 x y ≠ 0 := norm_ne_zero_iff.1 (by rw [k.2]; exact one_ne_zero)
    obtain ⟨c, hc⟩ :=
      (finrank_eq_one_iff_of_nonzero' (k.1 x y) hu0).1 (τ.finrank_eq_one x y) (k'.1 x y)
    have hn : ‖c‖ = 1 := by
      have h1 := congrArg norm hc
      rw [norm_smul, k.2, k'.2, mul_one] at h1
      exact h1
    exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hn⟩, hc.symm⟩
  choose c hc using h
  refine ⟨c, hc, fun x y z => Units.ext ?_⟩
  simp only [frameValue, Units.val_mul, Units.val_mk0, Circle.toUnits_apply, Circle.coe_mul,
    Circle.coe_inv_eq_conj]
  rw [hc y z, hc (x * y) z, hc x (y * z), hc x y]
  simp only [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul,
    starRingEnd_apply]
  ring

/-- Every vector of a line of a 2-cocycle with values in hermitian lines is the multiple of the
vector of a frame by its inner product with that vector. -/
theorem inner_smul_frame (τ : HermitianLineCocycle G) (k : τ.Frame) (x y : G) (v : τ.K x y) :
    inner ℂ (k.1 x y) v • k.1 x y = v := by
  have hk0 : k.1 x y ≠ 0 := norm_ne_zero_iff.1 (by rw [k.2]; exact one_ne_zero)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (k.1 x y) hk0).1 (τ.finrank_eq_one x y) v
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, k.2]
  simp

/-- The isometries of a 2-cocycle with values in hermitian lines in the coordinates of a frame:
`θ x y z` is its value on the frame times the coordinates of the first and the third vector and
the conjugates of the coordinates of the second and the fourth. -/
theorem θ_eq_frameValue_mul (τ : HermitianLineCocycle G) (k : τ.Frame) (x y z : G)
    (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y) :
    τ.θ x y z a b c d = τ.frameValue k x y z * inner ℂ (k.1 y z) a *
      conj (inner ℂ (k.1 (x * y) z) b) * inner ℂ (k.1 x (y * z)) c *
      conj (inner ℂ (k.1 x y) d) := by
  conv_lhs => rw [← τ.inner_smul_frame k y z a, ← τ.inner_smul_frame k (x * y) z b,
    ← τ.inner_smul_frame k x (y * z) c, ← τ.inner_smul_frame k x y d]
  simp only [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul,
    starRingEnd_apply, frameValue, Units.val_mk0]
  ring

/-- The 2-cocycle with values in the trivial hermitian lines `ℂ` of a 3-cocycle `ω` with values
in the circle group: `θ x y z (a, b, c, d) = ω x y z * a * conj b * c * conj d`. -/
noncomputable def ofMulCocycle₃ (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) :
    HermitianLineCocycle G where
  K _ _ := ℂ
  finrank_eq_one _ _ := Module.finrank_self ℂ
  θ x y z := quadForm (ω x y z)
  norm_θ x y z a b c d := by
    simp only [quadForm_apply, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul]
  cocycle u hu x y z w := by
    have hc : ∀ a b, conj (u a b) = (u a b)⁻¹ := fun a b => (RCLike.inv_eq_conj (hu a b)).symm
    have hne : ∀ a b, u a b ≠ 0 := fun a b => norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    have h := congrArg (fun c : Circle => (c : ℂ)) (hω x y z w)
    simp only [Circle.coe_mul] at h
    have hA := Circle.coe_ne_zero (ω y z w)
    have hB := Circle.coe_ne_zero (ω (x * y) z w)
    have hC := Circle.coe_ne_zero (ω x (y * z) w)
    have hD := Circle.coe_ne_zero (ω x y (z * w))
    have hE := Circle.coe_ne_zero (ω x y z)
    have h1 := hne z w
    have h2 := hne (y * z) w
    have h3 := hne y (z * w)
    have h4 := hne y z
    have h5 := hne (x * (y * z)) w
    have h6 := hne (x * y) (z * w)
    have h7 := hne (x * y) z
    have h8 := hne x (y * (z * w))
    have h9 := hne x (y * z)
    have h10 := hne x y
    simp only [quadForm_apply, hc, mul_assoc x y z, mul_assoc y z w]
    field_simp
    linear_combination -h

/-- The frame of the 2-cocycle with trivial lines of a 3-cocycle whose vectors are all `1`. -/
def oneFrame (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) : (ofMulCocycle₃ ω hω).Frame :=
  ⟨fun _ _ => (1 : ℂ), fun _ _ => (norm_one : ‖(1 : ℂ)‖ = 1)⟩

/-- On the frame `1`, the 2-cocycle with trivial lines of a 3-cocycle `ω` takes the values of
`ω`. -/
theorem frameValue_ofMulCocycle₃ (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) (x y z : G) :
    (ofMulCocycle₃ ω hω).frameValue (oneFrame ω hω) x y z = Circle.toUnits (ω x y z) := by
  apply Units.ext
  show quadForm (ω x y z) 1 1 1 1 = ω x y z
  simp

end HermitianLineCocycle

/-- For an element `g` of a group with `g * g = 1`, the coboundary `f` of a 2-cochain `c` has
`f g g g * f g 1 g = 1`. -/
theorem coboundary_mul_of_mul_self {G M : Type*} [Group G] [CommGroup M] (c : G → G → M) {g : G}
    (hg : g * g = 1) :
    c g g * (c (g * g) g)⁻¹ * c g (g * g) * (c g g)⁻¹ *
      (c 1 g * (c (g * 1) g)⁻¹ * c g (1 * g) * (c g 1)⁻¹) = 1 := by
  rw [hg, mul_one, one_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

end groupCohomology
