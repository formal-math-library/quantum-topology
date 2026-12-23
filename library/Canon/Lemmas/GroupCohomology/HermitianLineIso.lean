/-
Isomorphisms of 2-cocycles with values in hermitian lines.
-/
import Canon.Lemmas.GroupCohomology.HermitianLine

/-!
# Isomorphisms of 2-cocycles with values in hermitian lines

An isomorphism of 2-cocycles with values in hermitian lines is a family of isometries of their
lines that carries the isometries `θ` of the first to those of the second.  Two 2-cocycles are
isomorphic if and only if the 3-cocycles of their frames differ by the coboundary of a 2-cochain
with values in the circle group.

## Main statements

* `groupCohomology.HermitianLineCocycle.Iso`: isomorphisms.
* `groupCohomology.HermitianLineCocycle.nonempty_iso_iff`: the criterion.
-/

open scoped ComplexConjugate

namespace groupCohomology

namespace HermitianLineCocycle

variable {G : Type*} [Group G]

section Line

variable {L L' : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L']
  [InnerProductSpace ℂ L']

/-- Every vector of a hermitian line is the multiple of a unit vector `e` by its inner product
with `e`. -/
theorem inner_smul_of_finrank_eq_one (hL : Module.finrank ℂ L = 1) {e : L} (he : ‖e‖ = 1)
    (v : L) : inner ℂ e v • e = v := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' e he0).1 hL v
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp

/-- The isometry between two hermitian lines that carries a unit vector `e` of the first to a
unit vector `e'` of the second: `v ↦ ⟪e, v⟫ • e'`. -/
noncomputable def lineIsometry (hL : Module.finrank ℂ L = 1) (hL' : Module.finrank ℂ L' = 1)
    {e : L} {e' : L'} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) : L ≃ₗᵢ[ℂ] L' where
  toFun v := inner ℂ e v • e'
  map_add' v w := by rw [inner_add_right, add_smul]
  map_smul' s v := by rw [inner_smul_right, mul_smul, RingHom.id_apply]
  invFun w := inner ℂ e' w • e
  left_inv v := by
    show inner ℂ e' (inner ℂ e v • e') • e = v
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he']
    simpa using inner_smul_of_finrank_eq_one hL he v
  right_inv w := by
    show inner ℂ e (inner ℂ e' w • e) • e' = w
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
    simpa using inner_smul_of_finrank_eq_one hL' he' w
  norm_map' v := by
    show ‖inner ℂ e v • e'‖ = ‖v‖
    rw [norm_smul, he', mul_one]
    conv_rhs => rw [← inner_smul_of_finrank_eq_one hL he v]
    rw [norm_smul, he, mul_one]

theorem lineIsometry_apply (hL : Module.finrank ℂ L = 1) (hL' : Module.finrank ℂ L' = 1)
    {e : L} {e' : L'} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (v : L) :
    lineIsometry hL hL' he he' v = inner ℂ e v • e' :=
  rfl

theorem inner_lineIsometry (hL : Module.finrank ℂ L = 1) (hL' : Module.finrank ℂ L' = 1)
    {e : L} {e' : L'} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (v : L) :
    inner ℂ e' (lineIsometry hL hL' he he' v) = inner ℂ e v := by
  rw [lineIsometry_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, he']
  simp

end Line

/-- The frame `(x, y) ↦ c x y • k x y`, for a frame `k` and phases `c`. -/
def smulFrame (τ : HermitianLineCocycle G) (c : G → G → Circle) (k : τ.Frame) : τ.Frame :=
  ⟨fun x y => (c x y : ℂ) • k.1 x y, fun x y => by
    rw [norm_smul, k.2, Circle.norm_coe, mul_one]⟩

/-- The values on the frame `c • k` are those on `k` times the coboundary of the phases `c`. -/
theorem frameValue_smulFrame (τ : HermitianLineCocycle G) (c : G → G → Circle) (k : τ.Frame)
    (x y z : G) :
    τ.frameValue (τ.smulFrame c k) x y z = τ.frameValue k x y z *
      Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) := by
  apply Units.ext
  simp only [frameValue, smulFrame, Units.val_mul, Units.val_mk0, Circle.toUnits_apply,
    Circle.coe_mul, Circle.coe_inv_eq_conj, map_smul, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, smul_eq_mul, starRingEnd_apply]
  ring

/-- An isomorphism of 2-cocycles with values in hermitian lines: isometries of the lines that
carry the maps `θ` of the first cocycle to those of the second. -/
structure Iso (τ τ' : HermitianLineCocycle G) where
  /-- The isometries of the lines. -/
  φ : ∀ x y, τ.K x y ≃ₗᵢ[ℂ] τ'.K x y
  /-- The isometries of the lines carry `θ` to `θ`. -/
  map_θ : ∀ x y z a b c d,
    τ'.θ x y z (φ y z a) (φ (x * y) z b) (φ x (y * z) c) (φ x y d) = τ.θ x y z a b c d

/-- The 3-cocycles of frames of isomorphic 2-cocycles with values in hermitian lines differ by
the coboundary of a 2-cochain with values in the circle group. -/
theorem Iso.exists_frameValue_eq_mul {τ τ' : HermitianLineCocycle G} (e : Iso τ τ')
    (k : τ.Frame) (k' : τ'.Frame) :
    ∃ c : G → G → Circle, ∀ x y z, τ'.frameValue k' x y z = τ.frameValue k x y z *
      Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) := by
  let k₁ : τ'.Frame := ⟨fun x y => e.φ x y (k.1 x y), fun x y => by
    rw [LinearIsometryEquiv.norm_map, k.2]⟩
  obtain ⟨c, -, hc⟩ := HermitianLineCocycle.exists_frameValue_eq_mul τ' k₁ k'
  refine ⟨c, fun x y z => ?_⟩
  rw [hc]
  congr 1
  exact Units.ext (e.map_θ x y z _ _ _ _)

/-- Two 2-cocycles with values in hermitian lines whose frames have 3-cocycles that differ by the
coboundary of a 2-cochain with values in the circle group are isomorphic. -/
theorem nonempty_iso_of_frameValue_eq_mul {τ τ' : HermitianLineCocycle G} (k : τ.Frame)
    (k' : τ'.Frame) (c : G → G → Circle)
    (h : ∀ x y z, τ'.frameValue k' x y z = τ.frameValue k x y z *
      Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹)) :
    Nonempty (Iso τ τ') := by
  have h' : ∀ x y z, τ'.frameValue (τ'.smulFrame (fun x y => (c x y)⁻¹) k') x y z =
      τ.frameValue k x y z := by
    intro x y z
    rw [frameValue_smulFrame, h, mul_assoc, ← map_mul]
    rw [show c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹ *
        ((c y z)⁻¹ * (c (x * y) z)⁻¹⁻¹ * (c x (y * z))⁻¹ * (c x y)⁻¹⁻¹) = 1 by
      rw [← mul_inv, ← mul_inv, ← mul_inv, mul_inv_cancel], map_one, mul_one]
  refine ⟨⟨fun x y => lineIsometry (τ.finrank_eq_one x y) (τ'.finrank_eq_one x y) (k.2 x y)
    ((τ'.smulFrame (fun x y => (c x y)⁻¹) k').2 x y), fun x y z a b v d => ?_⟩⟩
  rw [τ'.θ_eq_frameValue_mul (τ'.smulFrame (fun x y => (c x y)⁻¹) k'),
    τ.θ_eq_frameValue_mul k, inner_lineIsometry, inner_lineIsometry, inner_lineIsometry,
    inner_lineIsometry, h']

/-- Two 2-cocycles with values in hermitian lines are isomorphic if and only if the 3-cocycles
of their frames differ by the coboundary of a 2-cochain with values in the circle group. -/
theorem nonempty_iso_iff (τ τ' : HermitianLineCocycle G) (k : τ.Frame) (k' : τ'.Frame) :
    Nonempty (Iso τ τ') ↔ ∃ c : G → G → Circle, ∀ x y z,
      τ'.frameValue k' x y z = τ.frameValue k x y z *
        Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) :=
  ⟨fun ⟨e⟩ => e.exists_frameValue_eq_mul k k', fun ⟨c, h⟩ =>
    nonempty_iso_of_frameValue_eq_mul k k' c h⟩

end HermitianLineCocycle

end groupCohomology
