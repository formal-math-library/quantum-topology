import Canon.Lemmas.LanglandsStatement.RankedDeterminant
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Maps between empty exterior products

A map between the products of no vectors of two modules is multiplication by a scalar.  Maps of
modules and wedging with no vectors change no scalar.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra

namespace LanglandsStatement.RankedDet

variable {R : Type u} [CommRing R]

/-- Maps of top exterior powers of zero modules keep the scalar of a product. -/
theorem zeroEquiv_map {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv R M' (exteriorPower.map 0 f x) = exteriorPower.zeroEquiv R M x := by
  have h : (exteriorPower.zeroEquiv R M').toLinearMap ∘ₗ exteriorPower.map 0 f =
      (exteriorPower.zeroEquiv R M).toLinearMap := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun a => ?_)
    simp [exteriorPower.zeroEquiv]
  exact LinearMap.congr_fun h x

/-- The scalar of a map between empty products. -/
def value (M M' : Type u) [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] :
    (⋀[R]^0 M →ₗ[R] ⋀[R]^0 M') →ₗ[R] R where
  toFun f := exteriorPower.zeroEquiv R M' (f ((exteriorPower.zeroEquiv R M).symm 1))
  map_add' f g := by simp
  map_smul' c f := by simp

/-- Such a map multiplies by its scalar. -/
theorem zeroEquiv_apply {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (f : ⋀[R]^0 M →ₗ[R] ⋀[R]^0 M') (z : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv R M' (f z) = value M M' f * exteriorPower.zeroEquiv R M z := by
  obtain ⟨c, rfl⟩ := (exteriorPower.zeroEquiv R M).symm.surjective z
  rw [show (exteriorPower.zeroEquiv R M).symm c = c • (exteriorPower.zeroEquiv R M).symm 1 by
    rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  rfl

/-- A map with images of two products equal, through the scalars. -/
theorem apply_map_eq_iff {M M' P P' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (f : ⋀[R]^0 M →ₗ[R] ⋀[R]^0 M') (g : P →ₗ[R] M) (g' : P' →ₗ[R] M') (x : ⋀[R]^0 P)
    (y : ⋀[R]^0 P') :
    f (exteriorPower.map 0 g x) = exteriorPower.map 0 g' y ↔
      exteriorPower.zeroEquiv R P' y = value M M' f * exteriorPower.zeroEquiv R P x := by
  rw [← (exteriorPower.zeroEquiv R M').injective.eq_iff, zeroEquiv_apply, zeroEquiv_map,
    zeroEquiv_map, eq_comm]

/-- Wedging with no vectors changes no scalar. -/
theorem zeroEquiv_wedgeRight {M : Type u} [AddCommGroup M] [Module R M] (w : Fin 0 → M)
    (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv R M (wedgeRight 0 w x) = exteriorPower.zeroEquiv R M x := by
  refine congrArg _ (Subtype.ext ?_)
  change (x : ExteriorAlgebra R M) * exteriorPower.ιMulti R 0 w = x
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp

section Change

variable {R' : Type u} [CommRing R'] {σ : R →+* R'} {N₀ N₁ N₀' N₁' : Type u} [AddCommGroup N₀]
  [Module R N₀] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₀'] [Module R' N₀']
    [AddCommGroup N₁']
  [Module R' N₁']

/-- The semilinear map of empty products is the map of scalars. -/
theorem zeroEquiv_semilinearMap {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R' M'] (f : M →ₛₗ[σ] M') (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv R' M' (semilinearMap σ 0 f x) =
      σ (exteriorPower.zeroEquiv R M x) := by
  induction (exteriorPower.ιMulti_span R 0 M).ge (Submodule.mem_top (x := x)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti]
    simp [exteriorPower.zeroEquiv]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [map_smulₛₗ, hx]

/-- The semilinear maps of empty products keep a ratio. -/
theorem zeroEquiv_push (f₀ : N₀ →ₛₗ[σ] N₀') (f₁ : N₁ →ₛₗ[σ] N₁') {c : R} {x : ⋀[R]^0 N₀}
    {y : ⋀[R]^0 N₁}
    (h : exteriorPower.zeroEquiv R N₁ y = c * exteriorPower.zeroEquiv R N₀ x) :
    exteriorPower.zeroEquiv R' N₁' (semilinearMap σ 0 f₁ y) =
      σ c * exteriorPower.zeroEquiv R' N₀' (semilinearMap σ 0 f₀ x) :=
  (zeroEquiv_semilinearMap f₁ y).trans ((congrArg σ h).trans ((map_mul σ _ _).trans
    (congrArg (σ c * ·) (zeroEquiv_semilinearMap f₀ x).symm)))

/-- A unit product is kept. -/
theorem zeroEquiv_push_one (f₀ : N₀ →ₛₗ[σ] N₀') {x : ⋀[R]^0 N₀}
    (h : exteriorPower.zeroEquiv R N₀ x = 1) :
    exteriorPower.zeroEquiv R' N₀' (semilinearMap σ 0 f₀ x) = 1 := by
  rw [zeroEquiv_semilinearMap, h, map_one]

/-- A unit product and one in a given ratio to it. -/
theorem exists_unit_pair (c : R) : ∃ (x : ⋀[R]^0 N₀) (y : ⋀[R]^0 N₁),
    exteriorPower.zeroEquiv R N₀ x = 1 ∧
      exteriorPower.zeroEquiv R N₁ y = c * exteriorPower.zeroEquiv R N₀ x :=
  ⟨(exteriorPower.zeroEquiv R N₀).symm 1, (exteriorPower.zeroEquiv R N₁).symm c,
    LinearEquiv.apply_symm_apply _ _, (LinearEquiv.apply_symm_apply _ _).trans
      ((mul_one c).symm.trans (congrArg (c * ·) (LinearEquiv.apply_symm_apply _ _).symm))⟩

/-- A unit product sent to a unit product leaves the ratio. -/
theorem eq_of_ratio {a b : R'} {x y : R'} (hx : x = 1) (h : y = a * x) (h' : y = b * x) :
    a = b := by
  subst hx
  simpa using h.symm.trans h'

end Change

end LanglandsStatement.RankedDet

end
