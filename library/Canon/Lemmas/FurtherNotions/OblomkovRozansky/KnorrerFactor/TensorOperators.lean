import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Odd operators on tensor products

An odd operator acts on a tensor product through the left factor, or through the right one with the
parity `σ` of the left one.  The two anticommute.
-/

open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

variable {R V V' : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {σ : Module.End R V} {σ' : Module.End R V'}

/-- An odd operator `f` on the left factor anticommutes with `σ ⊗ g`. -/
theorem rTensor_mul_map {f : Module.End R V} (h : σ * f = -(f * σ)) (g : Module.End R V') :
    f.rTensor V' * TensorProduct.map σ g = -(TensorProduct.map σ g * f.rTensor V') :=
  TensorProduct.ext' fun v w => by
    have e : σ (f v) = -f (σ v) := LinearMap.congr_fun h v
    simp [e, TensorProduct.neg_tmul]

/-- If the square of an operator on the left factor is a scalar, the square of its action on the
product is the same scalar. -/
theorem rTensor_mul_self {f : Module.End R V} {c : R} (hf : f * f = c • 1) :
    f.rTensor V' * f.rTensor V' = c • 1 :=
  TensorProduct.ext' fun v w => by
    have e : f (f v) = c • v := LinearMap.congr_fun hf v
    simp [e, TensorProduct.smul_tmul']

/-- An odd operator on the left factor anticommutes with the parity `σ ⊗ σ'` of the product. -/
theorem map_mul_rTensor_neg {f : Module.End R V} (h : σ * f = -(f * σ)) :
    TensorProduct.map σ σ' * f.rTensor V' = -(f.rTensor V' * TensorProduct.map σ σ') :=
  TensorProduct.ext' fun v w => by
    have e : σ (f v) = -f (σ v) := LinearMap.congr_fun h v
    simp [e, TensorProduct.neg_tmul]

/-- If `ρ` turns `f` into `f'`, then `ρ ⊗ g` turns the action of `f` on the product into that of
`f'`. -/
theorem map_mul_rTensor {f f' ρ : Module.End R V} (h : ρ * f = f' * ρ) (g : Module.End R V') :
    TensorProduct.map ρ g * f.rTensor V' = f'.rTensor V' * TensorProduct.map ρ g :=
  TensorProduct.ext' fun v w => by
    have e : ρ (f v) = f' (ρ v) := LinearMap.congr_fun h v
    simp [e]

/-- If the square of `g` is a scalar, the square of `σ ⊗ g` is the same scalar. -/
theorem map_mul_self {g : Module.End R V'} {c : R} (hσ : σ * σ = 1) (hg : g * g = c • 1) :
    TensorProduct.map σ g * TensorProduct.map σ g = c • 1 := by
  rw [← TensorProduct.map_mul, hσ, hg, TensorProduct.map_smul_right, TensorProduct.map_one]

/-- If `g` is an odd operator on the right factor, `σ ⊗ g` anticommutes with the parity `σ ⊗ σ'` of
the product. -/
theorem map_mul_map_neg {g : Module.End R V'} (h : σ' * g = -(g * σ')) :
    TensorProduct.map σ σ' * TensorProduct.map σ g =
      -(TensorProduct.map σ g * TensorProduct.map σ σ') :=
  TensorProduct.ext' fun v w => by
    have e : σ' (g w) = -g (σ' w) := LinearMap.congr_fun h w
    simp [e, TensorProduct.tmul_neg]

/-- If `ρ'` turns `g` into `g'` and `ρ` commutes with `σ`, then `ρ ⊗ ρ'` turns `σ ⊗ g` into
`σ ⊗ g'`. -/
theorem map_mul_map {g g' ρ' : Module.End R V'} {ρ : Module.End R V} (h : ρ' * g = g' * ρ')
    (hσ : ρ * σ = σ * ρ) : TensorProduct.map ρ ρ' * TensorProduct.map σ g =
      TensorProduct.map σ g' * TensorProduct.map ρ ρ' := by
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h, hσ]

/-- If `g` is the sum of `p` and `b`, then `f ⊗ 1 + σ ⊗ g` is the sum of `σ ⊗ p` and
`f ⊗ 1 + σ ⊗ b`. -/
theorem add_map_eq {g p b : Module.End R V'} (f : Module.End R V) (h : g = p + b) :
    f.rTensor V' + TensorProduct.map σ g =
      TensorProduct.map σ p + (f.rTensor V' + TensorProduct.map σ b) := by
  rw [h, TensorProduct.map_add_right, add_left_comm]

/-- If `f` is odd and `g` anticommutes with `b`, then `σ ⊗ g` anticommutes with `f ⊗ 1 + σ ⊗ b`. -/
theorem map_anticomm {f : Module.End R V} {g b : Module.End R V'} (hf : σ * f = -(f * σ))
    (hb : b * g = -(g * b)) :
    TensorProduct.map σ g * (f.rTensor V' + TensorProduct.map σ b) +
      (f.rTensor V' + TensorProduct.map σ b) * TensorProduct.map σ g = 0 := by
  rw [mul_add, add_mul, rTensor_mul_map hf, map_mul_map_neg hb]
  abel

/-- If `f` is the sum of `p` and `b`, then `σ ⊗ g + f ⊗ 1 + σ ⊗ g'` is the sum of `p ⊗ 1` and
`b ⊗ 1 + σ ⊗ (g + g')`. -/
theorem map_add_eq {f p b : Module.End R V} (g g' : Module.End R V') (h : f = p + b) :
    TensorProduct.map σ g + (f.rTensor V' + TensorProduct.map σ g') =
      p.rTensor V' + (b.rTensor V' + TensorProduct.map σ (g + g')) := by
  rw [h, LinearMap.rTensor_add, TensorProduct.map_add_right]
  abel

/-- If `p` is odd and anticommutes with `b`, then `p ⊗ 1` anticommutes with `b ⊗ 1 + σ ⊗ g`. -/
theorem rTensor_anticomm {p b : Module.End R V} {g : Module.End R V'} (hp : σ * p = -(p * σ))
    (hb : b * p = -(p * b)) :
    p.rTensor V' * (b.rTensor V' + TensorProduct.map σ g) +
      (b.rTensor V' + TensorProduct.map σ g) * p.rTensor V' = 0 := by
  rw [mul_add, add_mul, rTensor_mul_map hp, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, hb,
    LinearMap.rTensor_neg]
  abel

end FurtherNotions.OblomkovRozansky
