import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# The plane as a Drinfeld–Yetter module over the affine Lie algebra

The two-dimensional module of the affine Lie algebra, with basis `x`, `y` and bracket `[x, y] = y`,
on which `x` and `y` act by the matrix units `E₁₁` and `E₁₂`, is a Drinfeld–Yetter module for the
cobracket `δ y = x ⊗ y - y ⊗ x`. Its operator `Ω` is the identity minus the flip, so the operators
`Ω₁₂` and `Ω₂₃` of its third tensor power do not commute.
-/

open TensorProduct AffineDerivationExample AffineDerivationExample.AffineLie

namespace Published.LieBialgebra

/-- The plane, with the action of `x` and `y` by the matrix units `E₁₁` and `E₁₂`. -/
def AffinePlane : Type :=
  ℚ × ℚ

namespace AffinePlane

instance : AddCommGroup AffinePlane :=
  inferInstanceAs (AddCommGroup (ℚ × ℚ))

instance : Module ℚ AffinePlane :=
  inferInstanceAs (Module ℚ (ℚ × ℚ))

/-- The first basis vector. -/
def e₁ : AffinePlane :=
  ((1, 0) : ℚ × ℚ)

/-- The second basis vector. -/
def e₂ : AffinePlane :=
  ((0, 1) : ℚ × ℚ)

/-- The first coordinate. -/
def coordOne : AffinePlane →ₗ[ℚ] ℚ :=
  LinearMap.fst ℚ ℚ ℚ

/-- The second coordinate. -/
def coordTwo : AffinePlane →ₗ[ℚ] ℚ :=
  LinearMap.snd ℚ ℚ ℚ

@[simp] theorem coordOne_e₁ : coordOne e₁ = 1 := rfl

@[simp] theorem coordOne_e₂ : coordOne e₂ = 0 := rfl

@[simp] theorem coordTwo_e₁ : coordTwo e₁ = 0 := rfl

@[simp] theorem coordTwo_e₂ : coordTwo e₂ = 1 := rfl

theorem eq_smul_add_smul (v : AffinePlane) : v = coordOne v • e₁ + coordTwo v • e₂ :=
  Prod.ext (by change (v : ℚ × ℚ).1 = (v : ℚ × ℚ).1 * 1 + (v : ℚ × ℚ).2 * 0; ring)
    (by change (v : ℚ × ℚ).2 = (v : ℚ × ℚ).1 * 0 + (v : ℚ × ℚ).2 * 1; ring)

instance : LieRingModule AffineLie AffinePlane where
  bracket a v := (a.fst * coordOne v + a.snd * coordTwo v) • e₁
  add_lie a b v := by
    rw [fst_add, snd_add, ← add_smul]
    congr 1
    ring
  lie_add a v w := by
    rw [map_add, map_add, ← add_smul]
    congr 1
    ring
  leibniz_lie a b v := by
    simp only [map_smul, coordOne_e₁, coordTwo_e₁, fst_lie, snd_lie, smul_eq_mul, ← add_smul]
    congr 1
    ring

theorem lie_def (a : AffineLie) (v : AffinePlane) :
    ⁅a, v⁆ = (a.fst * coordOne v + a.snd * coordTwo v) • e₁ :=
  rfl

instance : LieModule ℚ AffineLie AffinePlane where
  smul_lie t a v := by
    rw [lie_def, lie_def, fst_smul, snd_smul, smul_smul]
    congr 1
    ring
  lie_smul t a v := by
    rw [lie_def, lie_def, map_smul, map_smul, smul_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    ring

/-- The linear map `v ↦ v₂ x - v₁ y`. -/
def slant : AffinePlane →ₗ[ℚ] AffineLie :=
  coordTwo.smulRight x - coordOne.smulRight y

theorem slant_apply (v : AffinePlane) : slant v = coordTwo v • x - coordOne v • y :=
  rfl

theorem slant_e₁ : slant e₁ = -y := by
  simp [slant_apply]

theorem slant_e₂ : slant e₂ = x := by
  simp [slant_apply]

theorem lie_slant (a : AffineLie) (v : AffinePlane) :
    ⁅a, slant v⁆ = -((a.fst * coordOne v + a.snd * coordTwo v) • y) :=
  AffineLie.ext (by simp) (by simp [slant_apply]; ring)

/-- The plane is a Drinfeld–Yetter module with the coaction `v ↦ (v₂ x - v₁ y) ⊗ e₂`. -/
noncomputable def dy : DrinfeldYetterModule standard AffinePlane where
  coaction := (TensorProduct.mk ℚ AffineLie AffinePlane).flip e₂ ∘ₗ slant
  comodule := LinearMap.ext fun v => by
    have h : standard.cobracket (slant v) = x ⊗ₜ slant v - slant v ⊗ₜ x := by
      have h₁ : (slant v).snd = -coordOne v := by simp [slant_apply]
      rw [standard_cobracket_apply, h₁, slant_apply, wedge, tmul_sub, sub_tmul, tmul_smul,
        tmul_smul, ← smul_tmul', ← smul_tmul']
      module
    simp [slant_e₂, h, sub_tmul]
  coaction_lie a v := by
    have h : (actionMap ℚ AffineLie AffinePlane).lTensor AffineLie
        (TensorProduct.assoc ℚ AffineLie AffineLie AffinePlane (standard.cobracket a ⊗ₜ v)) =
          slant v ⊗ₜ (a.snd • e₁) := by
      have h₁ : ⁅x, v⁆ = coordOne v • e₁ := by simp [lie_def]
      have h₂ : ⁅y, v⁆ = coordTwo v • e₁ := by simp [lie_def]
      have h₃ : (actionMap ℚ AffineLie AffinePlane).lTensor AffineLie
          (TensorProduct.assoc ℚ AffineLie AffineLie AffinePlane (wedge ⊗ₜ v)) =
            slant v ⊗ₜ e₁ := by
        simp [wedge, sub_tmul, actionMap, h₁, h₂, slant_apply, smul_tmul']
      rw [standard_cobracket_apply, ← smul_tmul', map_smul, map_smul, h₃, tmul_smul]
    have h₄ : ⁅a, e₂⁆ = a.snd • e₁ := by simp [lie_def]
    rw [h]
    simp [TensorProduct.LieModule.lie_tmul_right, lie_slant, h₄, lie_def a v, slant_e₁, neg_tmul,
      smul_tmul']

/-- The operator `Ω` of the tensor square is the identity minus the flip. -/
theorem casimir_dy (v w : AffinePlane) : dy.casimir dy (v ⊗ₜ w) = v ⊗ₜ w - w ⊗ₜ v := by
  have h : dy.casimir dy (v ⊗ₜ w) = e₂ ⊗ₜ ⁅slant v, w⁆ + ⁅slant w, v⁆ ⊗ₜ e₂ := by
    simp [DrinfeldYetterModule.casimir, dy, actionMap]
  rw [h, lie_def, lie_def]
  conv_rhs => rw [eq_smul_add_smul v, eq_smul_add_smul w]
  simp only [slant_apply, fst_sub, snd_sub, fst_smul, snd_smul, fst_x, snd_x, fst_y, snd_y,
    add_tmul, tmul_add, ← smul_tmul', tmul_smul]
  module

end AffinePlane

end Published.LieBialgebra
