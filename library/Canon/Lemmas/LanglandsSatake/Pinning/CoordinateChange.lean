import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates

/-!
# Changing one coordinate

If the derivative `∂h/∂x_l` of a function `h` is a unit, then `h` together with the coordinates
other than `x_l` is again a coordinate system.  Its derivations are `u⁻¹ ∂/∂x_l` for the place of
`h` and `∂/∂x_j - (∂h/∂x_j) u⁻¹ ∂/∂x_l` at the other places, `u` the derivative `∂h/∂x_l`.

## Main results

* `LanglandsSatake.exists_coordinateSystem_replace`: the new coordinate system.
-/

noncomputable section

open DerivedGeometry KaehlerDifferential

namespace LanglandsSatake

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The change of components of a differential when the `l`-th basis vector is replaced by one
with components `g`, the `l`-th of them the unit `v`. -/
private def componentChange (l : ι) (g : ι → A) (v : Aˣ) : (ι → A) ≃ₗ[A] (ι → A) where
  toFun r i := if i = l then ↑v⁻¹ * r l else r i - g i * ↑v⁻¹ * r l
  invFun s i := if i = l then ↑v * s l else s i + g i * s l
  map_add' r r' := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a r := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv r := by
    funext i
    by_cases h : i = l
    · subst h
      simp
    · simp only [h, if_false, if_true]
      ring
  right_inv s := by
    funext i
    by_cases h : i = l
    · subst h
      simp
    · simp only [h, if_false, if_true]
      linear_combination (-g i * s l) * v.inv_mul

/-- **Replacing one coordinate**: when the derivative of `h` along the `l`-th coordinate is a
unit, `h` may take the place of that coordinate. -/
theorem exists_coordinateSystem_replace (c : CoordinateSystem k A ι) (h : A) (l : ι)
    (hu : IsUnit (c.deriv l h)) :
    ∃ c' : CoordinateSystem k A ι,
      c'.coord l = h ∧ (∀ i, i ≠ l → c'.coord i = c.coord i) ∧
      c'.deriv l = (↑hu.unit⁻¹ : A) • c.deriv l ∧
      ∀ j, j ≠ l →
        c'.deriv j = c.deriv j - (c.deriv j h * ↑hu.unit⁻¹) • c.deriv l := by
  let T := componentChange l (fun i => c.deriv i h) hu.unit
  let b : Module.Basis ι A Ω[A⁄k] := Module.Basis.ofEquivFun (c.basis.equivFun.trans T)
  have hb : ∀ i, b i = D k A (if i = l then h else c.coord i) := fun i => by
    apply (c.basis.equivFun.trans T).injective
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    funext j
    simp only [LinearEquiv.trans_apply, Module.Basis.equivFun_apply]
    change _ = T (fun m => c.deriv m (if i = l then h else c.coord i)) j
    simp only [T, componentChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : i = l
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp
      · simp only [hj, if_false, if_true, Pi.single_apply]
        linear_combination (c.deriv j h) * hu.val_inv_mul
    · by_cases hj : j = l
      · subst hj
        simp [hi, Ne.symm hi]
      · simp [hi, hj, Pi.single_apply, Ne.symm hi]
  let c' : CoordinateSystem k A ι :=
    { coord := fun i => if i = l then h else c.coord i, basis := b, basis_apply := hb }
  have hval : ∀ i, c'.coord i = if i = l then h else c.coord i := fun _ => rfl
  refine ⟨c', if_pos rfl, fun i hi => if_neg hi, c'.derivation_ext fun i => ?_, fun j hj =>
    c'.derivation_ext fun i => ?_⟩
  · rw [c'.deriv_coord, hval]
    by_cases hi : i = l
    · subst hi
      simp only [if_true, Derivation.smul_apply, smul_eq_mul]
      exact hu.val_inv_mul.symm
    · simp [hi, Ne.symm hi]
  · rw [c'.deriv_coord, hval]
    by_cases hi : i = l
    · subst hi
      simp only [if_true, if_neg hj, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      linear_combination (c.deriv j h) * hu.val_inv_mul
    · simp [hi, Ne.symm hi]

end LanglandsSatake

end
