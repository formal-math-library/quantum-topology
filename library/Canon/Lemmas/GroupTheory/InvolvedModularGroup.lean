/-
Finite quotients of subgroups of finite index of the modular group.
-/
import Canon.Lemmas.GroupTheory.Involved
import Canon.Lemmas.GroupTheory.ModularGroupPresentation
import Mathlib.Data.ZMod.Basic

/-!
# Groups involved in `SL(2, ℤ)`

For two elements `p`, `r` of a finite group `T` the permutations `y (t, j, k) = (t, j, k + 1)` and
`x (t, 0, k) = (w k * t, 1, k)`, `x (t, 1, k) = ((w k)⁻¹ * t, 0, k)` of `T × Fin 2 × ZMod 3`,
with `w = (1, p, r)`, have `x ^ 2 = y ^ 3 = 1`.  They give an action of `SL(2, ℤ)` in which the
stabiliser of the fibre `(0, 1)` contains elements that act there as `p` and as `r`.

## Main result

* `Matrix.SpecialLinearGroup.exists_finiteIndex_surjective`: a group with two generators is a
  quotient of a subgroup of finite index that contains `-1`, by a map killing `-1`.
-/

open Matrix MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {T : Type*} [Group T]

/-- The multipliers `1, p, r`. -/
def fibreMultiplier (p r : T) (k : ZMod 3) : T :=
  if k = 0 then 1 else if k = 1 then p else r

/-- The involution exchanging the two sheets, twisted by multipliers. -/
def sheetSwap (w : ZMod 3 → T) : Equiv.Perm (T × Fin 2 × ZMod 3) where
  toFun z := if z.2.1 = 0 then (w z.2.2 * z.1, 1, z.2.2) else ((w z.2.2)⁻¹ * z.1, 0, z.2.2)
  invFun z := if z.2.1 = 0 then (w z.2.2 * z.1, 1, z.2.2) else ((w z.2.2)⁻¹ * z.1, 0, z.2.2)
  left_inv := by
    rintro ⟨t, j, k⟩
    fin_cases j <;> simp
  right_inv := by
    rintro ⟨t, j, k⟩
    fin_cases j <;> simp

/-- The cyclic shift of the fibres. -/
def fibreShift (T : Type*) : Equiv.Perm (T × Fin 2 × ZMod 3) :=
  Equiv.prodCongr (Equiv.refl T) (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.addRight 1))

omit [Group T] in
/-- The shift applied to a point. -/
theorem fibreShift_apply (t : T) (j : Fin 2) (k : ZMod 3) :
    fibreShift T (t, j, k) = (t, j, k + 1) := rfl

/-- The swap on the first sheet. -/
theorem sheetSwap_zero (w : ZMod 3 → T) (t : T) (k : ZMod 3) :
    sheetSwap w (t, 0, k) = (w k * t, 1, k) := rfl

/-- The swap on the second sheet. -/
theorem sheetSwap_one (w : ZMod 3 → T) (t : T) (k : ZMod 3) :
    sheetSwap w (t, 1, k) = ((w k)⁻¹ * t, 0, k) := rfl

/-- The stabiliser of a fibre, acting there by left multiplication. -/
def fibreStabilizer (T : Type*) [Group T] : Subgroup (Equiv.Perm (T × Fin 2 × ZMod 3)) where
  carrier := {e | ∃ u : T, ∀ t : T, e (t, 0, 1) = (u * t, 0, 1)}
  one_mem' := ⟨1, fun t => by simp⟩
  mul_mem' := by
    rintro e e' ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u * u', fun t => by rw [Equiv.Perm.mul_apply, hu', hu, mul_assoc]⟩
  inv_mem' := by
    rintro e ⟨u, hu⟩
    refine ⟨u⁻¹, fun t => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hu, mul_inv_cancel_left]

/-- The multiplier of a member of the stabiliser. -/
def fibreValue (T : Type*) [Group T] : fibreStabilizer T →* T :=
  MonoidHom.mk' (fun e => ((e : Equiv.Perm (T × Fin 2 × ZMod 3)) (1, 0, 1)).1) fun e e' => by
    obtain ⟨u, hu⟩ := e.2
    obtain ⟨u', hu'⟩ := e'.2
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hu', hu, mul_one]

/-- The value at an element acting by `u` is `u`. -/
theorem fibreValue_eq {e : Equiv.Perm (T × Fin 2 × ZMod 3)} {u : T}
    (hu : ∀ t : T, e (t, 0, 1) = (u * t, 0, 1)) :
    fibreValue T ⟨e, u, hu⟩ = u := by
  change (e (1, 0, 1)).1 = u
  rw [hu, mul_one]

/-- **A finite group with two generators is a quotient of a subgroup of finite index of
`SL(2, ℤ)` containing `-1`, by a homomorphism that kills `-1`.** -/
theorem exists_finiteIndex_surjective [Finite T] {p r : T} (hgen : Subgroup.closure {p, r} = ⊤) :
    ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ ∃ (hm : (-1 : SL(2, ℤ)) ∈ H) (f : H →* T),
      Function.Surjective f ∧ f ⟨-1, hm⟩ = 1 := by
  set x := sheetSwap (fibreMultiplier p r) with hx
  set y := fibreShift T with hy
  have hxx : x * x = 1 := Equiv.ext fun z => x.left_inv z
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
  have hyyy : y * y * y = 1 := Equiv.ext fun ⟨t, j, k⟩ => by
    simp [hy, fibreShift_apply, add_assoc, show (1 + (1 + 1) : ZMod 3) = 0 from rfl]
  set A := y⁻¹ * x with hA
  set B := x⁻¹ * (y * y) with hB
  have hAB : A * B = y := by rw [hA, hB]; group
  have hABA : A * B * A = x := by rw [hAB, hA]; group
  have hBAB : B * A * B = x := by
    rw [mul_assoc, hAB, hB, mul_assoc, hyyy, mul_one, hxi]
  have hsix : (A * B) ^ 6 = 1 := by
    rw [hAB, show y ^ 6 = (y * y * y) * (y * y * y) by simp only [pow_succ, pow_zero, one_mul, mul_assoc],
    hyyy, mul_one]
  let a : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let b : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩
  let φ : FreeGroup (Fin 2) →* SL(2, ℤ) := FreeGroup.lift ![a, b]
  have h₀ : ((φ (FreeGroup.of 0) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    simp [φ, a]
  have h₁ : ((φ (FreeGroup.of 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
    simp [φ, b]
  have hsurj := surjective_of_transvections h₀ h₁
  have hker : φ.ker ≤ (FreeGroup.lift ![A, B]).ker := by
    rw [ker_eq_normalClosure_of_transvections h₀ h₁]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, hABA, hBAB, mul_inv_cancel]
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simpa only [map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hsix
  let ρ : SL(2, ℤ) →* Equiv.Perm (T × Fin 2 × ZMod 3) :=
    φ.liftOfSurjective hsurj ⟨_, hker⟩
  have hρ : ∀ z, ρ (φ z) = FreeGroup.lift ![A, B] z := fun z =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
  let X := FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * FreeGroup.of 0
  let Y := FreeGroup.of (0 : Fin 2) * FreeGroup.of 1
  have hX : FreeGroup.lift ![A, B] X = x := by
    simp only [X, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      hABA]
  have hY : FreeGroup.lift ![A, B] Y = y := by
    simp only [Y, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      hAB]
  have hneg : φ (X * X) = -1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, h₀, h₁, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hρneg : ρ (-1) = 1 := by rw [← hneg, hρ, map_mul, hX, hxx]
  have hyi : y⁻¹ = y * y := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hyyy])
  have hp : ∀ t : T, (x * y * x * y⁻¹) (t, 0, 1) = (p⁻¹ * t, 0, 1) := fun t => by
    rw [hyi]
    simp [hy, hx, fibreShift_apply, sheetSwap_zero, sheetSwap_one, fibreMultiplier,
      show (1 + 1 + 1 : ZMod 3) = 0 from rfl]
  have hr : ∀ t : T, (y⁻¹ * x * (y * y) * x * y⁻¹) (t, 0, 1) = (r⁻¹ * t, 0, 1) := fun t => by
    rw [hyi]
    simp [hy, hx, fibreShift_apply, sheetSwap_zero, sheetSwap_one, fibreMultiplier,
      show (1 + 1 : ZMod 3) = 2 from rfl,
      show (2 + 1 : ZMod 3) = 0 from rfl, show (2 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 1 by decide]
  let S : Subgroup T :=
    ((fibreValue T).comp (ρ.subgroupComap (fibreStabilizer T))).range
  have hmem : ∀ (z : FreeGroup (Fin 2)) (u : T),
      (∀ t : T, FreeGroup.lift ![A, B] z (t, 0, 1) = (u * t, 0, 1)) → u ∈ S := by
    intro z u hu
    have hu' : ∀ t : T, ρ (φ z) (t, 0, 1) = (u * t, 0, 1) := by rwa [hρ]
    exact ⟨⟨φ z, u, hu'⟩, fibreValue_eq hu'⟩
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨inv_mem_iff.1 (hmem (X * Y * X * Y⁻¹) _ ?_),
      inv_mem_iff.1 (hmem (Y⁻¹ * X * (Y * Y) * X * Y⁻¹) _ ?_)⟩
    · simpa only [map_mul, map_inv, hX, hY] using hp
    · simpa only [map_mul, map_inv, hX, hY] using hr
  obtain ⟨f, hfin, hf, hfval⟩ := Group.IsInvolved.exists_of_finite_image ρ (fibreStabilizer T)
    (fibreValue T) fun u => by
      obtain ⟨⟨z, hz⟩, h⟩ := (hS ▸ Subgroup.mem_top u : u ∈ S)
      exact ⟨z, hz, h⟩
  have hm : ρ (-1) ∈ fibreStabilizer T := by rw [hρneg]; exact one_mem _
  refine ⟨_, hfin, hm, f, hf, ?_⟩
  rw [hfval _ hm, show (⟨ρ (-1), hm⟩ : fibreStabilizer T) = 1 from Subtype.ext hρneg, map_one]

end Matrix.SpecialLinearGroup
