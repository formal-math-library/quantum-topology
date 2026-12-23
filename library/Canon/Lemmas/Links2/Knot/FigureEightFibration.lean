/-
The group of the figure-eight knot is an extension of the integers by a free group.
-/
import Canon.Lemmas.APolynomial.Examples
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The fibration of the figure-eight knot

The complement of the figure-eight knot fibres over the circle, and the fibre is a torus without a
point. Accordingly its group is the semidirect product of a free group on two generators and the
infinite cyclic group of the meridian `a`, which acts on the free group by the monodromy. Such a
group has no torsion.

## Main results

* `FigureEightPresentation.toFibration_injective`: the homomorphism to the semidirect product is
  injective.
* `FigureEightPresentation.eq_one_of_pow_eq_one`: the group of the figure-eight knot has no torsion.
-/

namespace FigureEightPresentation

open SemidirectProduct

/-- The monodromy: the automorphism `u ↦ v`, `v ↦ v u⁻¹ v²` of the free group on `u` and `v`. -/
def monodromy : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![.of 1, .of 1 * (.of 0)⁻¹ * .of 1 ^ 2])
    (FreeGroup.lift ![.of 0 ^ 2 * (.of 1)⁻¹ * .of 0, .of 0])
    (by ext i; fin_cases i <;> simp [sq, mul_assoc])
    (by ext i; fin_cases i <;> simp [sq, mul_assoc])

/-- The monodromy on the first generator. -/
theorem monodromy_of_zero : monodromy (.of 0) = .of 1 := by
  simp [monodromy]

/-- The monodromy on the second generator. -/
theorem monodromy_of_one : monodromy (.of 1) = .of 1 * (.of 0)⁻¹ * .of 1 ^ 2 := by
  simp [monodromy]

/-- The semidirect product of the free group and the integers, which act by the monodromy. -/
abbrev Fibration : Type :=
  FreeGroup (Fin 2) ⋊[zpowersHom (MulAut (FreeGroup (Fin 2))) monodromy] Multiplicative ℤ

/-- The generator of the integers acts on the free group by the monodromy. -/
theorem inr_mul_inl (x : FreeGroup (Fin 2)) :
    (inr (Multiplicative.ofAdd 1) * inl x : Fibration) =
      inl (monodromy x) * inr (Multiplicative.ofAdd 1) := by
  have h : (inl (zpowersHom (MulAut (FreeGroup (Fin 2))) monodromy (.ofAdd 1) x) : Fibration) = _ :=
    inl_aut _ _
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one] at h
  rw [h]
  simp

/-- The homomorphism from the group of the knot to the semidirect product: `a` goes to the generator
`t` of the integers and `b` to `v t`. -/
def toFibration : Grp →* Fibration :=
  lift (inr (.ofAdd 1)) (inl (.of 1) * inr (.ofAdd 1)) (by
    have h0 := inr_mul_inl (.of 0)
    have h1 := inr_mul_inl (.of 1)
    rw [monodromy_of_zero] at h0
    rw [monodromy_of_one] at h1
    simp only [map_mul, map_inv, map_pow] at h0 h1
    generalize (inr (.ofAdd 1) : Fibration) = t at *
    generalize (inl (.of 0) : Fibration) = u at *
    generalize (inl (.of 1) : Fibration) = v at *
    have hu : t⁻¹ * (v * t) = u := by rw [← h0, inv_mul_cancel_left]
    calc t⁻¹ * (v * t) * t * (v * t)⁻¹ * t * (v * t) = t⁻¹ * (v * t) * v⁻¹ * (t * v) * t := by group
      _ = u * v⁻¹ * (v * u⁻¹ * v ^ 2 * t) * t := by rw [hu, h1]
      _ = v * t * t⁻¹ * (v * t) * t := by rw [sq]; group)

/-- The homomorphism from the free group to the group of the knot: `u ↦ a⁻¹ b` and `v ↦ b a⁻¹`. -/
def ofFibre : FreeGroup (Fin 2) →* Grp :=
  FreeGroup.lift ![a⁻¹ * b, b * a⁻¹]

/-- In the group of the knot the monodromy is the conjugation by the meridian. -/
theorem ofFibre_monodromy (x : FreeGroup (Fin 2)) :
    ofFibre (monodromy x) = a * ofFibre x * a⁻¹ := by
  have h : ofFibre.comp monodromy.toMonoidHom = (MulAut.conj a).toMonoidHom.comp ofFibre := by
    ext i
    fin_cases i
    · change ofFibre (monodromy (.of 0)) = a * ofFibre (.of 0) * a⁻¹
      rw [monodromy_of_zero]
      simp [ofFibre]
    · change ofFibre (monodromy (.of 1)) = a * ofFibre (.of 1) * a⁻¹
      rw [monodromy_of_one]
      simp only [ofFibre, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc b * a⁻¹ * (a⁻¹ * b)⁻¹ * (b * a⁻¹) ^ 2 =
          b * a⁻¹ * b⁻¹ * a * (b * a⁻¹ * b * a) * a⁻¹ * a⁻¹ := by rw [sq]; group
        _ = a * (b * a⁻¹) * a⁻¹ := by rw [← rel]; group
  exact DFunLike.congr_fun h x

/-- The same for the powers of the meridian. -/
theorem ofFibre_monodromy_zpow (n : ℤ) (x : FreeGroup (Fin 2)) :
    ofFibre ((monodromy ^ n) x) = a ^ n * ofFibre x * (a ^ n)⁻¹ := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, ofFibre_monodromy]
    group
  | pred i ih =>
    have h := ofFibre_monodromy (monodromy⁻¹ x)
    rw [MulAut.apply_inv_self] at h
    rw [zpow_sub_one, MulAut.mul_apply, ih, h]
    group

/-- The homomorphism from the semidirect product to the group of the knot. -/
def ofFibration : Fibration →* Grp :=
  SemidirectProduct.lift ofFibre (zpowersHom Grp a) fun n =>
    MonoidHom.ext fun x => ofFibre_monodromy_zpow n.toAdd x

/-- The group of the knot embeds in the semidirect product. -/
theorem toFibration_injective : Function.Injective toFibration := by
  have h : ofFibration.comp toFibration = MonoidHom.id _ := by
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · change ofFibration (toFibration a) = a
      rw [toFibration, lift_a, ofFibration, lift_inr]
      simp
    · change ofFibration (toFibration b) = b
      rw [toFibration, lift_b, ofFibration, map_mul, lift_inl, lift_inr]
      simp [ofFibre]
  exact Function.LeftInverse.injective (g := ofFibration) fun x => DFunLike.congr_fun h x

/-- **The group of the figure-eight knot has no torsion.** -/
theorem eq_one_of_pow_eq_one {g : Grp} {n : ℕ} (hn : n ≠ 0) (h : g ^ n = 1) : g = 1 := by
  apply toFibration_injective
  have h1 : toFibration g ^ n = 1 := by rw [← map_pow, h, map_one]
  rw [map_one]
  generalize toFibration g = x at h1
  have hx : rightHom x = 1 := (pow_eq_one_iff_left hn).1 (by rw [← map_pow, h1, map_one])
  obtain ⟨w, rfl⟩ := range_inl_eq_ker_rightHom.ge (MonoidHom.mem_ker.2 hx)
  rw [← map_pow, ← map_one inl] at h1
  rw [(pow_eq_one_iff_left hn).1 (inl_injective h1), map_one]

end FigureEightPresentation
