/-
Antipodes of quasi-bialgebras over the ground ring, seen as constant structures on formal series.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Hadic.QuasiAntipodeConst

/-!
# Quasi-bialgebras over the ground ring as constant structures on formal series

A quasi-bialgebra `Q` on a `k`-algebra `U` (`Hopf.QuasiBialgebra`) has its coproduct in the
tensor square `U ⊗ U` and its associator in `(U ⊗ U) ⊗ U`.  The algebra maps
`Hadic.FormalSeries.pairToPower` and `Hadic.FormalSeries.tripleToPower` carry them to the tensor
powers `U^{⊗ 2}` and `U^{⊗ 3}` indexed by `Fin 2` and `Fin 3`, and the structure, applied to the
coefficients of series, is a structure on `U[[h]]` without `h`.

* `Hadic.FormalSeries.mulLegsPlain_pairToPower`, `mulLegsPlain_tripleToPower`: the leg
  multiplications on the tensor powers are the maps `Hopf.mulInsertTwo`, `Hopf.mulInsertThree`.
* `Hadic.FormalSeries.isQuasiAntipode_const_iff_isAntipode`: the coefficientwise map of `S₀` with
  the constant series `α₀`, `β₀` is an antipode of this structure on `U[[h]]` exactly when
  `(S₀, α₀, β₀)` is an antipode of `Q` and `S₀` is bijective.
* `Hadic.FormalSeries.exists_isQuasiAntipode_const_iff_isQuasiHopf`: such an antipode exists
  exactly when `Q` is a quasi-Hopf algebra.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic.FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- Elements in two different places of a tensor power commute. -/
theorem single_commute_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : U) :
    Commute (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => U) i a)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => U) j b) :=
  Commute.tprod ((show ∀ ⦃i j : Fin n⦄, i ≠ j → ∀ x y : U,
      Commute (Pi.mulSingle (M := fun _ : Fin n => U) i x)
        (Pi.mulSingle (M := fun _ : Fin n => U) j y) from Pi.mulSingle_commute) hij a b)

variable (k U)

/-- The algebra map from the tensor square `U ⊗ U` to the tensor power `U^{⊗ 2}` indexed by
`Fin 2`: the tensor `a ⊗ b` goes to `a ⊗ b`, the product of `a` in the first place and `b` in
the second. -/
noncomputable def pairToPower : U ⊗[k] U →ₐ[k] ⨂[k] (_ : Fin 2), U :=
  Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1)
    fun a b => single_commute_single (by decide) a b

/-- The images of the tensors `a ⊗ b` in the first two places of the third tensor power commute
with the elements in the third place. -/
theorem lift_single_commute_single (z : U ⊗[k] U) (c : U) :
    Commute
      (Algebra.TensorProduct.lift
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1)
        (fun a b => single_commute_single (by decide) a b) z)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2 c) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul]
    exact (single_commute_single (by decide) a c).mul_left
      (single_commute_single (by decide) b c)
  | add x y hx hy => rw [map_add]; exact hx.add_left hy

/-- The algebra map from `(U ⊗ U) ⊗ U` to the tensor power `U^{⊗ 3}` indexed by `Fin 3`: the
tensor `(a ⊗ b) ⊗ c` goes to `a ⊗ b ⊗ c`, the product of `a`, `b` and `c` in the three
places. -/
noncomputable def tripleToPower : (U ⊗[k] U) ⊗[k] U →ₐ[k] ⨂[k] (_ : Fin 3), U :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1)
      fun a b => single_commute_single (by decide) a b)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2)
    (lift_single_commute_single k U)

variable {k U}

/-- The map `pairToPower` sends `a ⊗ b` to the pure tensor `a ⊗ b`. -/
theorem pairToPower_tmul (a b : U) :
    pairToPower k U (a ⊗ₜ[k] b) = PiTensorProduct.tprod k ![a, b] := by
  rw [pairToPower, Algebra.TensorProduct.lift_tmul, single_mul_single_two]

/-- The map `tripleToPower` sends `(a ⊗ b) ⊗ c` to the pure tensor `a ⊗ b ⊗ c`. -/
theorem tripleToPower_tmul (a b c : U) :
    tripleToPower k U ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = PiTensorProduct.tprod k ![a, b, c] := by
  rw [tripleToPower, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, mul_assoc,
    single_mul_single_three]

/-- On the image of the tensor square, the leg multiplication `a ⊗ b ↦ f(a) x g(b)` is the map
`Hopf.mulInsertTwo`. -/
theorem mulLegsPlain_pairToPower (f : U →ₗ[k] U) (x : U) (g : U →ₗ[k] U) (z : U ⊗[k] U) :
    mulLegsPlain k ![LinearMap.mulRight k x ∘ₗ f, g] (pairToPower k U z) =
      Hopf.mulInsertTwo f x g z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b =>
    rw [pairToPower_tmul, mulLegsPlain_tprod_two, Hopf.mulInsertTwo_tmul]
    rfl
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add]

/-- On the image of `(U ⊗ U) ⊗ U`, the leg multiplication `a ⊗ b ⊗ c ↦ f(a) x g(b) y h(c)` is
the map `Hopf.mulInsertThree`. -/
theorem mulLegsPlain_tripleToPower (f : U →ₗ[k] U) (x : U) (g : U →ₗ[k] U) (y : U)
    (h : U →ₗ[k] U) (t : (U ⊗[k] U) ⊗[k] U) :
    mulLegsPlain k ![LinearMap.mulRight k x ∘ₗ f, LinearMap.mulRight k y ∘ₗ g, h]
        (tripleToPower k U t) =
      Hopf.mulInsertThree f x g y h t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul z c =>
    induction z using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
    | tmul a b =>
      rw [tripleToPower_tmul, mulLegsPlain_tprod_three, Hopf.mulInsertThree_tmul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]
    | add z w hz hw => rw [TensorProduct.add_tmul, map_add, map_add, hz, hw, map_add]
  | add t s ht hs => rw [map_add, map_add, ht, hs, map_add]

/-- **Quasi-bialgebras over the ground ring.**  Let `Q` be a quasi-bialgebra on the
`k`-algebra `U`, with its coproduct and associator carried to the tensor powers indexed by
`Fin 2` and `Fin 3` and applied to the coefficients of series.  The coefficientwise map of a
`k`-linear map `S₀` of `U` with the constant series `α₀`, `β₀` is an antipode of this structure
on `U[[h]]` if and only if `(S₀, α₀, β₀)` is an antipode of `Q` and `S₀` is bijective. -/
theorem isQuasiAntipode_const_iff_isAntipode (Q : Hopf.QuasiBialgebra k U) (S₀ : U →ₗ[k] U)
    (α₀ β₀ : U) :
    IsQuasiAntipode k (PowerSeries.map ((pairToPower k U).comp Q.comul).toRingHom)
        (PowerSeries.map Q.counit.toRingHom) (C (tripleToPower k U Q.associator))
        (mapLinear S₀) (const α₀) (const β₀) ↔
      Q.IsAntipode S₀ α₀ β₀ ∧ Function.Bijective S₀ := by
  have h2 : ∀ z : U ⊗[k] U, mulLegsPlain k ![LinearMap.mulRight k β₀, S₀] (pairToPower k U z) =
      Hopf.mulInsertTwo LinearMap.id β₀ S₀ z := mulLegsPlain_pairToPower LinearMap.id β₀ S₀
  have h3 : ∀ t : (U ⊗[k] U) ⊗[k] U,
      mulLegsPlain k ![LinearMap.mulRight k β₀, LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id]
        (tripleToPower k U t) = Hopf.mulInsertThree LinearMap.id β₀ S₀ α₀ LinearMap.id t :=
    mulLegsPlain_tripleToPower LinearMap.id β₀ S₀ α₀ LinearMap.id
  have h3' : ∀ t : (U ⊗[k] U) ⊗[k] U,
      mulLegsPlain k ![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.mulRight k β₀, S₀]
        (tripleToPower k U t) = Hopf.mulInsertThree S₀ α₀ LinearMap.id β₀ S₀ t :=
    mulLegsPlain_tripleToPower S₀ α₀ LinearMap.id β₀ S₀
  have hinv : tripleToPower k U Q.associator * tripleToPower k U (Q.associator⁻¹ : Units _) = 1 ∧
      tripleToPower k U (Q.associator⁻¹ : Units _) * tripleToPower k U Q.associator = 1 :=
    ⟨by rw [← map_mul, Units.mul_inv, map_one], by rw [← map_mul, Units.inv_mul, map_one]⟩
  rw [isQuasiAntipode_const_iff]
  simp only [AlgHom.comp_apply, mulLegsPlain_pairToPower, h2, h3]
  constructor
  · rintro ⟨h1, hm, hb, hl, hr, hΦ, Ψ₀, -, hΨΦ, hΨ⟩
    rw [left_inv_eq_right_inv hΨΦ hinv.1, h3'] at hΨ
    exact ⟨⟨h1, hm, hl, hr, hΦ, hΨ⟩, hb⟩
  · rintro ⟨⟨h1, hm, hl, hr, hΦ, hΨ⟩, hb⟩
    exact ⟨h1, hm, hb, hl, hr, hΦ, _, hinv.1, hinv.2, (h3' _).trans hΨ⟩

/-- A quasi-bialgebra `Q` over `k` is a quasi-Hopf algebra if and only if its structure on
`U[[h]]` has an antipode that is the coefficientwise map of a `k`-linear map of `U` with two
constant series. -/
theorem exists_isQuasiAntipode_const_iff_isQuasiHopf (Q : Hopf.QuasiBialgebra k U) :
    (∃ (S₀ : U →ₗ[k] U) (α₀ β₀ : U),
      IsQuasiAntipode k (PowerSeries.map ((pairToPower k U).comp Q.comul).toRingHom)
        (PowerSeries.map Q.counit.toRingHom) (C (tripleToPower k U Q.associator))
        (mapLinear S₀) (const α₀) (const β₀)) ↔ Q.IsQuasiHopf := by
  simp only [isQuasiAntipode_const_iff_isAntipode]
  rfl

end Hadic.FormalSeries
