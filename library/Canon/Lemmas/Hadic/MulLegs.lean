/-
The contraction maps of the tensor powers of an algebra of formal series.
-/
import Canon.Hadic.QuasiAntipode
import Canon.Hadic.TensorSquare
import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.Hadic.FormalSeriesContraction
import Canon.Lemmas.Hadic.TensorLiftBijective

/-!
# The maps `Hadic.FormalSeries.mulLegs`

For an algebra `U` over a commutative ring `k` and `k⟦X⟧`-linear maps `f₁, …, fₙ` of `U[[h]]`,
the map `Hadic.FormalSeries.mulLegs k f : U^{⊗ n}[[h]] → U[[h]]` is `k⟦X⟧`-linear and sends the
constant series `a₁ ⊗ ⋯ ⊗ aₙ` to `f₁(a₁) ⋯ fₙ(aₙ)`.  This file gives its values: on constant
series (`toPowerSeries_mulLegs_const`, `mulLegs_const_tprod`), and on the products of series
placed in the factors, `a₁ b₂ ↦ f₁(a) f₂(b)` and `a₁ b₂ c₃ ↦ f₁(a) f₂(b) f₃(c)`
(`mulLegs_map_single_two`, `mulLegs_map_single_three`).  They rest on the fact that linear maps
out of an algebra of formal series into a separated module are determined by their values on
the constant series (`linearMap_ext_const`, in `Canon.Lemmas.Hadic.FormalSeriesContraction`).
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- On a constant series the map `mulLegs k f` is the map `mulLegsConst k f`. -/
theorem toPowerSeries_mulLegs_const {n : ℕ}
    (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (t : ⨂[k] (_ : Fin n), U) :
    toPowerSeries (mulLegs k f (const t)) = mulLegsConst k f t := by
  ext N
  change coeff N (PowerSeries.mk fun N => ∑ p ∈ Finset.antidiagonal N,
    coeff p.2 (mulLegsConst k f (coeff p.1 (C t : PowerSeries (⨂[k] (_ : Fin n), U))))) = _
  rw [coeff_mk, Finset.sum_eq_single (0, N)]
  · rw [coeff_zero_C]
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := by
      rintro rfl
      rw [Finset.mem_antidiagonal, zero_add] at hij
      exact hne (congrArg (Prod.mk 0) hij)
    rw [coeff_C, if_neg hi, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (zero_add N)) h

/-- The map `mulLegs k f` sends the constant series `a₁ ⊗ ⋯ ⊗ aₙ` to `f₁(a₁) ⋯ fₙ(aₙ)`. -/
theorem mulLegs_const_tprod {n : ℕ} (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (a : Fin n → U) :
    mulLegs k f (const (PiTensorProduct.tprod k a)) =
      (List.ofFn fun i => f i (const (a i))).prod := by
  apply toPowerSeries.injective
  rw [toPowerSeries_mulLegs_const, mulLegsConst, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply, map_list_prod,
    List.map_ofFn]
  rfl

/-- The map `mulLegs k (f₀, f₁)` sends the constant series `a ⊗ b` to `f₀(a) f₁(b)`. -/
theorem mulLegs_const_tprod_two (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (a b : U) :
    mulLegs k ![f₀, f₁] (const (PiTensorProduct.tprod k ![a, b])) =
      f₀ (const a) * f₁ (const b) := by
  rw [mulLegs_const_tprod]
  simp [List.ofFn_succ]

/-- The map `mulLegs k (f₀, f₁, f₂)` sends the constant series `a ⊗ b ⊗ c` to
`f₀(a) (f₁(b) f₂(c))`. -/
theorem mulLegs_const_tprod_three (f₀ f₁ f₂ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (a b c : U) :
    mulLegs k ![f₀, f₁, f₂] (const (PiTensorProduct.tprod k ![a, b, c])) =
      f₀ (const a) * (f₁ (const b) * f₂ (const c)) := by
  rw [mulLegs_const_tprod]
  simp [List.ofFn_succ]

/-- The map `mulLegs k (f₀, f₁)` sends the product `a₁ b₂` of a series `a` placed in the first
factor of the tensor square and a series `b` placed in the second to `f₀(a) f₁(b)`. -/
theorem mulLegs_map_single_two (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (a b : FormalSeries U) :
    mulLegs k ![f₀, f₁]
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0) a *
          map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1) b) =
      f₀ a * f₁ b := by
  have h1 : ∀ (a₀ : U) (b : FormalSeries U), mulLegs k ![f₀, f₁]
      (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0) (const a₀) *
        map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1) b) =
      f₀ (const a₀) * f₁ b := fun a₀ b => by
    have h : mulLegs k ![f₀, f₁] ∘ₗ LinearMap.mulLeft k⟦X⟧
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0) (const a₀)) ∘ₗ
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1)).toLinearMap =
        LinearMap.mulLeft k⟦X⟧ (f₀ (const a₀)) ∘ₗ f₁ :=
      linearMap_ext_const fun b₀ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_const,
          map_const, ← map_mul, single_mul_single_two, mulLegs_const_tprod_two]
    exact LinearMap.congr_fun h b
  have h : mulLegs k ![f₀, f₁] ∘ₗ LinearMap.mulRight k⟦X⟧
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1) b) ∘ₗ
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0)).toLinearMap =
      LinearMap.mulRight k⟦X⟧ (f₁ b) ∘ₗ f₀ :=
    linearMap_ext_const fun a₀ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulRight_apply, h1]
  exact LinearMap.congr_fun h a

/-- The map `mulLegs k (f₀, f₁, f₂)` sends the product `a₁ b₂ c₃` of three series placed in the
three factors of the third tensor power to `f₀(a) (f₁(b) f₂(c))`. -/
theorem mulLegs_map_single_three (f₀ f₁ f₂ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (a b c : FormalSeries U) :
    mulLegs k ![f₀, f₁, f₂]
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0) a *
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1) b *
            map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2) c)) =
      f₀ a * (f₁ b * f₂ c) := by
  have h1 : ∀ (a₀ b₀ : U) (c : FormalSeries U), mulLegs k ![f₀, f₁, f₂]
      (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0) (const a₀) *
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1) (const b₀) *
          map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2) c)) =
      f₀ (const a₀) * (f₁ (const b₀) * f₂ c) := fun a₀ b₀ c => by
    have h : mulLegs k ![f₀, f₁, f₂] ∘ₗ LinearMap.mulLeft k⟦X⟧
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0) (const a₀)) ∘ₗ
          LinearMap.mulLeft k⟦X⟧
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1) (const b₀)) ∘ₗ
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2)).toLinearMap =
        LinearMap.mulLeft k⟦X⟧ (f₀ (const a₀)) ∘ₗ LinearMap.mulLeft k⟦X⟧ (f₁ (const b₀)) ∘ₗ f₂ :=
      linearMap_ext_const fun c₀ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, map_const, map_const, map_const, ← map_mul, ← map_mul,
          single_mul_single_three, mulLegs_const_tprod_three]
    exact LinearMap.congr_fun h c
  have h2 : ∀ (a₀ : U) (b c : FormalSeries U), mulLegs k ![f₀, f₁, f₂]
      (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0) (const a₀) *
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1) b *
          map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2) c)) =
      f₀ (const a₀) * (f₁ b * f₂ c) := fun a₀ b c => by
    have h : mulLegs k ![f₀, f₁, f₂] ∘ₗ LinearMap.mulLeft k⟦X⟧
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0) (const a₀)) ∘ₗ
          LinearMap.mulRight k⟦X⟧
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2) c) ∘ₗ
          (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1)).toLinearMap =
        LinearMap.mulLeft k⟦X⟧ (f₀ (const a₀)) ∘ₗ LinearMap.mulRight k⟦X⟧ (f₂ c) ∘ₗ f₁ :=
      linearMap_ext_const fun b₀ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          LinearMap.mulRight_apply, h1]
    exact LinearMap.congr_fun h b
  have h : mulLegs k ![f₀, f₁, f₂] ∘ₗ LinearMap.mulRight k⟦X⟧
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1) b *
          map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2) c) ∘ₗ
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0)).toLinearMap =
      LinearMap.mulRight k⟦X⟧ (f₁ b * f₂ c) ∘ₗ f₀ :=
    linearMap_ext_const fun a₀ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulRight_apply, h2]
  exact LinearMap.congr_fun h a

end FormalSeries

end Hadic
