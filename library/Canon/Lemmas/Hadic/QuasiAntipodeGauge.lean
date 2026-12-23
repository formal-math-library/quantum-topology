import Canon.Hadic.QuasiAntipode
import Canon.Hadic.Antipode
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.MulLegs
import Canon.Lemmas.Hadic.MulLegsBridge
import Canon.Lemmas.Hadic.FormalSeriesGroupAlgebra
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hadic.FormalSeries

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- Two `k⟦X⟧`-linear maps from `U^{⊗ n}[[h]]` to a separated module are equal when they agree
on the constant series `a₁ ⊗ ⋯ ⊗ aₙ`. -/
theorem linearMap_ext_const_tprod {n : ℕ} {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M]
    {φ ψ : FormalSeries (⨂[k] (_ : Fin n), U) →ₗ[k⟦X⟧] M}
    (h : ∀ a : Fin n → U, φ (const (PiTensorProduct.tprod k a)) =
      ψ (const (PiTensorProduct.tprod k a))) : φ = ψ := by
  refine linearMap_ext_const fun t => ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a => rw [const_smul, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A map `mulLegs k (g₀, g₁)` is the composite of `mulLegs k (f₀, f₁)` with a linear map `L`
when this holds for the products of the values on constant series. -/
theorem mulLegs_two_eq_comp {f₀ f₁ g₀ g₁ L : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U}
    (h : ∀ a b : U, g₀ (const a) * g₁ (const b) = L (f₀ (const a) * f₁ (const b))) :
    mulLegs k ![g₀, g₁] = L ∘ₗ mulLegs k ![f₀, f₁] := by
  refine linearMap_ext_const_tprod fun a => ?_
  have ha : a = ![a 0, a 1] := by
    ext i
    fin_cases i <;> rfl
  rw [ha, LinearMap.comp_apply, mulLegs_const_tprod_two, mulLegs_const_tprod_two, h]

/-- A map `mulLegs k (g₀, g₁, g₂)` is the composite of `mulLegs k (f₀, f₁, f₂)` with a linear
map `L` when this holds for the products of the values on constant series. -/
theorem mulLegs_three_eq_comp {f₀ f₁ f₂ g₀ g₁ g₂ L : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U}
    (h : ∀ a b c : U, g₀ (const a) * (g₁ (const b) * g₂ (const c)) =
      L (f₀ (const a) * (f₁ (const b) * f₂ (const c)))) :
    mulLegs k ![g₀, g₁, g₂] = L ∘ₗ mulLegs k ![f₀, f₁, f₂] := by
  refine linearMap_ext_const_tprod fun a => ?_
  have ha : a = ![a 0, a 1, a 2] := by
    ext i
    fin_cases i <;> rfl
  rw [ha, LinearMap.comp_apply, mulLegs_const_tprod_three, mulLegs_const_tprod_three, h]

variable {Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U)}
  {ε : PowerSeries U →+* PowerSeries k} {Φ : PowerSeries (⨂[k] (_ : Fin 3), U)}
  {S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U} {α β : FormalSeries U}

/-- The gauge transformation of an antipode by an invertible element `u`: with `(S, α, β)` also
`(u S(·) u⁻¹, u α, β u⁻¹)` is an antipode. -/
theorem IsQuasiAntipode.gauge (h : IsQuasiAntipode k Δ ε Φ S α β) (u : (FormalSeries U)ˣ) :
    IsQuasiAntipode k Δ ε Φ
      (LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (u * α) (β * ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U)) where
  map_one := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.map_one, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, one_mul, Units.mul_inv]
  map_mul a b := by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      h.map_mul, mul_assoc, Units.inv_mul_cancel_left]
  bijective := by
    rw [LinearMap.coe_comp, LinearMap.coe_comp]
    exact (Units.mulLeft_bijective u).comp ((Units.mulRight_bijective u⁻¹).comp h.bijective)
  antipode_mul x := by
    have e := mulLegs_two_eq_comp (L := LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U))
      (f₀ := LinearMap.mulRight k⟦X⟧ α ∘ₗ S) (f₁ := LinearMap.id)
      (g₀ := LinearMap.mulRight k⟦X⟧ (u * α) ∘ₗ LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (g₁ := LinearMap.id) (fun a b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          LinearMap.id_apply, mul_assoc, Units.inv_mul_cancel_left])
    refine (LinearMap.congr_fun e (Δ x)).trans ?_
    change (u : FormalSeries U) * mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ S, LinearMap.id] (Δ x) = _
    rw [h.antipode_mul, mul_smul_comm]
  mul_antipode x := by
    have e := mulLegs_two_eq_comp
      (L := LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U))
      (f₀ := LinearMap.mulRight k⟦X⟧ β) (f₁ := S)
      (g₀ := LinearMap.mulRight k⟦X⟧ (β * ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U)))
      (g₁ := LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (fun a b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          mul_assoc, Units.inv_mul_cancel_left])
    refine (LinearMap.congr_fun e (Δ x)).trans ?_
    change mulLegs k ![LinearMap.mulRight k⟦X⟧ β, S] (Δ x) *
      ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) = _
    rw [h.mul_antipode, smul_mul_assoc]
  assoc := by
    have e := mulLegs_three_eq_comp (L := LinearMap.id)
      (f₀ := LinearMap.mulRight k⟦X⟧ β) (f₁ := LinearMap.mulRight k⟦X⟧ α ∘ₗ S)
      (f₂ := LinearMap.id)
      (g₀ := LinearMap.mulRight k⟦X⟧ (β * ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U)))
      (g₁ := LinearMap.mulRight k⟦X⟧ (u * α) ∘ₗ LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (g₂ := LinearMap.id) (fun a b c => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          LinearMap.id_apply, mul_assoc, Units.inv_mul_cancel_left])
    exact (LinearMap.congr_fun e Φ).trans h.assoc
  assoc_inv := by
    obtain ⟨Ψ, h1, h2, h3⟩ := h.assoc_inv
    refine ⟨Ψ, h1, h2, ?_⟩
    have e := mulLegs_three_eq_comp
      (L := LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U))
      (f₀ := LinearMap.mulRight k⟦X⟧ α ∘ₗ S) (f₁ := LinearMap.mulRight k⟦X⟧ β) (f₂ := S)
      (g₀ := LinearMap.mulRight k⟦X⟧ (u * α) ∘ₗ LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (g₁ := LinearMap.mulRight k⟦X⟧ (β * ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U)))
      (g₂ := LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (fun a b c => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          mul_assoc, Units.inv_mul_cancel_left])
    refine (LinearMap.congr_fun e Ψ).trans ?_
    change (u : FormalSeries U) * (mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ S,
      LinearMap.mulRight k⟦X⟧ β, S] Ψ * ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U)) = 1
    rw [h3, one_mul, Units.mul_inv]

/-- The value of `mulLegs k (f₀, f₁, f₂)` at `1`. -/
theorem mulLegs_three_one (f₀ f₁ f₂ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    mulLegs k ![f₀, f₁, f₂] 1 = f₀ 1 * (f₁ 1 * f₂ 1) := by
  rw [← const_tprod_three_one k, mulLegs_const_tprod_three, map_one]

/-- The value of `mulLegs k (f₀, f₁)` at `1`. -/
theorem mulLegs_two_one (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    mulLegs k ![f₀, f₁] 1 = f₀ 1 * f₁ 1 := by
  rw [← const_tprod_two_one k, mulLegs_const_tprod_two, map_one]

/-- For the associator `1` the elements `α` and `β` of an antipode are inverse to each other. -/
theorem IsQuasiAntipode.mul_eq_one (h : IsQuasiAntipode k Δ ε 1 S α β) :
    β * α = 1 ∧ α * β = 1 := by
  refine ⟨?_, ?_⟩
  · have h1 := h.assoc
    rw [show (1 : PowerSeries (⨂[k] (_ : Fin 3), U)) =
      (1 : FormalSeries (⨂[k] (_ : Fin 3), U)) from rfl, mulLegs_three_one] at h1
    simpa [h.map_one] using h1
  · obtain ⟨Ψ, h1, -, h3⟩ := h.assoc_inv
    rw [one_mul] at h1
    rw [h1, show (1 : PowerSeries (⨂[k] (_ : Fin 3), U)) =
      (1 : FormalSeries (⨂[k] (_ : Fin 3), U)) from rfl, mulLegs_three_one] at h3
    simpa [h.map_one] using h3

section Hopf

variable {Δc : FormalSeries U →ₐ[k⟦X⟧] completedTensor k (FormalSeries U) (FormalSeries U)}
  {εc : FormalSeries U →ₐ[k⟦X⟧] k⟦X⟧}

/-- The Hopf case: for a bialgebra structure on `U[[h]]` with the coproduct `Δ` in the completed
tensor square, the triple `(S, 1, 1)` is an antipode for the associator `1` exactly when `S` is
an antipode of the topological Hopf algebra. -/
theorem isQuasiAntipode_one_iff_isAntipode (hΔ : IsBialgebra k Δc εc)
    (S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    IsQuasiAntipode k ((tensorSquare k U).comp Δc).toRingHom εc.toRingHom 1 S 1 1 ↔
      IsAntipode k Δc εc S := by
  have e1 : LinearMap.mulRight k⟦X⟧ (1 : FormalSeries U) ∘ₗ S = S :=
    LinearMap.ext fun x => mul_one _
  have e2 : LinearMap.mulRight k⟦X⟧ (1 : FormalSeries U) = LinearMap.id :=
    LinearMap.ext fun x => mul_one _
  constructor
  · intro h
    refine ⟨hΔ, fun x => ⟨?_, ?_⟩, h.bijective⟩
    · have h1 := h.antipode_mul x
      rw [e1] at h1
      rw [← mulLegs_tensorSquare, Algebra.algebraMap_eq_smul_one]
      exact h1
    · have h1 := h.mul_antipode x
      rw [e2] at h1
      rw [← mulLegs_tensorSquare, Algebra.algebraMap_eq_smul_one]
      exact h1
  · intro h
    refine ⟨h.map_one, h.map_mul, h.bijective, fun x => ?_, fun x => ?_, ?_, 1, one_mul 1,
      one_mul 1, ?_⟩
    · rw [e1]
      change mulLegs k ![S, LinearMap.id] (tensorSquare k U (Δc x)) = εc x • (1 : FormalSeries U)
      rw [mulLegs_tensorSquare, h.mul_antipode_comul, Algebra.algebraMap_eq_smul_one]
    · rw [e2]
      change mulLegs k ![LinearMap.id, S] (tensorSquare k U (Δc x)) = εc x • (1 : FormalSeries U)
      rw [mulLegs_tensorSquare, h.mul_comul_antipode, Algebra.algebraMap_eq_smul_one]
    · rw [show (1 : PowerSeries (⨂[k] (_ : Fin 3), U)) =
        (1 : FormalSeries (⨂[k] (_ : Fin 3), U)) from rfl, mulLegs_three_one]
      simp [h.map_one]
    · rw [show (1 : PowerSeries (⨂[k] (_ : Fin 3), U)) =
        (1 : FormalSeries (⨂[k] (_ : Fin 3), U)) from rfl, mulLegs_three_one]
      simp [h.map_one]

/-- The antipodes of a topological Hopf algebra seen as a quasi-Hopf algebra: for a bialgebra
structure on `U[[h]]` and the associator `1`, a triple `(S, α, β)` is an antipode exactly when
`α` is invertible with inverse `β` and `α⁻¹ S(·) α` is an antipode of the Hopf algebra. -/
theorem isQuasiAntipode_one_iff_exists_unit (hΔ : IsBialgebra k Δc εc)
    (S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (α β : FormalSeries U) :
    IsQuasiAntipode k ((tensorSquare k U).comp Δc).toRingHom εc.toRingHom 1 S α β ↔
      ∃ u : (FormalSeries U)ˣ, α = u ∧ β = ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∧
        IsAntipode k Δc εc
          (LinearMap.mulLeft k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ
            LinearMap.mulRight k⟦X⟧ (u : FormalSeries U) ∘ₗ S) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h.mul_eq_one
    refine ⟨⟨α, β, h2, h1⟩, rfl, rfl, ?_⟩
    have h3 := h.gauge (⟨α, β, h2, h1⟩ : (FormalSeries U)ˣ)⁻¹
    rw [inv_inv] at h3
    change IsQuasiAntipode k _ _ 1 _ (β * α) (β * α) at h3
    rw [h1] at h3
    exact (isQuasiAntipode_one_iff_isAntipode hΔ _).1 h3
  · rintro ⟨u, rfl, rfl, h⟩
    have h3 := ((isQuasiAntipode_one_iff_isAntipode hΔ _).2 h).gauge u
    rw [mul_one, one_mul] at h3
    have e : LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ
        LinearMap.mulLeft k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (u : FormalSeries U) ∘ₗ S = S :=
      LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [e] at h3
    exact h3

end Hopf

section Augmentation

/-- Bijectivity is a condition of its own.  For an algebra `U` with an augmentation
`e : U → k`, the trivial coproduct `x ↦ e(x) 1 ⊗ 1` and the associator `1`, the map
`x ↦ e(x) 1` is a unital antihomomorphism and satisfies with `α = β = 1` the four identities of
an antipode; it is an antipode exactly when it is bijective, that is, when `e` is injective. -/
theorem isQuasiAntipode_scalarPart_iff (e : U →ₐ[k] k) :
    IsQuasiAntipode k (PowerSeries.map (trivComul e).toRingHom) (PowerSeries.map e.toRingHom) 1
        (mapLinear (scalarPart e)) 1 1 ↔ Function.Injective e := by
  constructor
  · intro h
    exact injective_of_injective_scalarPart e ((mapLinear_bijective_iff _).1 h.bijective).1
  · intro he
    have hS1 : mapLinear (scalarPart e) (1 : FormalSeries U) = 1 :=
      (mapLinear_one_iff _).2 (scalarPart_one e)
    have hsurj : Function.Surjective (scalarPart e) := fun b => by
      refine ⟨b, he ?_⟩
      rw [scalarPart_apply, map_smul, map_one, smul_eq_mul, mul_one]
    have hinj : Function.Injective (scalarPart e) := fun a b hab => by
      obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      have h1 : ∀ c : U, scalarPart e (scalarPart e c) = scalarPart e c := fun c => by
        rw [scalarPart_apply e (scalarPart e c), scalarPart_apply, map_smul, map_one, smul_eq_mul,
          mul_one]
      rw [h1, h1] at hab
      exact hab
    have hΔ : ∀ (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (x : FormalSeries U),
        mulLegs k ![f₀, f₁] (PowerSeries.map (trivComul e).toRingHom x) =
          PowerSeries.map e.toRingHom x • (f₀ 1 * f₁ 1) := fun f₀ f₁ x => by
      refine (congrArg (mulLegs k ![f₀, f₁]) (map_trivComul e x)).trans ?_
      rw [map_smul, mulLegs_two_one]
      rfl
    refine ⟨hS1, (mapLinear_mul_rev_iff _).2 (scalarPart_mul e),
      (mapLinear_bijective_iff _).2 ⟨hinj, hsurj⟩, fun x => ?_, fun x => ?_, ?_, 1, one_mul 1,
      one_mul 1, ?_⟩
    · rw [hΔ, LinearMap.comp_apply, hS1, LinearMap.mulRight_apply, LinearMap.id_apply, mul_one,
        mul_one]
    · rw [hΔ, hS1, LinearMap.mulRight_apply, mul_one, mul_one]
    · rw [show (1 : PowerSeries (⨂[k] (_ : Fin 3), U)) =
        (1 : FormalSeries (⨂[k] (_ : Fin 3), U)) from rfl, mulLegs_three_one]
      simp [hS1]
    · rw [show (1 : PowerSeries (⨂[k] (_ : Fin 3), U)) =
        (1 : FormalSeries (⨂[k] (_ : Fin 3), U)) from rfl, mulLegs_three_one]
      simp [hS1]

end Augmentation

section GroupAlgebra

variable (k) (G : Type*) [Group G]

/-- Two `k⟦X⟧`-linear maps from the series `k[G][[h]]` over a group algebra to a separated
module are equal when they agree on the constant series `x`, for the elements `x` of `G`. -/
theorem linearMap_ext_const_of {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M]
    {φ ψ : FormalSeries (MonoidAlgebra k G) →ₗ[k⟦X⟧] M}
    (h : ∀ x : G, φ (const (MonoidAlgebra.of k G x)) = ψ (const (MonoidAlgebra.of k G x))) :
    φ = ψ := by
  refine linearMap_ext_const fun t => ?_
  induction t using MonoidAlgebra.induction_on with
  | of x => exact h x
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [const_smul, map_smul, map_smul, hx]

variable {G}

/-- In the group algebra `k[G]`, with the coproduct `x ↦ x ⊗ x` and the counit `x ↦ 1`, the
map `x ↦ c x⁻¹ c⁻¹` with the elements `a`, `b` of `G` is an antipode for the constant
associator `u ⊗ v ⊗ w`, where `u`, `v`, `w` are elements of `G`, as soon as the four
identities of an antipode hold for the elements of `G`. -/
theorem isQuasiAntipode_group_of {c a b u v w : G}
    (h₁ : ∀ x : G, c * x⁻¹ * c⁻¹ * a * x = a) (h₂ : ∀ x : G, x * b * (c * x⁻¹ * c⁻¹) = b)
    (h₃ : u * b * (c * v⁻¹ * c⁻¹ * a) * w = 1)
    (h₄ : c * u * c⁻¹ * a * (v⁻¹ * b) * (c * w * c⁻¹) = 1) :
    IsQuasiAntipode k (PowerSeries.map (groupComul k G).toRingHom)
      (PowerSeries.map (groupCounit k G).toRingHom)
      (const (PiTensorProduct.tprod k
        ![MonoidAlgebra.of k G u, MonoidAlgebra.of k G v, MonoidAlgebra.of k G w]))
      (mapLinear (groupAntipode k c)) (const (MonoidAlgebra.of k G a))
      (const (MonoidAlgebra.of k G b)) where
  map_one := (mapLinear_one_iff _).2 (groupAntipode_one k c)
  map_mul := (mapLinear_mul_rev_iff _).2 (groupAntipode_mul k c)
  bijective := (mapLinear_bijective_iff _).2
    ⟨Function.LeftInverse.injective (groupAntipode_inv_groupAntipode k c),
      Function.RightInverse.surjective fun a => by
        have h := groupAntipode_inv_groupAntipode k c⁻¹ a
        rwa [inv_inv] at h⟩
  antipode_mul x := by
    have e : mulLegs k ![LinearMap.mulRight k⟦X⟧ (const (MonoidAlgebra.of k G a)) ∘ₗ
          mapLinear (groupAntipode k c), LinearMap.id] ∘ₗ
        (map (groupComul k G)).toLinearMap =
        (mapScalar (groupCounit k G)).smulRight (const (MonoidAlgebra.of k G a)) :=
      linearMap_ext_const_of k G fun x => by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_const, groupComul_of,
          mulLegs_const_tprod_two, LinearMap.comp_apply, mapLinear_const, groupAntipode_of,
          LinearMap.mulRight_apply, LinearMap.id_apply, ← map_mul, ← map_mul, ← map_mul,
          ← map_mul, h₁, LinearMap.smulRight_apply, mapScalar_const, groupCounit_of, map_one,
          one_smul]
    exact LinearMap.congr_fun e x
  mul_antipode x := by
    have e : mulLegs k ![LinearMap.mulRight k⟦X⟧ (const (MonoidAlgebra.of k G b)),
          mapLinear (groupAntipode k c)] ∘ₗ (map (groupComul k G)).toLinearMap =
        (mapScalar (groupCounit k G)).smulRight (const (MonoidAlgebra.of k G b)) :=
      linearMap_ext_const_of k G fun x => by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_const, groupComul_of,
          mulLegs_const_tprod_two, mapLinear_const, groupAntipode_of,
          LinearMap.mulRight_apply, ← map_mul, ← map_mul, ← map_mul,
          ← map_mul, h₂, LinearMap.smulRight_apply, mapScalar_const, groupCounit_of, map_one,
          one_smul]
    exact LinearMap.congr_fun e x
  assoc := by
    have e := mulLegs_const_tprod_three (k := k)
      (LinearMap.mulRight k⟦X⟧ (const (MonoidAlgebra.of k G b)))
      (LinearMap.mulRight k⟦X⟧ (const (MonoidAlgebra.of k G a)) ∘ₗ mapLinear (groupAntipode k c))
      LinearMap.id (MonoidAlgebra.of k G u) (MonoidAlgebra.of k G v) (MonoidAlgebra.of k G w)
    rw [LinearMap.comp_apply, mapLinear_const, groupAntipode_of, LinearMap.mulRight_apply,
      LinearMap.mulRight_apply, LinearMap.id_apply, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, h₃, map_one, map_one] at e
    exact e
  assoc_inv := by
    refine ⟨const (PiTensorProduct.tprod k
      ![MonoidAlgebra.of k G u⁻¹, MonoidAlgebra.of k G v⁻¹, MonoidAlgebra.of k G w⁻¹]), ?_, ?_,
      ?_⟩
    · refine (const_tprod_three_mul k _ _ _ _ _ _).trans ?_
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel,
        map_one]
      exact const_tprod_three_one k
    · refine (const_tprod_three_mul k _ _ _ _ _ _).trans ?_
      rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel,
        map_one]
      exact const_tprod_three_one k
    · have e := mulLegs_const_tprod_three (k := k)
        (LinearMap.mulRight k⟦X⟧ (const (MonoidAlgebra.of k G a)) ∘ₗ
          mapLinear (groupAntipode k c))
        (LinearMap.mulRight k⟦X⟧ (const (MonoidAlgebra.of k G b)))
        (mapLinear (groupAntipode k c)) (MonoidAlgebra.of k G u⁻¹) (MonoidAlgebra.of k G v⁻¹)
        (MonoidAlgebra.of k G w⁻¹)
      rw [LinearMap.comp_apply, mapLinear_const, mapLinear_const, groupAntipode_of,
        groupAntipode_of, LinearMap.mulRight_apply, LinearMap.mulRight_apply, inv_inv, inv_inv,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        ← mul_assoc, h₄, map_one, map_one] at e
      exact e

/-- The antipodes on elements of a group algebra: in `k[G]`, with the coproduct `x ↦ x ⊗ x`
and the counit `x ↦ 1`, the map `x ↦ c x⁻¹ c⁻¹` with the elements `a`, `b` of `G` is an
antipode for the constant associator `u ⊗ v ⊗ w`, where `u`, `v`, `w` are elements of `G`,
exactly when the four identities of an antipode hold for the elements of `G`. -/
theorem isQuasiAntipode_group_iff [Nontrivial k] (c a b u v w : G) :
    IsQuasiAntipode k (PowerSeries.map (groupComul k G).toRingHom)
        (PowerSeries.map (groupCounit k G).toRingHom)
        (const (PiTensorProduct.tprod k
          ![MonoidAlgebra.of k G u, MonoidAlgebra.of k G v, MonoidAlgebra.of k G w]))
        (mapLinear (groupAntipode k c)) (const (MonoidAlgebra.of k G a))
        (const (MonoidAlgebra.of k G b)) ↔
      (∀ x : G, c * x⁻¹ * c⁻¹ * a * x = a) ∧ (∀ x : G, x * b * (c * x⁻¹ * c⁻¹) = b) ∧
        u * b * (c * v⁻¹ * c⁻¹ * a) * w = 1 ∧
        c * u * c⁻¹ * a * (v⁻¹ * b) * (c * w * c⁻¹) = 1 := by
  refine ⟨fun h => ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩,
    fun h => isQuasiAntipode_group_of k h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  · have e := h.antipode_mul (const (MonoidAlgebra.of k G x))
    rw [map_groupComul_const_of, map_groupCounit_const_of, one_smul, mulLegs_const_tprod_two,
      LinearMap.comp_apply, mapLinear_const, groupAntipode_of, LinearMap.mulRight_apply,
      LinearMap.id_apply, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
    exact const_of_injective k e
  · have e := h.mul_antipode (const (MonoidAlgebra.of k G x))
    rw [map_groupComul_const_of, map_groupCounit_const_of, one_smul, mulLegs_const_tprod_two,
      mapLinear_const, groupAntipode_of, LinearMap.mulRight_apply, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul] at e
    exact const_of_injective k e
  · have e := h.assoc
    rw [mulLegs_const_tprod_three, LinearMap.comp_apply, mapLinear_const, groupAntipode_of,
      LinearMap.mulRight_apply, LinearMap.mulRight_apply, LinearMap.id_apply, ← map_mul,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc,
      ← map_one (const (S := MonoidAlgebra k G)), ← map_one (MonoidAlgebra.of k G)] at e
    exact const_of_injective k e
  · obtain ⟨Ψ, h1, h2, h3⟩ := h.assoc_inv
    have e0 : (const (PiTensorProduct.tprod k ![MonoidAlgebra.of k G u, MonoidAlgebra.of k G v,
          MonoidAlgebra.of k G w]) : FormalSeries (⨂[k] (_ : Fin 3), MonoidAlgebra k G)) *
        const (PiTensorProduct.tprod k ![MonoidAlgebra.of k G u⁻¹, MonoidAlgebra.of k G v⁻¹,
          MonoidAlgebra.of k G w⁻¹]) = 1 := by
      refine (const_tprod_three_mul k _ _ _ _ _ _).trans ?_
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel,
        map_one]
      exact const_tprod_three_one k
    have e1 : Ψ = const (PiTensorProduct.tprod k ![MonoidAlgebra.of k G u⁻¹,
        MonoidAlgebra.of k G v⁻¹, MonoidAlgebra.of k G w⁻¹]) :=
      (left_inv_eq_right_inv h2 e0)
    rw [e1, mulLegs_const_tprod_three, LinearMap.comp_apply, mapLinear_const, mapLinear_const,
      groupAntipode_of, groupAntipode_of, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
      inv_inv, inv_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, ← mul_assoc, ← map_one (const (S := MonoidAlgebra k G)),
      ← map_one (MonoidAlgebra.of k G)] at h3
    exact const_of_injective k h3

/-- The group algebra `k[G]` with the associator `1`: for every element `c` of `G`, the map
`x ↦ c x⁻¹ c⁻¹` with `α = c` and `β = c⁻¹` is an antipode. -/
theorem isQuasiAntipode_group_conj (c : G) :
    IsQuasiAntipode k (PowerSeries.map (groupComul k G).toRingHom)
      (PowerSeries.map (groupCounit k G).toRingHom) 1 (mapLinear (groupAntipode k c))
      (const (MonoidAlgebra.of k G c)) (const (MonoidAlgebra.of k G c⁻¹)) := by
  have h := isQuasiAntipode_group_of k (c := c) (a := c) (b := c⁻¹) (u := 1) (v := 1) (w := 1)
    (fun x => by group) (fun x => by group) (by group) (by group)
  rw [map_one, const_tprod_three_one] at h
  exact h

end GroupAlgebra

end FormalSeries

end Hadic
