/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CentralIdempotent

/-!
# The equivariant `K_0` of a direct factor as the kernel of an augmentation

Let `R` be a complex algebra with an action of a group and an equivariant augmentation
`ε : R → ℂ`, and let `A` be an algebra with an action, an equivariant map `π : R → A` of
algebras and an equivariant linear and multiplicative map `ι : A → R` with `π ι = 1`, `ε ι = 0`
and `r = ι (π r) + ε(r) (1 - ι 1)` for all `r`: the algebra `R` is the product of `A` and `ℂ`.
Then the map induced by `ι` is an isomorphism from the equivariant `K_0` of `A` onto the kernel
of the map that `ε` induces from the equivariant `K_0` of `R` to that of `ℂ`; its inverse is
induced by `π`.  For an algebra `A` with a unit and `R` the algebra `A` with a new unit
adjoined, this says that the classes of rank zero over `R` are the equivariant `K_0` of `A`.
-/

open Matrix

namespace KTheory

namespace equivariantK0

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Ring R] [Algebra ℂ R]
  {A : Type*} [Ring A] [Algebra ℂ A] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (A →ₐ[ℂ] A)}
  (π : R →ₐ[ℂ] A) (hπ : ∀ g r, π (α g r) = β g (π r))
  (ι : A →ₙₐ[ℂ] R) (hι : ∀ g a, ι (β g a) = α g (ι a))
  (ε : R →ₐ[ℂ] ℂ) (hε : ∀ g r, ε (α g r) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (ε r))
  (hπι : ∀ a, π (ι a) = a) (hει : ∀ a, ε (ι a) = 0)
  (hdec : ∀ r, r = ι (π r) + ε r • (1 - ι 1))

include hπι hει hdec in
/-- In a product of `A` and `ℂ`, multiplication by the unit `ι 1` of the factor `A` is the
projection to that factor, on both sides. -/
theorem mul_map_one_eq (r : R) : r * ι 1 = ι (π r) ∧ ι 1 * r = ι (π r) := by
  constructor
  · have h := hdec (r * ι 1)
    have e₁ : π (r * ι 1) = π r := by rw [map_mul, hπι, mul_one]
    have e₂ : ε (r * ι 1) = 0 := by rw [map_mul, hει, mul_zero]
    rw [e₁, e₂, zero_smul, add_zero] at h
    exact h
  · have h := hdec (ι 1 * r)
    have e₁ : π (ι 1 * r) = π r := by rw [map_mul, hπι, one_mul]
    have e₂ : ε (ι 1 * r) = 0 := by rw [map_mul, hει, zero_mul]
    rw [e₁, e₂, zero_smul, add_zero] at h
    exact h

include hπι hει hdec in
/-- In a product of `A` and `ℂ`, multiplication by the unit `1 - ι 1` of the factor `ℂ` is the
projection to that factor, on both sides. -/
theorem mul_one_sub_map_one_eq (r : R) :
    r * (1 - ι 1) = ε r • (1 - ι 1) ∧ (1 - ι 1) * r = ε r • (1 - ι 1) := by
  have hπc : π (1 - ι 1) = 0 := by rw [map_sub, map_one, hπι, sub_self]
  have hεc : ε (1 - ι 1) = 1 := by rw [map_sub, map_one, hει, sub_zero]
  constructor
  · have h := hdec (r * (1 - ι 1))
    have e₁ : π (r * (1 - ι 1)) = 0 := by rw [map_mul, hπc, mul_zero]
    have e₂ : ε (r * (1 - ι 1)) = ε r := by rw [map_mul, hεc, mul_one]
    rw [e₁, e₂, map_zero, zero_add] at h
    exact h
  · have h := hdec ((1 - ι 1) * r)
    have e₁ : π ((1 - ι 1) * r) = 0 := by rw [map_mul, hπc, zero_mul]
    have e₂ : ε ((1 - ι 1) * r) = ε r := by rw [map_mul, hεc, one_mul]
    rw [e₁, e₂, map_zero, zero_add] at h
    exact h

/-- The inclusion `z ↦ z c` of `ℂ` as the ideal of an idempotent `c`. -/
def smulIdempotent (c : R) (hc : c * c = c) : ℂ →ₙₐ[ℂ] R where
  toFun z := z • c
  map_smul' m z := by
    simp only [smul_eq_mul, mul_smul, MonoidHom.id_apply]
  map_zero' := zero_smul ℂ c
  map_add' z w := add_smul z w c
  map_mul' z w := by rw [smul_mul_smul_comm, hc]

include hπ hι hε hπι hει hdec in
/-- For an algebra `R` that is the product of `A` and `ℂ`, equivariantly, the equivariant `K_0`
of `A` is the kernel of the map from the equivariant `K_0` of `R` to that of `ℂ`: there is an
isomorphism onto the kernel, induced by the inclusion `ι` of `A`, whose inverse is induced by
the projection `π`. -/
theorem exists_addEquiv_ker :
    ∃ φ : equivariantK0 β ≃+ (map ε hε).ker,
      (∀ y, (φ y : equivariantK0 α) = mapNonUnital ι hι y) ∧
      ∀ x, φ.symm x = map π hπ (x : equivariantK0 α) := by
  have hd := fun r => (mul_map_one_eq π ι ε hπι hει hdec r)
  have hc := fun r => (mul_one_sub_map_one_eq π ι ε hπι hει hdec r)
  have hdd : ι 1 * ι 1 = ι 1 := by rw [← map_mul, mul_one]
  have hdz : ∀ r, r * ι 1 = ι 1 * r := fun r => (hd r).1.trans (hd r).2.symm
  have hcz : ∀ r, r * (1 - ι 1) = (1 - ι 1) * r := fun r => (hc r).1.trans (hc r).2.symm
  have hcc : (1 - ι 1) * (1 - ι 1) = 1 - ι 1 := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hdd, sub_self, sub_zero]
  have hdc : ι 1 * (1 - ι 1) = 0 := by rw [mul_sub, mul_one, hdd, sub_self]
  have hcd : (1 - ι 1) * ι 1 = 0 := by rw [sub_mul, one_mul, hdd, sub_self]
  have hαd : ∀ g, α g (ι 1) = ι 1 := fun g => by rw [← hι, map_one]
  have hαc : ∀ g, α g (1 - ι 1) = 1 - ι 1 := fun g => by rw [map_sub, map_one, hαd]
  have hκ : ∀ g z, smulIdempotent (1 - ι 1) hcc ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g z) =
      α g (smulIdempotent (1 - ι 1) hcc z) := fun g z => by
    change z • (1 - ι 1) = α g (z • (1 - ι 1))
    rw [map_smul, hαc]
  -- the three identities
  have h₁ : ∀ y, map π hπ (mapNonUnital ι hι y) = y := fun y => by
    have h : (map π hπ).comp (mapNonUnital ι hι) = AddMonoidHom.id _ := hom_ext fun P => by
      obtain ⟨n, ρ, hρ, M, hM, hM'⟩ := P
      rw [AddMonoidHom.comp_apply, mapNonUnital_of, map_of, AddMonoidHom.id_apply]
      congr 1
      refine EquivariantIdempotent.mk_congr ?_
      ext i j
      exact hπι (M i j)
    exact DFunLike.congr_fun h y
  have h₂ : ∀ y, map ε hε (mapNonUnital ι hι y) = 0 := fun y => by
    have h : (map ε hε).comp (mapNonUnital ι hι) = 0 := hom_ext fun P => by
      rw [AddMonoidHom.comp_apply, mapNonUnital_of, map_of, AddMonoidHom.zero_apply]
      refine of_eq_zero_of_matrix_eq_zero _ ?_
      ext i j
      change ε (ι (P.matrix i j)) = 0
      exact hει _
    exact DFunLike.congr_fun h y
  have h₃ : ∀ x, x = mapNonUnital ι hι (map π hπ x) +
      mapNonUnital (smulIdempotent (1 - ι 1) hcc) hκ (map ε hε x) := fun x => by
    have h : AddMonoidHom.id _ = (mapNonUnital ι hι).comp (map π hπ) +
        (mapNonUnital (smulIdempotent (1 - ι 1) hcc) hκ).comp (map ε hε) := hom_ext fun P => by
      obtain ⟨n, ρ, hρ, M, hM, hM'⟩ := P
      rw [AddMonoidHom.id_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, map_of, map_of, mapNonUnital_of, mapNonUnital_of,
        of_eq_of_mulCentral_add _ (ι 1) (1 - ι 1) hdd hcc hdc hcd (add_sub_cancel _ _) hdz hcz
          hαd hαc]
      congr 2
      · refine EquivariantIdempotent.mk_congr ?_
        ext i j
        exact (hd (M i j)).1
      · refine EquivariantIdempotent.mk_congr ?_
        ext i j
        exact (hc (M i j)).1
    exact DFunLike.congr_fun h x
  refine ⟨{ toFun := fun y => ⟨mapNonUnital ι hι y, (AddMonoidHom.mem_ker).2 (h₂ y)⟩
            invFun := fun x => map π hπ x.1
            left_inv := fun y => h₁ y
            right_inv := fun x => Subtype.ext (by
              have h := h₃ x.1
              rw [(AddMonoidHom.mem_ker).1 x.2, map_zero, add_zero] at h
              exact h.symm)
            map_add' := fun y y' => Subtype.ext (map_add _ y y') }, fun y => rfl, fun x => rfl⟩

end equivariantK0

end KTheory
