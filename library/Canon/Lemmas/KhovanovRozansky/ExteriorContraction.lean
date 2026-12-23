import Canon.Algebra.Homology.MatrixFactorization.ExteriorKoszul

/-!
# Contractions of products of vectors in an exterior algebra

Lemmas on the exterior algebra `ΛM` of a module over a commutative ring: the contraction of a
product of vectors with a linear form, its scalar part, and the map
`x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x` of the exterior algebra of a free module with basis `e_q`, which
is the differential of a Koszul factorization.
-/

namespace ExteriorAlgebra

open CliffordAlgebra (contractLeft)

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The scalar part of a vector of the exterior algebra is zero. -/
theorem algebraMapInv_ι_apply (m : M) : algebraMapInv (ι R m) = 0 := by
  simp [algebraMapInv]

/-- The contraction with a linear form of a product of vectors on which the form vanishes is
zero. -/
theorem contractLeft_prod_map_ι_eq_zero {α : Type*} (f : Module.Dual R M) (v : α → M)
    (l : List α) (h : ∀ a ∈ l, f (v a) = 0) :
    contractLeft f (l.map fun a => ι R (v a)).prod = 0 := by
  induction l with
  | nil => exact CliffordAlgebra.contractLeft_one _ f
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul,
      h a List.mem_cons_self, zero_smul, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      mul_zero, sub_zero]

/-- The scalar part of a product of vectors is one for the empty product and zero otherwise. -/
theorem algebraMapInv_prod_map_ι {α : Type*} (v : α → M) (l : List α) :
    algebraMapInv (l.map fun a => ι R (v a)).prod = if l = [] then 1 else 0 := by
  cases l with
  | nil => simp
  | cons a l => simp [algebraMapInv_ι_apply]

/-- The scalar part of the contraction of a product of vectors `v a₁ ∧ ⋯ ∧ v a_m` with a linear
form `f` is `f (v a₁)` for `m = 1` and zero otherwise. -/
theorem algebraMapInv_contractLeft_prod_map_ι {α : Type*} (f : Module.Dual R M) (v : α → M)
    (l : List α) :
    algebraMapInv (contractLeft f (l.map fun a => ι R (v a)).prod) =
      (l.map fun a => f (v a)).sum * if l.length = 1 then 1 else 0 := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
      map_mul, algebraMapInv_ι_apply, zero_mul, sub_zero, algebraMapInv_prod_map_ι]
    cases l with
    | nil => simp
    | cons b l => simp

/-- The scalar part of the contraction of a product `e_{q₁} ∧ ⋯ ∧ e_{q_m}` of basis vectors of a
free module with the coordinate form `e_p*` is one if the product is `e_p` and zero otherwise. -/
theorem algebraMapInv_contractLeft_proj_prod {ι' : Type*} [DecidableEq ι'] (p : ι')
    (l : List ι') :
    algebraMapInv (contractLeft (LinearMap.proj p : (ι' → R) →ₗ[R] R)
      (l.map fun q => ι R (Pi.single q (1 : R))).prod) = if l = [p] then 1 else 0 := by
  rw [algebraMapInv_contractLeft_prod_map_ι]
  rcases l with _ | ⟨q, _ | ⟨q', l⟩⟩
  · simp
  · by_cases h : q = p
    · simp [h]
    · simp [h, Pi.single_apply, Ne.symm h]
  · simp

/-- Contracting a product `u₁ ∧ ⋯ ∧ u_m` of vectors with linear forms `f₁`, then `f₂`, …, then
`f_m`, where `fᵢ(uᵢ) = 1` and `fᵢ(uⱼ) = 0` for `i < j`, gives `1`. -/
theorem foldr_contractLeft_prod_map_ι (l : List (Module.Dual R M × M))
    (h₁ : ∀ a ∈ l, a.1 a.2 = 1) (h₂ : l.Pairwise fun a b => a.1 b.2 = 0) :
    (l.map fun a => contractLeft (Q := (0 : QuadraticForm R M)) a.1).foldr
      (fun C φ => φ ∘ₗ C) LinearMap.id (l.map fun a => ι R a.2).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.prod_cons, LinearMap.comp_apply,
      CliffordAlgebra.contractLeft_ι_mul, h₁ a List.mem_cons_self, one_smul,
      contractLeft_prod_map_ι_eq_zero a.1 Prod.snd l (List.pairwise_cons.1 h₂).1, mul_zero,
      sub_zero]
    exact ih (fun b hb => h₁ b (List.mem_cons_of_mem _ hb)) (List.pairwise_cons.1 h₂).2

section Koszul

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (a s : ι' → R)

/-- A vector of the free module is the combination of the basis vectors with its coordinates as
coefficients, also in the exterior algebra. -/
theorem ι_eq_sum_smul_ι_single : ι R a = ∑ q, a q • ι R (Pi.single q (1 : R)) := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [DecidableEq ι'] in
/-- The value of the linear form `∑ s_q e_q*` on a vector is the sum of the products of the
`s_q` and the coordinates of the vector. -/
theorem sum_smul_proj_apply (x : ι' → R) :
    (∑ q, s q • (LinearMap.proj q : (ι' → R) →ₗ[R] R)) x = ∑ q, s q * x q := by
  simp [LinearMap.sum_apply]

omit [DecidableEq ι'] in
/-- The map `x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x` sends `1` to `a`. -/
theorem wedge_add_contract_one :
    (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
      ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) 1 = ι R a := by
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply, mul_one, CliffordAlgebra.contractLeft_one,
    add_zero]

/-- The map `x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x` sends the basis vector `e_p` to `a ∧ e_p + s_p`. -/
theorem wedge_add_contract_ι_single (p : ι') :
    (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) (ι R (Pi.single p 1)) =
      ι R a * ι R (Pi.single p 1) + algebraMap R _ (s p) := by
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply, CliffordAlgebra.contractLeft_ι,
    sum_smul_proj_apply]
  simp [Pi.single_apply]

omit [DecidableEq ι'] in
/-- The map `x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x` squares to the multiplication by `∑ s_q a_q`. -/
theorem wedge_add_contract_wedge_add_contract (x : ExteriorAlgebra R (ι' → R)) :
    (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R))
      ((LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) x) =
      (∑ q, s q * a q) • x := by
  rw [← sum_smul_proj_apply]
  exact CliffordAlgebra.wedge_add_contract_sq a _ x

/-- The multiplication by `s_p` is homotopic to zero for the map
`D x = a ∧ x + (∑ s_q e_q*) ⌟ x`, by the exterior product with `e_p`:
`s_p x = D (e_p ∧ x) + e_p ∧ D x`. -/
theorem smul_eq_wedge_add_contract_ι_single_mul (p : ι') (x : ExteriorAlgebra R (ι' → R)) :
    s p • x =
      (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
          ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R))
        (ι R (Pi.single p 1) * x) +
      ι R (Pi.single p 1) *
        (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
          ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) x := by
  have h : (∑ q, s q • (LinearMap.proj q : (ι' → R) →ₗ[R] R)) (Pi.single p 1) = s p := by
    rw [sum_smul_proj_apply]
    simp [Pi.single_apply]
  have hswap := congrArg (· * x) (ι_add_mul_swap a (Pi.single p (1 : R)))
  simp only [add_mul, zero_mul] at hswap
  simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, CliffordAlgebra.contractLeft_ι_mul, h,
    mul_add, ← mul_assoc]
  have key : ∀ A C B S : ExteriorAlgebra R (ι' → R), A + C = 0 → S = A + (S - B) + (C + B) :=
    fun A C B S hAC => by
      rw [show A + (S - B) + (C + B) = A + C + S by abel, hAC, zero_add]
  exact key _ _ _ _ hswap

omit [DecidableEq ι'] in
/-- The multiplication by `a_p` is homotopic to zero for the map
`D x = a ∧ x + (∑ s_q e_q*) ⌟ x`, by the contraction with `e_p*`:
`a_p x = D (e_p* ⌟ x) + e_p* ⌟ D x`. -/
theorem smul_eq_wedge_add_contract_contractLeft_proj (p : ι')
    (x : ExteriorAlgebra R (ι' → R)) :
    a p • x =
      (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
          ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R))
        (contractLeft (LinearMap.proj p) x) +
      contractLeft (LinearMap.proj p)
        ((LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
          ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) x) := by
  simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, map_add,
    CliffordAlgebra.contractLeft_ι_mul, LinearMap.proj_apply]
  rw [CliffordAlgebra.contractLeft_comm (LinearMap.proj p : (ι' → R) →ₗ[R] R)
    (∑ q, s q • LinearMap.proj q) x]
  abel

/-- A linear functional on the exterior algebra followed by a ring homomorphism that kills the
coordinates of `a` and the coefficients `s_q` kills the image of the map
`x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x`. -/
theorem map_wedge_add_contract_eq_zero {A : Type*} [CommRing A] (ε : R →+* A)
    (ha : ∀ q, ε (a q) = 0) (hs : ∀ q, ε (s q) = 0)
    (ψ : ExteriorAlgebra R (ι' → R) →ₗ[R] R) (x : ExteriorAlgebra R (ι' → R)) :
    ε (ψ ((LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
      ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) x)) = 0 := by
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply, ι_eq_sum_smul_ι_single, Finset.sum_mul,
    map_sum, LinearMap.sum_apply, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
  simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, ha, hs,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- When the basis vectors come in pairs `e_{0,i}`, `e_{1,i}` with `a_{0,i} = a_{1,i}` and
`s_{0,i} + s_{1,i} = 0`, the product of the vectors `e_{0,i} + e_{1,i}` is a cycle of the map
`x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x`: `a` is a combination of these vectors and the linear form
vanishes on them. -/
theorem wedge_add_contract_prod_ofFn {m : ℕ} (e : Fin 2 × Fin m ≃ ι')
    (ha : ∀ i, a (e (0, i)) = a (e (1, i))) (hs : ∀ i, s (e (0, i)) + s (e (1, i)) = 0) :
    (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R))
      (List.ofFn fun i => ι R (Pi.single (e (0, i)) (1 : R) + Pi.single (e (1, i)) 1)).prod =
      0 := by
  set u : Fin m → ι' → R := fun i => Pi.single (e (0, i)) (1 : R) + Pi.single (e (1, i)) 1
    with hu
  have h1 : ι R a = ∑ i, a (e (0, i)) • ι R (u i) := by
    rw [ι_eq_sum_smul_ι_single, ← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← ha i, hu, map_add, smul_add]
  have h2 : ∀ i ∈ List.finRange m,
      (∑ q, s q • (LinearMap.proj q : (ι' → R) →ₗ[R] R)) (u i) = 0 := fun i _ => by
    rw [sum_smul_proj_apply, ← hs i, hu]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply, h1, Finset.sum_mul,
    Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc, ι_mul_prod_list u i, smul_zero],
    zero_add, List.ofFn_eq_map]
  exact contractLeft_prod_map_ι_eq_zero _ u _ h2

/-- When the basis vectors come in pairs `e_{0,i}`, `e_{1,i}` and a ring homomorphism to a nonzero
ring kills the coordinates of `a` and the coefficients `s_q`, the product of the vectors
`e_{0,i} + e_{1,i}` is not in the image of the map `x ↦ a ∧ x + (∑ s_q e_q*) ⌟ x`: contracting it
with the coordinate forms of the `e_{0,i}` gives `1`. -/
theorem wedge_add_contract_ne_prod_ofFn {m : ℕ} (e : Fin 2 × Fin m ≃ ι') {A : Type*} [CommRing A]
    [Nontrivial A] (ε : R →+* A) (ha : ∀ q, ε (a q) = 0) (hs : ∀ q, ε (s q) = 0)
    (x : ExteriorAlgebra R (ι' → R)) :
    (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) x ≠
      (List.ofFn fun i => ι R (Pi.single (e (0, i)) (1 : R) + Pi.single (e (1, i)) 1)).prod := by
  intro hx
  set L : List (Module.Dual R (ι' → R) × (ι' → R)) :=
    List.ofFn fun i : Fin m => ((LinearMap.proj (e (0, i)) : (ι' → R) →ₗ[R] R),
      (Pi.single (e (0, i)) (1 : R) + Pi.single (e (1, i)) 1 : ι' → R)) with hL
  have hprod : (List.ofFn fun i => ι R (Pi.single (e (0, i)) (1 : R) +
      Pi.single (e (1, i)) 1 : ι' → R)).prod = (L.map fun b => ι R b.2).prod := by
    rw [hL, List.map_ofFn]
    rfl
  have h := map_wedge_add_contract_eq_zero a s ε ha hs
    (algebraMapInv.toLinearMap ∘ₗ
      (L.map fun b => contractLeft (Q := (0 : QuadraticForm R (ι' → R))) b.1).foldr
        (fun C φ => φ ∘ₗ C) LinearMap.id) x
  have h3 := foldr_contractLeft_prod_map_ι L
    (fun b hb => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
      simp)
    (List.pairwise_ofFn.2 fun i j hij => by
      have hne : j ≠ i := (ne_of_lt hij).symm
      simp [hne])
  rw [hx, hprod, LinearMap.comp_apply, h3] at h
  simp at h

end Koszul

end ExteriorAlgebra
