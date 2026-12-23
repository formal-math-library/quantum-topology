import Canon.Lemmas.KhovanovRozansky.ExteriorContraction
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Changes of the first vector of a Koszul map of an exterior algebra

Let `β` be a linear form on a module `M` over a commutative ring and `a` a vector of `M`. The map
`D_a x = a ∧ x + β ⌟ x` of the exterior algebra of `M` is conjugated by the multiplication with
`1 + α u ∧ v`, an invertible element, into the map `D_{a'}` for the vector
`a' = a + α (β(u) v - β(v) u)` (`ExteriorAlgebra.wedge_add_contract_one_add_smul_mul`). For a free
module with basis `e_q` and `β = ∑ s_q e_q*`, a finite sequence of such changes
`a ↦ a + α (s_p e_q - s_q e_p)` is realised by the multiplication with one invertible element
(`ExteriorAlgebra.exists_mul_wedge_add_contract`). Conjugate endomorphisms of a module have
isomorphic homology in every part that the conjugation preserves
(`LinearEquiv.nonempty_quotient_ker_range_of_conj`).
-/

namespace ExteriorAlgebra

open CliffordAlgebra (contractLeft)

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The product of two vectors commutes with every vector. -/
theorem ι_mul_ι_mul_ι_comm (a u v : M) :
    ι R a * (ι R u * ι R v) = ι R u * ι R v * ι R a := by
  have h1 : ι R a * ι R u = -(ι R u * ι R a) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap a u)
  have h2 : ι R a * ι R v = -(ι R v * ι R a) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap a v)
  rw [← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg, mul_assoc]

/-- The product of two vectors is killed by the second of them on the right. -/
theorem ι_mul_ι_mul_ι_right (u v : M) : ι R u * ι R v * ι R v = 0 := by
  rw [mul_assoc, ι_sq_zero, mul_zero]

/-- The product of two vectors is killed by the first of them on the right. -/
theorem ι_mul_ι_mul_ι_left (u v : M) : ι R u * ι R v * ι R u = 0 := by
  have h1 : ι R v * ι R u = -(ι R u * ι R v) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap v u)
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, ι_sq_zero, zero_mul, neg_zero]

/-- The contraction of `u ∧ v ∧ x` with a linear form. -/
theorem contractLeft_ι_mul_ι_mul (β : Module.Dual R M) (u v : M) (x : ExteriorAlgebra R M) :
    contractLeft β (ι R u * ι R v * x) =
      (β u • ι R v - β v • ι R u) * x + ι R u * ι R v * contractLeft β x := by
  rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, mul_sub,
    sub_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

/-- Conjugation of `x ↦ a ∧ x + β ⌟ x` by the multiplication with `1 + α u ∧ v`. -/
theorem wedge_add_contract_one_add_smul_mul (β : Module.Dual R M) (a u v : M) (α : R)
    (x : ExteriorAlgebra R M) :
    ι R a * ((1 + α • (ι R u * ι R v)) * x) + contractLeft β ((1 + α • (ι R u * ι R v)) * x) =
      (1 + α • (ι R u * ι R v)) *
        (ι R (a + α • (β u • v - β v • u)) * x + contractLeft β x) := by
  have hc := ι_mul_ι_mul_ι_comm (R := R) a u v
  have hW : ι R u * ι R v * (β u • ι R v - β v • ι R u) = 0 := by
    rw [mul_sub, mul_smul_comm, mul_smul_comm, ι_mul_ι_mul_ι_right, ι_mul_ι_mul_ι_left, smul_zero,
      smul_zero, sub_zero]
  have hD := contractLeft_ι_mul_ι_mul β u v x
  have e1 : ι R a * ((1 + α • (ι R u * ι R v)) * x) =
      ι R a * x + α • (ι R u * ι R v * (ι R a * x)) := by
    rw [add_mul, one_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hc, mul_assoc]
  have e2 : contractLeft β ((1 + α • (ι R u * ι R v)) * x) =
      contractLeft β x + α • ((β u • ι R v - β v • ι R u) * x +
        ι R u * ι R v * contractLeft β x) := by
    rw [add_mul, one_mul, map_add, smul_mul_assoc, map_smul, hD]
  have e3 : ι R (a + α • (β u • v - β v • u)) =
      ι R a + α • (β u • ι R v - β v • ι R u) := by
    simp only [map_add, map_smul, map_sub]
  have e4 : ι R u * ι R v * ((β u • ι R v - β v • ι R u) * x) = 0 := by
    rw [← mul_assoc, hW, zero_mul]
  rw [e1, e2, e3, add_mul (ι R a), smul_mul_assoc, add_mul 1, one_mul, smul_mul_assoc, mul_add,
    mul_add, mul_smul_comm, e4, smul_zero, add_zero, smul_add, smul_add]
  abel

/-- `1 - α u ∧ v` is inverse to `1 + α u ∧ v`. -/
theorem one_add_smul_mul_one_sub_smul (u v : M) (α : R) :
    (1 + α • (ι R u * ι R v)) * (1 - α • (ι R u * ι R v)) = 1 := by
  have h : ι R u * ι R v * (ι R u * ι R v) = 0 := by
    rw [← mul_assoc, ι_mul_ι_mul_ι_left, zero_mul]
  rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero,
    sub_zero]
  abel

/-- `1 + α u ∧ v` is inverse to `1 - α u ∧ v`. -/
theorem one_sub_smul_mul_one_add_smul (u v : M) (α : R) :
    (1 - α • (ι R u * ι R v)) * (1 + α • (ι R u * ι R v)) = 1 := by
  have h : ι R u * ι R v * (ι R u * ι R v) = 0 := by
    rw [← mul_assoc, ι_mul_ι_mul_ι_left, zero_mul]
  rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero,
    add_zero]
  abel

section Koszul

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (s : ι' → R)

/-- A finite sequence of changes `a ↦ a + α (s_p e_q - s_q e_p)` of the first vector of the map
`D_a x = a ∧ x + (∑ s_q e_q*) ⌟ x` is realised by the multiplication with one invertible element
`u`: `D_a (u x) = u D_{a'} x`. The element `u` and its inverse lie in every submonoid that
contains the elements `1 ± α e_p ∧ e_q` of the changes. -/
theorem exists_mul_wedge_add_contract (S : Submonoid (ExteriorAlgebra R (ι' → R)))
    (l : List (ι' × ι' × R))
    (hl : ∀ t ∈ l, 1 + t.2.2 • (ι R (Pi.single t.1 (1 : R)) * ι R (Pi.single t.2.1 (1 : R))) ∈ S ∧
      1 - t.2.2 • (ι R (Pi.single t.1 (1 : R)) * ι R (Pi.single t.2.1 (1 : R))) ∈ S)
    (a : ι' → R) :
    ∃ u ∈ S, ∃ u' ∈ S, u * u' = 1 ∧ u' * u = 1 ∧ ∀ x : ExteriorAlgebra R (ι' → R),
      (LinearMap.mulLeft R (ι R a) + contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) (u * x) =
      u * (LinearMap.mulLeft R (ι R (a + (l.map fun t : ι' × ι' × R =>
          t.2.2 • (s t.1 • Pi.single t.2.1 (1 : R) - s t.2.1 • Pi.single t.1 (1 : R))).sum)) +
        contractLeft (∑ q, s q • LinearMap.proj q) :
        ExteriorAlgebra R (ι' → R) →ₗ[R] ExteriorAlgebra R (ι' → R)) x := by
  induction l generalizing a with
  | nil => exact ⟨1, one_mem S, 1, one_mem S, one_mul 1, one_mul 1, fun x => by simp⟩
  | cons t l ih =>
    obtain ⟨u, hu, u', hu', h1, h2, h3⟩ := ih (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))
      (a + t.2.2 • (s t.1 • Pi.single t.2.1 (1 : R) - s t.2.1 • Pi.single t.1 (1 : R)))
    obtain ⟨ht, ht'⟩ := hl t List.mem_cons_self
    have hβ : ∀ p : ι', (∑ q, s q • (LinearMap.proj q : (ι' → R) →ₗ[R] R))
        (Pi.single p (1 : R)) = s p := fun p => by
      rw [sum_smul_proj_apply]
      simp [Pi.single_apply]
    refine ⟨_, mul_mem ht hu, _, mul_mem hu' ht', ?_, ?_, fun x => ?_⟩
    · rw [mul_assoc, ← mul_assoc u, h1, one_mul, one_add_smul_mul_one_sub_smul]
    · rw [mul_assoc, ← mul_assoc _ _ u, one_sub_smul_mul_one_add_smul, one_mul, h2]
    · have h4 := wedge_add_contract_one_add_smul_mul
        (∑ q, s q • (LinearMap.proj q : (ι' → R) →ₗ[R] R)) a (Pi.single t.1 (1 : R))
        (Pi.single t.2.1 (1 : R)) t.2.2 (u * x)
      rw [hβ, hβ] at h4
      rw [LinearMap.add_apply, LinearMap.mulLeft_apply, mul_assoc, h4, mul_assoc]
      have h5 := h3 x
      rw [LinearMap.add_apply, LinearMap.mulLeft_apply] at h5
      rw [h5, List.map_cons, List.sum_cons, add_assoc]

end Koszul

end ExteriorAlgebra

/-- Conjugate endomorphisms of a module have isomorphic homology in every submodule that the
conjugation maps onto itself: if `d ∘ Φ = Φ ∘ d'` and `Φ A = A`, then the quotient of
`A ∩ ker d'` by the boundaries of `d'` is isomorphic to the quotient of `A ∩ ker d` by the
boundaries of `d`. -/
theorem LinearEquiv.nonempty_quotient_ker_range_of_conj {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] (A : Submodule k V) (d d' : V →ₗ[k] V) (Φ : V ≃ₗ[k] V)
    (hA : A.map (Φ : V →ₗ[k] V) = A) (hd : ∀ x, d (Φ x) = Φ (d' x)) :
    Nonempty ((↥(A ⊓ LinearMap.ker d') ⧸
        (LinearMap.range d').comap (A ⊓ LinearMap.ker d').subtype) ≃ₗ[k]
      (↥(A ⊓ LinearMap.ker d) ⧸ (LinearMap.range d).comap (A ⊓ LinearMap.ker d).subtype)) := by
  have hmap : (A ⊓ LinearMap.ker d').map (Φ : V →ₗ[k] V) = A ⊓ LinearMap.ker d := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxA, hxd⟩, rfl⟩
      refine ⟨hA ▸ Submodule.mem_map_of_mem hxA, ?_⟩
      have hxd' : d' x = 0 := LinearMap.mem_ker.1 hxd
      show d (Φ x) = 0
      rw [hd, hxd', map_zero]
    · rintro ⟨hyA, hyd⟩
      rw [← hA] at hyA
      obtain ⟨x, hxA, rfl⟩ := hyA
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      have h0 : Φ (d' x) = 0 := (hd x).symm.trans hyd
      exact Φ.injective (h0.trans (map_zero Φ).symm)
  refine ⟨Submodule.Quotient.equiv _ _ (Φ.ofSubmodules _ _ hmap) ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨w, hw⟩, hxy⟩
    have h1 : Φ x = y := congrArg Subtype.val hxy
    refine ⟨Φ w, ?_⟩
    show d (Φ w) = y
    rw [hd, ← h1]
    exact congrArg Φ hw
  · rintro ⟨w, hw⟩
    have hx : Φ (d' (Φ.symm w)) = y := by
      rw [← hd, Φ.apply_symm_apply]
      exact hw
    have hxmem : d' (Φ.symm w) ∈ A ⊓ LinearMap.ker d' := by
      have h2 : Φ (d' (Φ.symm w)) ∈ (A ⊓ LinearMap.ker d').map (Φ : V →ₗ[k] V) := by
        rw [hmap, hx]
        exact hy
      obtain ⟨x', hx', hxx⟩ := h2
      rwa [← Φ.injective hxx]
    exact ⟨⟨_, hxmem⟩, ⟨Φ.symm w, rfl⟩, Subtype.ext hx⟩
