import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Basis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Relations

/-!
# The Schur basis for commuting operators

The results on complete symmetric functions and Schur functions, for the polynomials in commuting
operators on a module.

## Main results

* `WebsterWilliamson.Schur.exists_map_eq_completeHom_apply`: complete symmetric functions of the
  operators.
* `WebsterWilliamson.Schur.bijective_sum_of_jtDet`: the Schur basis.
-/

open MvPolynomial JacobiTrudi

namespace WebsterWilliamson.Schur

/-- If the complete symmetric functions preserve a subgroup, then so do the Schur functions. -/
theorem exists_map_eq_jtDet_smul {n : ℕ} {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁]
    [AddCommGroup M₂] [Module S M₂] {q : M₁ →+ M₂} {x : Fin n → S}
    (hq : ∀ k m, ∃ m', q m' = completeHom x k • q m) {l : ℕ} (b : Fin l → ℕ) (m : M₁) :
    ∃ m', q m' = jtDet (completeHom x) b • q m := by
  have h := map_jtDet (aeval (completeHom x) : MvPolynomial ℕ ℤ →ₐ[ℤ] S).toRingHom X b
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h
  exact h ▸ exists_map_eq_aeval_smul hq (jtDet X b) m

variable {n : ℕ} {R M₀ M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {p : M₀ →ₗ[R] M₁}
  {q : M₁ →ₗ[R] M₂} (φ : MvPolynomial (Fin n) R →ₐ[R] Module.End R M₂)

/-- The complete symmetric functions of operators preserve the elements for which the powers of
exponent `n` are combinations of the smaller ones, with the same coefficients for all operators. -/
theorem exists_map_eq_completeHom_apply
    (hφ : ∀ i j, i ≠ j → ∀ m, φ (X i) m = φ (X j) m → m = 0)
    (h : ∀ m, ∃ a : Fin n → M₁, ∀ j, (φ (X j) ^ n) (q m) =
      ∑ l : Fin n, (φ (X j) ^ (l : ℕ)) (q (a l))) (k : ℕ) (m : M₁) :
    ∃ m', q m' = φ (completeHom X k) (q m) := by
  let _ : Module (MvPolynomial (Fin n) R) M₂ := .compHom M₂ φ.toRingHom
  have hs (s : MvPolynomial (Fin n) R) (m : M₂) : s • m = φ s m := rfl
  refine exists_map_eq_completeHom_smul (q := q.toAddMonoidHom)
    (x := (X : Fin n → MvPolynomial (Fin n) R)) (fun i j hij m hm ↦ ?_) (fun m ↦ ?_) k m
  · refine hφ i j hij m (sub_eq_zero.1 ?_)
    rwa [hs, map_sub, LinearMap.sub_apply] at hm
  · obtain ⟨a, ha⟩ := h m
    refine ⟨a, fun j ↦ ?_⟩
    simp only [hs, map_pow]
    exact ha j

variable {φ} in
/-- If the complete symmetric functions of operators preserve a subgroup, then so do their Schur
functions. -/
theorem exists_map_eq_jtDet_apply (hq : ∀ k m, ∃ m', q m' = φ (completeHom X k) (q m)) {l : ℕ}
    (b : Fin l → ℕ) (m : M₁) : ∃ m', q m' = φ (jtDet (completeHom X) b) (q m) :=
  let _ : Module (MvPolynomial (Fin n) R) M₂ := .compHom M₂ φ.toRingHom
  exists_map_eq_jtDet_smul (q := q.toAddMonoidHom)
    (x := (X : Fin n → MvPolynomial (Fin n) R)) hq b m

/-- **The Schur basis.** Let `M₂` be free over `M₁` with the monomials in `n` operators with
exponents `b_j < n - j` as a basis, and free over `M₀` with the exponents `a_j < c - j`. Then `M₁`
is free over `M₀`, with operators on `M₁` as a basis that induce the Schur functions of the
partitions with `n` parts up to `c - n`. -/
theorem bijective_sum_of_jtDet {c : ℕ} (hc : n ≤ c)
    (hq : ∀ k m, ∃ m', q m' = φ (completeHom X k) (q m)) {s : (Fin n → ℕ) → Module.End R M₁}
    (hs : ∀ b m, q (s b m) = φ (jtDet (completeHom X) b) (q m))
    (h₁ : Function.Bijective fun f : (∀ j : Fin n, Fin (n - j)) → M₁ ↦
      ∑ b, φ (∏ j, X j ^ (b j : ℕ)) (q (f b)))
    (h₂ : Function.Bijective fun f : (∀ j : Fin n, Fin (c - j)) → M₀ ↦
      ∑ a, φ (∏ j, X j ^ (a j : ℕ)) (q (p (f a)))) :
    Function.Bijective fun f : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀ ↦
      ∑ b, s (Fin.val ∘ b.1) (p (f b)) :=
  let _ : Module (MvPolynomial (Fin n) R) M₂ := .compHom M₂ φ.toRingHom
  bijective_sum_jtDet (x := (X : Fin n → MvPolynomial (Fin n) R)) (p := p.toAddMonoidHom)
    (q := q.toAddMonoidHom) (s := fun b ↦ s b) hc hq hs h₁ h₂

end WebsterWilliamson.Schur
