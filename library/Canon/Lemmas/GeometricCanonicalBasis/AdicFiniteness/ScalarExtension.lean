import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Extension of scalars and bases of cohomology

Let `O` be a principal ideal domain in a field `K`. We consider modules over a ring of functions
with values in `O` and their extensions of scalars to functions with values in `K`. Cocycles of a
complex that are a basis of its cohomology up to torsion give a basis after extension of scalars.

## Main definitions

* `IsRationalization`: extensions of scalars, up to torsion.

## Main results

* `IsRationalization.eq_zero`: the cocycles are linearly independent.
* `IsRationalization.exists_eq_add`: the cocycles generate the cohomology.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K : Type*} [Field K] {O : Subring K}

/-- Finitely many elements of a field are combinations of linearly independent ones over a subring
that is a principal ideal domain. -/
theorem exists_linearIndependent_subring [IsPrincipalIdealRing O] {ι : Type*} [Finite ι]
    (a : ι → K) : ∃ (n : ℕ) (b : Fin n → K) (B : ι → Fin n → O), LinearIndependent O b ∧
      ∀ i, a i = ∑ j, B i j * b j := by
  let N := Submodule.span O (Set.range a)
  have : Module.Finite O N := Module.Finite.span_of_finite O (Set.finite_range a)
  let b := Module.finBasis O N
  refine ⟨_, fun j ↦ b j, fun i ↦ b.repr ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩,
    b.linearIndependent.map' N.subtype N.ker_subtype, fun i ↦ ?_⟩
  have h := congrArg N.subtype (b.sum_repr ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [map_sum] at h
  exact h.symm

variable {R F : Type*} [CommRing R] [CommRing F] {ι : R →+* F} {κ₀ : O →+* R} {κ : K →+* F}

variable (O κ) in
/-- The map `τ` is an extension of scalars from functions with values in `O` to functions with
values in `K`, up to torsion. -/
structure IsRationalization (p : ℕ) {M A : Type*} [AddCommGroup M] [AddCommGroup A] [Module R M]
    [Module F A] (τ : M →ₛₗ[ι] A) : Prop where
  exists_eq (x : A) : ∃ (n : ℕ) (a : Fin n → K) (t : Fin n → M), x = ∑ i, κ (a i) • τ (t i)
  exists_smul_eq_zero {n : ℕ} {a : Fin n → K} (ha : LinearIndependent O a) {t : Fin n → M}
    (h : ∑ i, κ (a i) • τ (t i) = 0) (i : Fin n) : ∃ k : ℕ, p ^ k • t i = 0

namespace IsRationalization

variable {p : ℕ} {M₁ M₂ M₃ A₁ A₂ A₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [Module R M₁] [Module R M₂] [Module R M₃]
  [Module F A₁] [Module F A₂] [Module F A₃] {τ₁ : M₁ →ₛₗ[ι] A₁} {τ₂ : M₂ →ₛₗ[ι] A₂}
  {τ₃ : M₃ →ₛₗ[ι] A₃} {d₁ : M₁ →ₗ[R] M₂} {d₂ : M₂ →ₗ[R] M₃} {e₁ : A₁ →ₗ[F] A₂} {e₂ : A₂ →ₗ[F] A₃}

/-- Combinations with constant coefficients in terms of other coefficients. -/
theorem sum_smul_eq (hκ : ∀ a : O, ι (κ₀ a) = κ a) {I J : Type*} [Fintype I] [Fintype J] {b : J → K}
    {B : I → J → O} (t : I → M₁) : ∑ i, κ (∑ j, B i j * b j) • τ₁ (t i) =
      ∑ j, κ (b j) • τ₁ (∑ i, κ₀ (B i j) • t i) := by
  simp only [map_sum, map_mul, map_smulₛₗ, hκ, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- If a power of `p`, which is invertible in the field, kills an element, so do all constants. -/
theorem smul_eq_zero {p : ℕ} (hp : (p : K) ≠ 0) (a : K) {x : A₁} {k : ℕ} (h : p ^ k • x = 0) :
    κ a • x = 0 := by
  have h₁ : κ a • x = κ (a / p ^ k) • p ^ k • x := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, Nat.cast_pow, ← map_natCast κ, ← map_pow, ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero k hp)]
  rw [h₁, h, smul_zero]

variable [IsPrincipalIdealRing O] (hκ : ∀ a : O, ι (κ₀ a) = κ a) (hp : (p : K) ≠ 0) {ϖ : O} {m : ℕ}
  {I : Type*} [Fintype I] {y : I → M₂}

include hκ

/-- An element is a combination with linearly independent constant coefficients. -/
theorem exists_eq_of_linearIndependent (h : IsRationalization O κ p τ₁) (x : A₁) :
    ∃ (n : ℕ) (a : Fin n → K) (t : Fin n → M₁), LinearIndependent O a ∧
      x = ∑ i, κ (a i) • τ₁ (t i) := by
  obtain ⟨n, a, t, rfl⟩ := h.exists_eq x
  obtain ⟨N, b, B, hb, hB⟩ := exists_linearIndependent_subring (O := O) a
  refine ⟨N, b, fun j ↦ ∑ i, κ₀ (B i j) • t i, hb, ?_⟩
  simp only [hB]
  exact sum_smul_eq hκ t

include hp

/-- Cocycles that are linearly independent in cohomology, up to torsion, stay so after extension of
scalars. -/
theorem eq_zero
    (h₀ : ∀ f : F, ∃ (n : ℕ) (a : Fin n → K) (g : Fin n → R), f = ∑ i, κ (a i) • ι (g i))
    (h₁ : IsRationalization O κ p τ₁) (h₂ : IsRationalization O κ p τ₂)
    (hd : ∀ x, e₁ (τ₁ x) = τ₂ (d₁ x))
    (hy : ∀ (c : I → R) (w : M₁), κ₀ ϖ ^ m • ∑ i, c i • y i = d₁ w → c = 0) {c : I → F} {w : A₁}
    (h : ∑ i, c i • τ₂ (y i) = e₁ w) : c = 0 := by
  choose n a g hg using fun i ↦ h₀ (c i)
  obtain ⟨n', a', t, rfl⟩ := h₁.exists_eq w
  obtain ⟨N, b, B, hb, hB⟩ := exists_linearIndependent_subring (O := O)
    (Sum.elim (fun j : Σ i, Fin (n i) ↦ a j.1 j.2) a')
  let g' (i : I) (l : Fin N) : R := ∑ j, κ₀ (B (.inl ⟨i, j⟩) l) • g i j
  let t' (l : Fin N) : M₁ := ∑ j, κ₀ (B (.inr j) l) • t j
  have hc i : c i = ∑ l, κ (b l) * ι (g' i l) := by
    rw [hg]
    refine Eq.trans ?_ (sum_smul_eq (τ₁ := ι.toSemilinearMap) hκ (g i))
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (κ · • _) (hB (.inl ⟨i, j⟩))
  have hw : ∑ j, κ (a' j) • τ₁ (t j) = ∑ l, κ (b l) • τ₁ (t' l) := by
    refine Eq.trans ?_ (sum_smul_eq hκ t)
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (κ · • _) (hB (.inr j))
  have h₃ : ∑ l, κ (b l) • τ₂ (∑ i, g' i l • y i - d₁ (t' l)) = 0 := by
    simp only [map_sub, map_sum, map_smulₛₗ, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
      smul_smul, ← hd]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← hc, ← map_smul, ← map_sum]
    rw [h, hw, sub_self]
  refine funext fun i ↦ (hc i).trans (Finset.sum_eq_zero fun l _ ↦ ?_)
  obtain ⟨k, hk⟩ := h₂.exists_smul_eq_zero hb h₃ l
  refine smul_eq_zero (κ := κ) hp (b l) (x := ι (g' i l)) (k := k) ?_
  rw [← map_nsmul, ← map_zero ι]
  refine congrArg ι (congrFun (hy (fun i ↦ p ^ k • g' i l) (κ₀ ϖ ^ m • p ^ k • t' l) ?_) i)
  rw [map_smul, map_nsmul, ← sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hk)]
  simp only [smul_assoc, Finset.smul_sum]

/-- Cocycles that generate the cohomology, up to torsion, do so after extension of scalars. -/
theorem exists_eq_add (h₂ : IsRationalization O κ p τ₂) (h₃ : IsRationalization O κ p τ₃)
    (hd : ∀ x, e₁ (τ₁ x) = τ₂ (d₁ x)) (hd' : ∀ x, e₂ (τ₂ x) = τ₃ (d₂ x)) (hϖ : ϖ ≠ 0)
    (hy : ∀ x, d₂ x = 0 → ∃ (c : I → R) (w : M₁), κ₀ ϖ ^ m • x = ∑ i, c i • y i + d₁ w) {x : A₂}
    (hx : e₂ x = 0) : ∃ (c : I → F) (w : A₁), x = ∑ i, c i • τ₂ (y i) + e₁ w := by
  suffices h : x ∈ Submodule.span F (Set.range fun i ↦ τ₂ (y i)) ⊔ LinearMap.range e₁ by
    obtain ⟨_, hv, _, ⟨w, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv
    exact ⟨c, w, h.symm⟩
  obtain ⟨n, a, t, ha, rfl⟩ := h₂.exists_eq_of_linearIndependent hκ x
  simp only [map_sum, map_smul, hd'] at hx
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  obtain ⟨k, hk⟩ := h₃.exists_smul_eq_zero ha hx l
  obtain ⟨c, w, hcw⟩ := hy (p ^ k • t l) ((map_nsmul d₂ _ _).trans hk)
  have hϖ' : (ϖ : K) ≠ 0 := fun h ↦ hϖ (Subtype.ext h)
  have h : κ (a l) • τ₂ (t l) = κ (a l / (ϖ ^ m * p ^ k)) • τ₂ (κ₀ ϖ ^ m • p ^ k • t l) := by
    rw [map_smulₛₗ, map_nsmul, map_pow, hκ, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul,
      Nat.cast_pow, ← map_natCast κ, ← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero m hϖ') (pow_ne_zero k hp))]
  rw [h, hcw, map_add, ← hd, map_sum]
  simp only [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.mem_sup_left (sum_mem fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (Submodule.mem_sup_right ⟨_, rfl⟩))

end IsRationalization

end ComparisonTheorems.GeometricCanonicalBasis
