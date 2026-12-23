import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.RingTheory.Derivation.Basic

/-!
# Functionals on the overlap of two charts

Let `ρ` be a residue on the forms `W` of the overlap `A` of two charts with coordinate `t`: it
identifies bounded functionals on `A` with forms, the forms of each chart are orthogonal to its
functions and exact forms have residue zero.  A functional on a module `M` of the overlap that
vanishes on the modules of both charts is then the residue of a linear map from `M` to the forms,
and it kills the image of a connection exactly when that map is horizontal.

## Main definitions

* `DeRhamPairing.IsResidue`.

## Main results

* `DeRhamPairing.existsUnique_linearMap`: functionals are residues of maps to the forms.
* `DeRhamPairing.eq_D_of_residue_eq_zero`: horizontality.
-/

namespace DeRhamPairing

variable {R A W : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup W] [Module A W]
  [Module R W]

/-- A residue for the overlap of two charts. -/
structure IsResidue (A₀ A₁ : Subalgebra R A) (W₀ W₁ : Submodule R W) (t : Aˣ)
    (d : Derivation R A W) (ρ : W →ₗ[R] R) : Prop where
  /-- Only zero is orthogonal to all functions. -/
  nondegenerate : ∀ w, (∀ a : A, ρ (a • w) = 0) → w = 0
  /-- A functional vanishing far out along `t` is a residue. -/
  exists_rep : ∀ f : A →ₗ[R] R,
    (∀ a, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ |i| → f (((t ^ i : Aˣ) : A) * a) = 0) →
      ∃ w, ∀ a, f a = ρ (a • w)
  /-- The forms of the first chart are the orthogonal of its functions. -/
  perp₀ : ∀ w, (∀ a ∈ A₀, ρ (a • w) = 0) ↔ w ∈ W₀
  /-- The forms of the second chart are the orthogonal of its functions. -/
  perp₁ : ∀ w, (∀ a ∈ A₁, ρ (a • w) = 0) ↔ w ∈ W₁
  /-- Exact forms have no residue. -/
  exact : ∀ a, ρ (d a) = 0

variable {A₀ A₁ : Subalgebra R A} {W₀ W₁ : Submodule R W} {t : Aˣ} {d : Derivation R A W}
  {ρ : W →ₗ[R] R} {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

omit [Module R M] [IsScalarTower R A M] in
/-- Maps to the forms with the same residue are equal. -/
theorem linearMap_ext (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ) {ψ ψ' : M →ₗ[A] W}
    (h : ∀ m, ρ (ψ m) = ρ (ψ' m)) : ψ = ψ' :=
  LinearMap.ext fun m => sub_eq_zero.1 <| hρ.nondegenerate _ fun a => by
    rw [smul_sub, ← map_smul, ← map_smul, map_sub, h, sub_self]

/-- **A functional vanishing on both charts is the residue of a map to the forms.** -/
theorem existsUnique_linearMap (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ) {M₀ M₁ : Submodule R M}
    (hloc₀ : ∀ m : M, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ i : Aˣ) : A) • m ∈ M₀)
    (hloc₁ : ∀ m : M, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ (-i) : Aˣ) : A) • m ∈ M₁)
    (μ : M →ₗ[R] R) (h₀ : ∀ m ∈ M₀, μ m = 0) (h₁ : ∀ m ∈ M₁, μ m = 0) :
    ∃! ψ : M →ₗ[A] W, ∀ m, μ m = ρ (ψ m) := by
  have hb : ∀ (m : M) (a : A), ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ |i| →
      μ ((((t ^ i : Aˣ) : A) * a) • m) = 0 := fun m a => by
    obtain ⟨N, hN⟩ := hloc₀ (a • m)
    obtain ⟨N', hN'⟩ := hloc₁ (a • m)
    refine ⟨max N N', fun i hi => ?_⟩
    rw [mul_smul]
    rcases le_total 0 i with h | h
    · rw [abs_of_nonneg h] at hi
      exact h₀ _ (hN i (le_trans (by simp) hi))
    · rw [abs_of_nonpos h] at hi
      have := h₁ _ (hN' (-i) (le_trans (by simp) hi))
      rwa [neg_neg] at this
  choose w hw using fun m => hρ.exists_rep
    (μ ∘ₗ ((LinearMap.toSpanSingleton A M m).restrictScalars R)) (hb m)
  have hw' : ∀ m a, μ (a • m) = ρ (a • w m) := hw
  let ψ : M →ₗ[A] W :=
    { toFun := w
      map_add' := fun m n => sub_eq_zero.1 <| hρ.nondegenerate _ fun a => by
        rw [smul_sub, smul_add, map_sub, map_add, ← hw', ← hw', ← hw', smul_add, map_add, sub_self]
      map_smul' := fun b m => sub_eq_zero.1 <| hρ.nondegenerate _ fun a => by
        rw [RingHom.id_apply, smul_sub, smul_smul, map_sub, ← hw', ← hw', smul_smul, sub_self] }
  have hψ : ∀ m, μ m = ρ (ψ m) := fun m => by
    have := hw' m 1
    rwa [one_smul, one_smul] at this
  exact ⟨ψ, hψ, fun ψ' hψ' => linearMap_ext hρ fun m => (hψ' m).symm.trans (hψ m)⟩

omit [IsScalarTower R A M] in
/-- The map of a functional vanishing on a chart sends it to the forms of the chart. -/
theorem mem_forms₀ (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ) {M₀ : Submodule R M}
    (hM₀ : ∀ a ∈ A₀, ∀ m ∈ M₀, a • m ∈ M₀) {ψ : M →ₗ[A] W} (h₀ : ∀ m ∈ M₀, ρ (ψ m) = 0)
    {m : M} (hm : m ∈ M₀) : ψ m ∈ W₀ :=
  (hρ.perp₀ _).1 fun a ha => by rw [← map_smul]; exact h₀ _ (hM₀ a ha m hm)

omit [IsScalarTower R A M] in
/-- The map of a functional vanishing on a chart sends it to the forms of the chart. -/
theorem mem_forms₁ (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ) {M₁ : Submodule R M}
    (hM₁ : ∀ a ∈ A₁, ∀ m ∈ M₁, a • m ∈ M₁) {ψ : M →ₗ[A] W} (h₁ : ∀ m ∈ M₁, ρ (ψ m) = 0)
    {m : M} (hm : m ∈ M₁) : ψ m ∈ W₁ :=
  (hρ.perp₁ _).1 fun a ha => by rw [← map_smul]; exact h₁ _ (hM₁ a ha m hm)

variable {E : Type*} [AddCommGroup E] [Module A E]

omit [Module R M] [IsScalarTower R A M] in
/-- **A map with the Leibniz rule of a connection and no residues is exact.** -/
theorem eq_D_of_residue_eq_zero (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ) (σ : E →ₗ[A] A) (Φ : E →+ W)
    (hΦ : ∀ (a : A) e, Φ (a • e) = a • Φ e + σ e • d a) (h : ∀ e, ρ (Φ e) = 0) (e : E) :
    Φ e = d (σ e) := by
  refine sub_eq_zero.1 <| hρ.nondegenerate _ fun a => ?_
  have h1 := h (a • e)
  rw [hΦ, map_add] at h1
  have h2 := hρ.exact (a * σ e)
  rw [Derivation.leibniz, map_add] at h2
  rw [smul_sub, map_sub, sub_eq_zero]
  exact add_right_cancel (h1.trans h2.symm)

end DeRhamPairing
