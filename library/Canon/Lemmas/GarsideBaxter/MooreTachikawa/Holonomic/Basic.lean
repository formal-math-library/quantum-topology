/-
Poisson algebras whose tangent vectors are Hamiltonian over every residue field.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.TangentVector
import Canon.RingTheory.Poisson.TensorProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.FiniteType

/-!
# Holonomic Poisson algebras

At a point with values in an algebraically closed field `K` a tangent vector that kills the
functions vanishing at the point is tangent to the closed subvariety of which the point is
generic.  A Poisson algebra is holonomic when all these vectors are combinations over `K` of
Hamiltonian ones.  For finitely many symplectic leaves this is the case; it passes to products,
and it is what makes a bracket nondegenerate at the smooth points.

## Main definitions

* `GarsideBaxter.MooreTachikawa.IsHolonomic P`: the property.

## Main results

* `GarsideBaxter.MooreTachikawa.IsHolonomic.tensorProduct`: products of holonomic algebras.
* `GarsideBaxter.MooreTachikawa.isHolonomic_of_sum_mul`: the criterion by covectors.
* `GarsideBaxter.MooreTachikawa.isHolonomic_of_bracket_eq`: generators with dual Hamiltonians.
-/

noncomputable section

open TensorProduct

namespace GarsideBaxter.MooreTachikawa

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- At every point with values in an algebraically closed field the tangent vectors that kill the
functions vanishing there are combinations of Hamiltonian vectors. -/
def IsHolonomic (P : PoissonAlgebra ℂ A) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (φ : A →ₐ[ℂ] K) (δ : A →ₗ[ℂ] K),
    IsTangentAt φ δ → (∀ a, φ a = 0 → δ a = 0) →
      δ ∈ Submodule.span K (Set.range fun h ↦ φ.toLinearMap ∘ₗ P.bracket h)

variable {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}

/-- A covector killed by all Hamiltonian vectors kills the tangent vectors. -/
theorem IsHolonomic.sum_mul_eq_zero (hP : IsHolonomic P) {K : Type} [Field K] [Algebra ℂ K]
    [IsAlgClosed K] {φ : A →ₐ[ℂ] K} {δ : A →ₗ[ℂ] K} (hδ : IsTangentAt φ δ)
    (hker : ∀ a, φ a = 0 → δ a = 0) {ι : Type} [Fintype ι] {c : ι → K} {x : ι → A}
    (hc : ∀ h, ∑ i, c i * φ (P.bracket h (x i)) = 0) : ∑ i, c i * δ (x i) = 0 := by
  have hmem := hP K φ δ hδ hker
  clear hδ hker
  induction hmem using Submodule.span_induction with
  | mem v hv => obtain ⟨h, rfl⟩ := hv; exact hc h
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
  | smul t v _ hv =>
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_left_comm _ t, ← Finset.mul_sum, hv, mul_zero]

/-- The criterion by covectors on finitely many generators. -/
theorem isHolonomic_of_sum_mul [Algebra.FiniteType ℂ A]
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (φ : A →ₐ[ℂ] K) (δ : A →ₗ[ℂ] K),
      IsTangentAt φ δ → (∀ a, φ a = 0 → δ a = 0) → ∀ (s : Finset A) (c : s → K),
        (∀ h, ∑ i, c i * φ (P.bracket h i) = 0) → ∑ i, c i * δ i = 0) :
    IsHolonomic P := by
  classical
  intro K _ _ _ φ δ hδ hker
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let ev : (A →ₗ[ℂ] K) →ₗ[K] (s → K) := LinearMap.pi fun i ↦
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let W := Submodule.span K (Set.range fun h ↦ φ.toLinearMap ∘ₗ P.bracket h)
  have hW : ∀ w ∈ W, IsTangentAt φ w := fun w ↦ isTangentAt_of_mem_span
  have hmem : ev δ ∈ W.map ev := by
    by_contra hn
    obtain ⟨f, hf, hfW⟩ := (W.map ev).exists_le_ker_of_notMem hn
    refine hf ?_
    have hsum : ∀ u : s → K, f u = ∑ i, f (Pi.single i 1) * u i := fun u ↦ by
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [map_sum, mul_comm]
    rw [hsum]
    exact h K φ δ hδ hker s _ fun a ↦ (hsum _).symm.trans
      (hfW ⟨_, Submodule.subset_span ⟨a, rfl⟩, rfl⟩)
  obtain ⟨w, hw, hwe⟩ := hmem
  rwa [hδ.eq_of_adjoin (hW w hw) hs fun a ha ↦ (congrFun hwe ⟨a, ha⟩).symm]

/-- Generators with Hamiltonians dual to them make an algebra holonomic. -/
theorem isHolonomic_of_bracket_eq {ι : Type} [Fintype ι] [DecidableEq ι] {x h : ι → A}
    (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (hhx : ∀ i j, P.bracket (h i) (x j) = if i = j then 1 else 0) : IsHolonomic P := by
  intro K _ _ _ φ δ hδ _
  have key : δ = ∑ i, δ (x i) • (φ.toLinearMap ∘ₗ P.bracket (h i)) := by
    refine hδ.eq_of_adjoin (fun a b ↦ ?_) hx ?_
    · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, P.leibniz, map_add, map_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rintro _ ⟨j, rfl⟩
      simp [hhx, apply_ite φ]
  rw [key]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A product of holonomic algebras is holonomic. -/
theorem IsHolonomic.tensorProduct (hP : IsHolonomic P) (hQ : IsHolonomic Q) :
    IsHolonomic (P.tensorProduct Q) := by
  intro K _ _ _ φ δ hδ hker
  let inl : A →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.includeLeft
  let inr : B →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.includeRight
  let V : Submodule K (A ⊗[ℂ] B →ₗ[ℂ] K) :=
    Submodule.span K (Set.range fun h ↦ φ.toLinearMap ∘ₗ (P.tensorProduct Q).bracket h)
  let L : (A →ₗ[ℂ] K) →ₗ[K] A ⊗[ℂ] B →ₗ[ℂ] K :=
    { toFun := fun v ↦ LinearMap.mul' ℂ K ∘ₗ TensorProduct.map v (φ.comp inr).toLinearMap
      map_add' := fun u v ↦ by ext a b; simp [add_mul]
      map_smul' := fun t v ↦ by ext a b; simp [mul_assoc] }
  let R : (B →ₗ[ℂ] K) →ₗ[K] A ⊗[ℂ] B →ₗ[ℂ] K :=
    { toFun := fun v ↦ LinearMap.mul' ℂ K ∘ₗ TensorProduct.map (φ.comp inl).toLinearMap v
      map_add' := fun u v ↦ by ext a b; simp [mul_add]
      map_smul' := fun t v ↦ by ext a b; simp [mul_left_comm] }
  have hφ : ∀ a b, φ (a ⊗ₜ b) = φ (inl a) * φ (inr b) := fun a b ↦ by
    rw [← map_mul]
    simp [inl, inr]
  have hPone : ∀ a, P.bracket 1 a = 0 := fun a ↦ by
    simpa using P.bracket_skew_and_leibniz.2 1 1 a
  have hQone : ∀ b, Q.bracket 1 b = 0 := fun b ↦ by
    simpa using Q.bracket_skew_and_leibniz.2 1 1 b
  have hL : (Submodule.span K (Set.range fun h ↦ (φ.comp inl).toLinearMap ∘ₗ P.bracket h)).map L ≤
      V := by
    rw [Submodule.map_span_le]
    rintro _ ⟨h, rfl⟩
    refine Submodule.subset_span ⟨inl h, TensorProduct.ext' fun a b ↦ ?_⟩
    simp [L, inl, hQone, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul]
    exact hφ _ _
  have hR : (Submodule.span K (Set.range fun h ↦ (φ.comp inr).toLinearMap ∘ₗ Q.bracket h)).map R ≤
      V := by
    rw [Submodule.map_span_le]
    rintro _ ⟨h, rfl⟩
    refine Submodule.subset_span ⟨inr h, TensorProduct.ext' fun a b ↦ ?_⟩
    simp [R, inr, hPone, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul]
    exact hφ _ _
  have h₁ := hP K (φ.comp inl) (δ ∘ₗ inl.toLinearMap) (fun a b ↦ by simpa using hδ (inl a) (inl b))
    fun a ha ↦ hker _ ha
  have h₂ := hQ K (φ.comp inr) (δ ∘ₗ inr.toLinearMap) (fun a b ↦ by simpa using hδ (inr a) (inr b))
    fun b hb ↦ hker _ hb
  have key : δ = L (δ ∘ₗ inl.toLinearMap) + R (δ ∘ₗ inr.toLinearMap) :=
    TensorProduct.ext' fun a b ↦ by
      rw [show a ⊗ₜ[ℂ] b = inl a * inr b by simp [inl, inr], hδ]
      simp [L, R, inl, inr, add_comm]
  rw [key]
  exact V.add_mem (hL ⟨_, h₁, rfl⟩) (hR ⟨_, h₂, rfl⟩)

end GarsideBaxter.MooreTachikawa
