/-
The centraliser of a generic element of a semisimple Lie algebra as a closed torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Semisimple
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Centralisers of generic elements

Let `G = Spec A` be a connected group with semisimple Lie algebra.  Outside the zeros of an
invariant polynomial function, the invariants determine an element of `Lie G` up to conjugacy, and
the points of `G` that fix it are those of a closed torus, a conjugate of a maximal torus.

## Main results

* `CurveTorsor.exists_invariant_torus`: the statement above.
-/

noncomputable section

open WithConv Module HopfAlgebra FurtherTheory

universe u

namespace CurveTorsor

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type u} [Field Ω] {A : Type u} [CommRing A] [HopfAlgebra Ω A] {X : Type u}
  [AddCommGroup X]

/-- The points of a torus moved by a conjugation are the conjugate points. -/
theorem torusPointHom_comp_pointConjugationEquiv (φ : A →ₐc[Ω] AddMonoidAlgebra Ω X)
    (g : WithConv (A →ₐ[Ω] Ω)) (t : WithConv (AddMonoidAlgebra Ω X →ₐ[Ω] Ω)) :
    torusPointHom (φ.comp (pointConjugationEquiv g.ofConv : A →ₐc[Ω] A)) t =
      g * torusPointHom φ t * g⁻¹ :=
  ofConv_injective (AlgHom.ext fun f ↦ (apply_conj g (torusPointHom φ t) f).symm)

/-- Polynomial functions on a vector space over an infinite field have no zero divisors. -/
theorem mul_ne_zero_of_mem_polynomialFunctions [Infinite Ω] {V : Type*} [AddCommGroup V]
    [Module Ω V] [FiniteDimensional Ω V] {f g : V → Ω} (hf : f ∈ polynomialFunctions Ω V)
    (hg : g ∈ polynomialFunctions Ω V) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) : f * g ≠ 0 := by
  let b := Module.finBasis Ω V
  obtain ⟨D, rfl⟩ := b.exists_polynomialFunctionHom_eq hf
  obtain ⟨E, rfl⟩ := b.exists_polynomialFunctionHom_eq hg
  rw [← map_mul, (map_ne_zero_iff _ b.polynomialFunctionHom_injective)]
  exact mul_ne_zero (fun h ↦ hf₀ (h ▸ map_zero _)) fun h ↦ hg₀ (h ▸ map_zero _)

variable [IsAlgClosed Ω] [CharZero Ω] [Algebra.FiniteType Ω A] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {φ : A →ₐc[Ω] AddMonoidAlgebra Ω X} {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F in
/-- Outside the zeros of an invariant function every element is conjugate to one of the Lie algebra
of the torus that no root kills and no nontrivial element of the Weyl group fixes. -/
theorem exists_invariant_conjugate [LieAlgebra.IsKilling Ω (PointDerivation Ω A)] :
    ∃ δ ∈ (lieAdjointRepresentation Ω A).polynomialInvariantFunctions, δ ≠ 0 ∧ ∀ x, δ x ≠ 0 →
      ∃ g h, lieAdjointRepresentation Ω A g x = PointDerivation.map φ h ∧
        (∀ i, characterDifferential (R.root i) h ≠ 0) ∧
        ∀ σ ∈ torusWeylGroup φ, σ h = h → σ = 1 := by
  have := finite_torusWeylGroup F.surjective
  obtain ⟨δ₁, hδ₁, hδ₁0, hreg⟩ := exists_invariant_isRegular (k := Ω) (H := A)
  obtain ⟨e, he, -⟩ := F.exists_restrictionEquiv
  obtain ⟨ψ, hψ, hψ0, hψv⟩ := exists_invariant_free (W := torusWeylGroup φ)
    (μ := fun i ↦ characterDifferential (k := Ω) (R.root i)) fun i h ↦
      two_ne_zero ((characterDifferential_root_coroot Ω R i).symm.trans (LinearMap.congr_fun h _))
  set δ₂ := e.symm ⟨ψ, hψ⟩
  have hδ₂ : ∀ h, δ₂.1 (PointDerivation.map φ h) = ψ h := fun h ↦ by
    rw [← he, AlgEquiv.apply_symm_apply]
  refine ⟨δ₁ * δ₂.1, mul_mem hδ₁ δ₂.2, mul_ne_zero_of_mem_polynomialFunctions hδ₁.1 δ₂.2.1 hδ₁0
    fun h0 ↦ hψ0 (funext fun h ↦ ?_), fun x hx ↦ ?_⟩
  · rw [← hδ₂, h0]
    rfl
  · obtain ⟨hx₁, hx₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨g, h, hg⟩ := exists_apply_mem_of_isRegular (ρ := lieAdjointRepresentation Ω A)
      hasExponentials_adjointRepresentation
      (fun g : WithConv (A →ₐ[Ω] Ω) ↦ PointDerivation.adjoint_bracket g.ofConv) F.isRootSpanned
      ((hreg x).1 hx₁)
    have hg' : lieAdjointRepresentation Ω A g x = PointDerivation.map φ h := hg.symm
    exact ⟨g, h, hg', hψv h (by rwa [← hδ₂, ← hg', δ₂.2.2])⟩

/-- **Generic elements.**  Outside the zeros of an invariant function the invariants determine an
element up to conjugacy, and the points that fix it are those of a closed torus. -/
theorem exists_invariant_torus (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (A : Type u)
    [CommRing A] [HopfAlgebra Ω A] [Algebra.FiniteType Ω A] [ConnectedSpace (PrimeSpectrum A)]
    [LieAlgebra.IsKilling Ω (PointDerivation Ω A)] :
    ∃ δ ∈ (lieAdjointRepresentation Ω A).polynomialInvariantFunctions, δ ≠ 0 ∧ ∀ x, δ x ≠ 0 →
      (∀ y, (∀ f ∈ (lieAdjointRepresentation Ω A).polynomialInvariantFunctions, f x = f y) →
        ∃ g, lieAdjointRepresentation Ω A g x = y) ∧
      ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
        (φ : A →ₐc[Ω] AddMonoidAlgebra Ω X), Function.Surjective φ ∧
        ∀ z, lieAdjointRepresentation Ω A z x = x ↔ z ∈ Set.range (torusPointHom φ) := by
  have hA : IsReductive Ω A := isReductive_of_isSemisimple
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hA.exists_pinning
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hA.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hA.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨δ₁, hδ₁, hδ₁0, h₁⟩ := exists_invariant_generic F
  obtain ⟨δ₂, hδ₂, hδ₂0, h₂⟩ := exists_invariant_conjugate F
  refine ⟨δ₁ * δ₂, mul_mem hδ₁ hδ₂,
    mul_ne_zero_of_mem_polynomialFunctions hδ₁.1 hδ₂.1 hδ₁0 hδ₂0, fun x hx ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := mul_ne_zero_iff.1 hx
  refine ⟨(h₁ x hx₁).1, X, ‹_›, ‹_›, ‹_›, ?_⟩
  obtain ⟨g, h, hg, hroot, hW⟩ := h₂ x hx₂
  have hxg : lieAdjointRepresentation Ω A g⁻¹ (PointDerivation.map P.torus h) = x := by
    rw [← hg, Representation.inv_self_apply]
  refine ⟨P.torus.comp (pointConjugationEquiv g⁻¹.ofConv : A →ₐc[Ω] A),
    P.torus_surjective.comp (pointConjugationEquiv g⁻¹.ofConv).surjective,
    fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := mem_range_torusPointHom_of_apply_eq F hroot hW (z := g * z * g⁻¹) (by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hxg, hz, hg])
    refine ⟨t, ?_⟩
    rw [torusPointHom_comp_pointConjugationEquiv, ht]
    group
  · rintro ⟨t, rfl⟩
    rw [torusPointHom_comp_pointConjugationEquiv, inv_inv, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hg]
    refine (congrArg _ ?_).trans hxg
    exact adjoint_comp_map_eq_self t.ofConv h

end CurveTorsor

end
