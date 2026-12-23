import Canon.Lemmas.LanglandsTheory.LoopFamilies.Grassmannian
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension

/-!
# Families of loops in a fibre of convolution

A loop over a reduced algebra of finite type whose classes at the rational points lie in a fibre of
convolution, each class attained finitely often, makes the algebra of at most half the dimension
`⟨2ρ, a + c - ν⟩`, for a fibre over a point of position `ν`.

## Main results

* `LanglandsTheory.LoopFamilies.exists_ringKrullDim_le_fibre`: families in a fibre of convolution.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace HopfAlgebra

attribute [local instance] zariskiTopologyPoints

namespace LanglandsTheory.LoopFamilies

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (hG : IsReductive k H)
include hG

variable {B : CommAlgCat.{u} k} [Algebra.FiniteType k B] [IsReduced B]

/-- **Semismallness on families.** A family of loops `g` over `Gr^a` with `g⁻¹ g₀` over `Gr^c`,
for a fixed `g₀` over `Gr^ν`, is empty or has dimension at most half of `⟨2ρ, a + c - ν⟩`. -/
theorem exists_ringKrullDim_le_fibre [Nontrivial B] {a c ν : Λ →+ ℤ} (ha : P.IsDominant a)
    (hc : P.IsDominant c) (hν : P.IsDominant ν) {g₀ : LoopGroup k H k}
    (hg₀ : loopQuotientPoint k H (CommAlgCat.of k k) g₀ ∈ P.arcOrbit ν) (g : LoopGroup k H B)
    (hga : ∀ z : B ⟶ CommAlgCat.of k k,
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z g) ∈ P.arcOrbit a)
    (hgc : ∀ (z : B ⟶ CommAlgCat.of k k) (x : LoopGroup k H k),
      x = (loopGroupPresheaf k H).map z g →
        loopQuotientPoint k H (CommAlgCat.of k k) (x⁻¹ * g₀) ∈ P.arcOrbit c)
    (hfin : ∀ s ∈ P.arcOrbit a, {z : B ⟶ CommAlgCat.of k k |
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z g) = s}.Finite) :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim B ≤ d := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let z₀ : B ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (((AlgEquiv.ofBijective
    (Algebra.ofId k (B ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom).comp
      (Ideal.Quotient.mkₐ k m))
  obtain ⟨d, hd, hdim⟩ := LanglandsSatake.exists_dimension_convolutionFibre P hG ha hc hν hg₀
    ⟨_, hga z₀, hgc z₀ _ rfl⟩
  refine ⟨d, hd, (ringKrullDim_le_of_isLocallyClosed P hG ha ?_
    (LanglandsSatake.isLocallyClosed_convolutionFibre P hG (m := c) ha g₀) g
    (fun z => ⟨_, ⟨hga z, hgc z _ rfl⟩, rfl⟩) fun s hs => hfin s ?_).trans hdim⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact subset_closure hx.1
  · obtain ⟨x, hx, rfl⟩ := hs
    exact hx.1

end LanglandsTheory.LoopFamilies

end
