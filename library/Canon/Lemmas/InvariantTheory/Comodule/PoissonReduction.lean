/-
Poisson reduction by a moment map for a coaction with a normalised integral.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Finiteness
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.InvariantTheory.Comodule.Reduction

/-!
# Hamiltonian reduction of a Poisson comodule algebra

Let a bialgebra with a normalised integral coact on a Poisson algebra `A`, preserving the
bracket, and let a family `μ` in `A` span a stable submodule, each member bracketing as an
infinitesimal action.  Then the invariants of `A ⧸ (μ)` are finitely generated when `A` is, they
are the image of the invariants of `A`, and they carry the bracket induced from `A`.

## Main results

* `RightComodule.exists_poisson_reduction`: the reduced Poisson algebra.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k H A ι : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]

/-- Hamiltonian reduction: the invariants of the zero fibre are finitely generated, are the
image of the invariants, and inherit the bracket. -/
theorem exists_poisson_reduction {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    [Algebra.FiniteType k A] (br : PoissonAlgebra k A)
    (hbr : ∀ a b, P.coact (br.bracket a b) =
      TensorProduct.map (TensorProduct.lift br.bracket) (LinearMap.mul' k H)
        (TensorProduct.tensorTensorTensorComm k A H A H (P.coact a ⊗ₜ P.coact b)))
    (m : ι → A) (ξ : ι → H →ₗ[k] k) (hξ : ∀ i, IsPointDerivation (ξ i))
    (hmom : ∀ i a, br.bracket (m i) a = P.infinitesimal (ξ i) a)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {I : Ideal A} (hIeq : I = Ideal.span (Set.range m))
    (hI : P.IsStable (I.restrictScalars k)) :
    (hP.isAlgebraCoaction_quotient I hI).invariantSubalgebra.FG ∧
      (∀ x ∈ (hP.quotient I hI).invariants, ∃ a ∈ P.invariants, Ideal.Quotient.mk I a = x) ∧
      ∃ Q : PoissonAlgebra k (hP.isAlgebraCoaction_quotient I hI).invariantSubalgebra,
        ∀ (x y : (hP.isAlgebraCoaction_quotient I hI).invariantSubalgebra),
          ∀ a ∈ P.invariants, ∀ b ∈ P.invariants,
          Ideal.Quotient.mk I a = (x : A ⧸ I) → Ideal.Quotient.mk I b = (y : A ⧸ I) →
            Ideal.Quotient.mk I (br.bracket a b) = Q.bracket x y := by
  have hQ := hP.isAlgebraCoaction_quotient I hI
  have hsurj : ∀ x ∈ (hP.quotient I hI).invariants, ∃ a ∈ P.invariants,
      Ideal.Quotient.mk I a = x := fun x hx ↦
    (hP.isEquivariant_mk I hI).exists_invariant_preimage hμ Ideal.Quotient.mk_surjective hx
  have hFT : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  refine ⟨fg_invariantSubalgebra hQ hμ, hsurj, ?_⟩
  let π : hP.invariantSubalgebra →ₐ[k]
      (hP.isAlgebraCoaction_quotient I hI).invariantSubalgebra :=
    ((Ideal.Quotient.mkₐ k I).comp hP.invariantSubalgebra.val).codRestrict _
      fun a ↦ (hP.isEquivariant_mk I hI).map_mem_invariants a.2
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨a, ha, hax⟩ := hsurj x x.2
    exact ⟨⟨a, ha⟩, Subtype.ext hax⟩
  obtain ⟨Q, hQeq⟩ := br.exists_mapOfSurjective hP.invariantSubalgebra
    (fun a ha b hb ↦ bracket_mem_invariants br hbr ha hb) π hπ fun a b hb ↦ by
      refine Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
      have hbI : (b : A) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hb)
      rw [hIeq] at hbI ⊢
      refine br.bracket_mem_span ?_ hbI
      rintro _ ⟨i, rfl⟩
      rw [br.bracket_swap, hmom, P.infinitesimal_of_mem_invariants (hξ i) a.2, neg_zero]
      exact Ideal.zero_mem _
  refine ⟨Q, fun x y a ha b hb hax hby ↦ ?_⟩
  have := congrArg Subtype.val (hQeq ⟨a, ha⟩ ⟨b, hb⟩)
  rw [show π ⟨a, ha⟩ = x from Subtype.ext hax, show π ⟨b, hb⟩ = y from Subtype.ext hby] at this
  exact this.symm

end RightComodule
