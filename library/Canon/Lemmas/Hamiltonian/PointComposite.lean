/-
Composites of points over the trivial group.
-/
import Canon.Lemmas.Hamiltonian.Point

/-!
# Composites of points

Over the trivial group there is no moment map, so two points compose to a point.

## Main results

* `HamiltonianWitness.eq_zero_of_mem_momentIdeal`: the moment ideal vanishes.
* `HamiltonianWitness.bijective_of_isCompositeAt`: a composite of points is a point.
-/

noncomputable section

open TensorProduct

namespace HamiltonianWitness

variable {ι κ μ : Type}
  {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ trivialGroup}
  {Y : HamiltonianAlgebra fun _ : κ ⊕ μ ↦ trivialGroup}
  {Z : HamiltonianAlgebra fun _ : ι ⊕ μ ↦ trivialGroup}

/-- Over the trivial group the moment ideal vanishes. -/
theorem eq_zero_of_mem_momentIdeal {x : X.carrier ⊗[ℂ] Y.carrier}
    (hx : x ∈ HamiltonianAlgebra.momentIdeal X.split Y.split) : x = 0 := by
  refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) hx)
  rintro _ ⟨⟨b, ξ⟩, rfl⟩
  refine Ideal.mem_bot.2 ?_
  obtain rfl : ξ = 0 := eq_zero_of_trivialGroup ξ
  change (X.action (.inr b)).comoment 0 ⊗ₜ[ℂ] (1 : Y.carrier) +
    (1 : X.carrier) ⊗ₜ[ℂ] (Y.action (.inl b)).comoment 0 = 0
  rw [map_zero, map_zero, zero_tmul, tmul_zero, add_zero]

/-- Over the trivial group the reduced zero locus of two points is everything. -/
theorem eq_zero_of_mem_radical (hX : Function.Bijective (algebraMap ℂ X.carrier))
    (hY : Function.Bijective (algebraMap ℂ Y.carrier)) {x : X.carrier ⊗[ℂ] Y.carrier}
    (hx : x ∈ (HamiltonianAlgebra.momentIdeal X.split Y.split).radical) : x = 0 := by
  obtain ⟨n, hn⟩ := hx
  have h0 : x ^ n = 0 := eq_zero_of_mem_momentIdeal hn
  let E : ℂ ≃ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
    (Algebra.TensorProduct.rid ℂ ℂ ℂ).symm.trans (Algebra.TensorProduct.congr
      (AlgEquiv.ofBijective (Algebra.ofId ℂ X.carrier) hX)
      (AlgEquiv.ofBijective (Algebra.ofId ℂ Y.carrier) hY))
  obtain ⟨r, rfl⟩ := E.surjective x
  have hr : r ^ n = 0 := E.injective ((map_pow E r n).trans (h0.trans (map_zero E).symm))
  exact (congrArg E (eq_zero_of_pow_eq_zero hr)).trans (map_zero E)

/-- A composite of two points at the zero ideal is a point: this is so for every quotient `π` of the
functions invariant modulo this ideal, whatever more `P` asks of `π`. -/
theorem bijective_of_isCompositeAt {I : Ideal (X.split.carrier ⊗[ℂ] Y.split.carrier)}
    {P : (HamiltonianAlgebra.invariantsModulo X.split Y.split I →ₐ[ℂ] Z.split.carrier) → Prop}
    (h : ∃ π : HamiltonianAlgebra.invariantsModulo X.split Y.split I →ₐ[ℂ] Z.split.carrier,
      Function.Surjective π ∧
        (∀ z, π z = 0 ↔ (z : X.split.carrier ⊗[ℂ] Y.split.carrier) ∈ I) ∧ P π)
    (hX : Function.Bijective (algebraMap ℂ X.carrier))
    (hY : Function.Bijective (algebraMap ℂ Y.carrier))
    (hI : ∀ x : X.carrier ⊗[ℂ] Y.carrier, x ∈ I → x = 0) :
    Function.Bijective (algebraMap ℂ Z.carrier) := by
  obtain ⟨π, hπ, hker, -⟩ := h
  let E : ℂ ≃ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
    (Algebra.TensorProduct.rid ℂ ℂ ℂ).symm.trans (Algebra.TensorProduct.congr
      (AlgEquiv.ofBijective (Algebra.ofId ℂ X.carrier) hX)
      (AlgEquiv.ofBijective (Algebra.ofId ℂ Y.carrier) hY))
  refine ⟨fun r s hrs ↦ ?_, fun z ↦ ?_⟩
  · have hz : π (algebraMap ℂ _ (r - s)) = 0 := by
      rw [AlgHom.commutes, map_sub]
      exact sub_eq_zero.2 hrs
    have h0 := hI _ ((hker _).1 hz)
    exact sub_eq_zero.1 (E.injective
      (((E.commutes (r - s)).trans h0).trans (map_zero E).symm))
  · obtain ⟨w, rfl⟩ := hπ z
    obtain ⟨r, hr⟩ := E.surjective w.1
    exact ⟨r, (AlgHom.commutes π r).symm.trans
      (congrArg π (Subtype.ext ((E.commutes r).symm.trans hr)))⟩

end HamiltonianWitness

end
