/-
The values of the moment maps at the points of a composite of Hamiltonian algebras.
-/
import Canon.Lemmas.FurtherNotions.Hamiltonian.MomentZeros

/-!
# The moments of the points of a composite

Two points of the factors whose moments at the middle groups are opposite give a point of the
composite, and every point of the composite arises in this way when the middle groups are reductive
and the algebras of finite type.

## Main results

* `HamiltonianAlgebra.exists_point_of_isComposite`: the point of the composite.
* `HamiltonianAlgebra.exists_point_pair_of_isComposite`: the points of the factors.
-/

noncomputable section

open TensorProduct RightComodule HamiltonianAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherNotions.Hamiltonian.IsSubquotient

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a b)}
  {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}
  {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)} {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
  {π : invariantsModulo X Y I →ₐ[ℂ] Z.carrier}

/-- Points of the factors with opposite moments at the middle groups give a point of the composite
with the same moments at the other groups. -/
theorem exists_point (h : IsSubquotient (outer X Y) Z I S π) (hI : I ≤ (momentIdeal X Y).radical)
    (p : X.carrier →ₐ[ℂ] ℂ) (q : Y.carrier →ₐ[ℂ] ℂ) (hpq : ∀ k ξ,
      p ((X.action (.inr k)).comoment ξ) + q ((Y.action (.inl k)).comoment ξ) = 0) :
    ∃ χ : Z.carrier →ₐ[ℂ] ℂ,
      (∀ i ξ, χ ((Z.action (.inl i)).comoment ξ) = p ((X.action (.inl i)).comoment ξ)) ∧
      ∀ m ξ, χ ((Z.action (.inr m)).comoment ξ) = q ((Y.action (.inr m)).comoment ξ) := by
  let χ : Z.carrier →ₐ[ℂ] ℂ := AlgHom.liftOfSurjective π h.surjective
    ((evalPair (p, q)).comp (invariantsModulo X Y I).val) fun z hz ↦
      evalPair_eq_zero_of_mem_radical (p := (p, q)) hpq (hI ((h.eq_zero_iff z).1 hz))
  have hχ : ∀ z, χ (π z) = evalPair (p, q) z.1 := fun z ↦ AlgHom.liftOfSurjective_apply ..
  refine ⟨χ, fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := h.comoment (.inl i) ξ
    rw [← hr', hχ, hr]
    exact (evalPair_tmul _ _ _).trans (by rw [map_one, mul_one])
  · obtain ⟨r, hr, hr'⟩ := h.comoment (.inr m) ξ
    rw [← hr', hχ, hr]
    exact (evalPair_tmul _ _ _).trans (by rw [map_one, one_mul])

/-- Every point of a composite over reductive middle groups comes from points of the factors with
opposite moments at the middle groups. -/
theorem exists_point_pair [Finite κ] [∀ k, Algebra.Smooth ℂ (b k).functions]
    {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ} (hμ : ∀ k, IsNormalizedIntegral (μ k))
    [Algebra.FiniteType ℂ X.carrier] [Algebra.FiniteType ℂ Y.carrier]
    (h : IsSubquotient (outer X Y) Z I S π) (hI : momentIdeal X Y ≤ I)
    (hact : ∀ k g, ∀ z ∈ I, diagonalAct X Y k g z ∈ I) (χ : Z.carrier →ₐ[ℂ] ℂ) :
    ∃ (p : X.carrier →ₐ[ℂ] ℂ) (q : Y.carrier →ₐ[ℂ] ℂ),
      (∀ k ξ, p ((X.action (.inr k)).comoment ξ) + q ((Y.action (.inl k)).comoment ξ) = 0) ∧
      (∀ i ξ, χ ((Z.action (.inl i)).comoment ξ) = p ((X.action (.inl i)).comoment ξ)) ∧
      ∀ m ξ, χ ((Z.action (.inr m)).comoment ξ) = q ((Y.action (.inr m)).comoment ξ) := by
  have hle : invariantsModulo X Y ⊥ ≤ invariantsModulo X Y I := fun z hz k g ↦
    bot_le (a := I) (hz k g)
  obtain ⟨p, hp, hp'⟩ := exists_evalPair_eq_character hμ hact
    (χ.comp (π.comp (Subalgebra.inclusion hle))) fun z hz ↦
      (congrArg χ ((h.eq_zero_iff (Subalgebra.inclusion hle z)).2 hz)).trans (map_zero χ)
  refine ⟨p.1, p.2, mem_momentZeros_iff.2 fun z hz ↦ hp z (hI hz), fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := h.comoment (.inl i) ξ
    have hrT : r.1 ∈ invariantsModulo X Y ⊥ := by
      rw [hr]
      exact mem_invariantsModulo_bot.2 (diagonalAct_outer_comoment (.inl i) ξ)
    exact (congrArg χ hr').symm.trans ((hp' ⟨r, hrT⟩).symm.trans ((congrArg (evalPair p) hr).trans
      ((evalPair_tmul _ _ _).trans (by rw [map_one, mul_one]))))
  · obtain ⟨r, hr, hr'⟩ := h.comoment (.inr m) ξ
    have hrT : r.1 ∈ invariantsModulo X Y ⊥ := by
      rw [hr]
      exact mem_invariantsModulo_bot.2 (diagonalAct_outer_comoment (.inr m) ξ)
    exact (congrArg χ hr').symm.trans ((hp' ⟨r, hrT⟩).symm.trans ((congrArg (evalPair p) hr).trans
      ((evalPair_tmul _ _ _).trans (by rw [map_one, one_mul]))))

end FurtherNotions.Hamiltonian.IsSubquotient

namespace HamiltonianAlgebra

open FurtherNotions.Hamiltonian

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a b)}
  {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}

/-- Points of the factors with opposite moments at the middle groups give a point of the composite,
through the zero fibre or through its reduction, with the same moments at the other groups. -/
theorem exists_point_of_isComposite (h : IsComposite X Y Z ∨ IsReducedComposite X Y Z)
    (p : X.carrier →ₐ[ℂ] ℂ) (q : Y.carrier →ₐ[ℂ] ℂ) (hpq : ∀ k ξ,
      p ((X.action (.inr k)).comoment ξ) + q ((Y.action (.inl k)).comoment ξ) = 0) :
    ∃ χ : Z.carrier →ₐ[ℂ] ℂ,
      (∀ i ξ, χ ((Z.action (.inl i)).comoment ξ) = p ((X.action (.inl i)).comoment ξ)) ∧
      ∀ m ξ, χ ((Z.action (.inr m)).comoment ξ) = q ((Y.action (.inr m)).comoment ξ) := by
  obtain h | h := h
  · obtain ⟨π, h⟩ := isComposite_iff.1 h
    exact h.exists_point Ideal.le_radical p q hpq
  · obtain ⟨π, h⟩ := isReducedComposite_iff.1 h
    exact h.exists_point le_rfl p q hpq

/-- Every point of a composite over reductive middle groups, through the zero fibre or through its
reduction, comes from points of the factors with opposite moments at the middle groups. -/
theorem exists_point_pair_of_isComposite [Finite κ] [∀ k, Algebra.Smooth ℂ (b k).functions]
    {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ} (hμ : ∀ k, IsNormalizedIntegral (μ k))
    [Algebra.FiniteType ℂ X.carrier] [Algebra.FiniteType ℂ Y.carrier]
    (h : IsComposite X Y Z ∨ IsReducedComposite X Y Z) (χ : Z.carrier →ₐ[ℂ] ℂ) :
    ∃ (p : X.carrier →ₐ[ℂ] ℂ) (q : Y.carrier →ₐ[ℂ] ℂ),
      (∀ k ξ, p ((X.action (.inr k)).comoment ξ) + q ((Y.action (.inl k)).comoment ξ) = 0) ∧
      (∀ i ξ, χ ((Z.action (.inl i)).comoment ξ) = p ((X.action (.inl i)).comoment ξ)) ∧
      ∀ m ξ, χ ((Z.action (.inr m)).comoment ξ) = q ((Y.action (.inr m)).comoment ξ) := by
  obtain h | h := h
  · obtain ⟨π, h⟩ := isComposite_iff.1 h
    exact h.exists_point_pair hμ le_rfl (fun k g _ ↦ diagonalAct_mem_momentIdeal k g) χ
  · obtain ⟨π, h⟩ := isReducedComposite_iff.1 h
    exact h.exists_point_pair hμ Ideal.le_radical
      (fun k g _ ↦ map_mem_radical _ fun _ ↦ diagonalAct_mem_momentIdeal k g) χ

end HamiltonianAlgebra
