/-
Composites of Hamiltonian algebras as subquotients of the product.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.FurtherNotions.Hamiltonian.Subquotient

/-!
# Composites as subquotients of the product

The groups that remain after composition act on the product, and a composite is a subquotient of
this Hamiltonian algebra.

## Main definitions

* `FurtherNotions.Hamiltonian.outer X Y`: the product with the groups that remain.

## Main results

* `FurtherNotions.Hamiltonian.isComposite_iff`, `FurtherNotions.Hamiltonian.isReducedComposite_iff`.
-/

noncomputable section

open TensorProduct HamiltonianAlgebra

namespace FurtherNotions.Hamiltonian

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a b)}
  {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}

/-- The product of `X` and `Y` as a Hamiltonian algebra of the groups that remain after their
composition. -/
abbrev outer (X : HamiltonianAlgebra (Sum.elim a b)) (Y : HamiltonianAlgebra (Sum.elim b c)) :
    HamiltonianAlgebra (Sum.elim a c) where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  poisson := X.poisson.tensorProduct Y.poisson
  action
    | .inl i => (X.action (.inl i)).extendLeft Y.poisson
    | .inr m => (Y.action (.inr m)).extendRight X.poisson
  act_comm
    | .inl i, .inl j, h => (X.prod Y).act_comm (.inl (.inl i)) (.inl (.inl j)) (by simpa using h)
    | .inl i, .inr m, _ => (X.prod Y).act_comm (.inl (.inl i)) (.inr (.inr m)) (by simp)
    | .inr m, .inl i, _ => (X.prod Y).act_comm (.inr (.inr m)) (.inl (.inl i)) (by simp)
    | .inr m, .inr n, h => (X.prod Y).act_comm (.inr (.inr m)) (.inr (.inr n)) (by simpa using h)
  act_comoment
    | .inl i, .inl j, h =>
      (X.prod Y).act_comoment (.inl (.inl i)) (.inl (.inl j)) (by simpa using h)
    | .inl i, .inr m, _ => (X.prod Y).act_comoment (.inl (.inl i)) (.inr (.inr m)) (by simp)
    | .inr m, .inl i, _ => (X.prod Y).act_comoment (.inr (.inr m)) (.inl (.inl i)) (by simp)
    | .inr m, .inr n, h =>
      (X.prod Y).act_comoment (.inr (.inr m)) (.inr (.inr n)) (by simpa using h)

/-- A group of `X` acts on the first factor. -/
theorem outer_act_inl (i : ι) (g : (a i).Point) : ((outer X Y).action (.inl i)).act g =
    Algebra.TensorProduct.map ((X.action (.inl i)).act g) (AlgHom.id ℂ Y.carrier) :=
  Algebra.TensorProduct.ext' (HamiltonianAction.act_extendLeft (X.action (.inl i)) g)

/-- A group of `Y` acts on the second factor. -/
theorem outer_act_inr (m : ν) (g : (c m).Point) : ((outer X Y).action (.inr m)).act g =
    Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inr m)).act g) :=
  Algebra.TensorProduct.ext' (HamiltonianAction.act_extendRight (Y.action (.inr m)) g)

/-- The subquotients of the product: the remaining groups act through the two factors. -/
theorem isSubquotient_outer_iff {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)}
    {S M : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)} {π : M →ₐ[ℂ] Z.carrier} :
    IsSubquotient (outer X Y) Z I S π ↔ (∀ x, ∃ z, z.1 ∈ S ∧ π z = x) ∧
      (∀ z, π z = 0 ↔ (z : X.carrier ⊗[ℂ] Y.carrier) ∈ I) ∧
      (∀ z w, z.1 ∈ S → w.1 ∈ S → ∃ r : M, (r : X.carrier ⊗[ℂ] Y.carrier) =
        (X.poisson.tensorProduct Y.poisson).bracket z.1 w.1 ∧
          π r = Z.poisson.bracket (π z) (π w)) ∧
      (∀ i g z, ∃ r : M, (r : X.carrier ⊗[ℂ] Y.carrier) =
        Algebra.TensorProduct.map ((X.action (.inl i)).act g) (AlgHom.id ℂ Y.carrier) z.1 ∧
          π r = (Z.action (.inl i)).act g (π z)) ∧
      (∀ m g z, ∃ r : M, (r : X.carrier ⊗[ℂ] Y.carrier) =
        Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inr m)).act g) z.1 ∧
          π r = (Z.action (.inr m)).act g (π z)) ∧
      (∀ i ξ, ∃ r : M, (r : X.carrier ⊗[ℂ] Y.carrier) = (X.action (.inl i)).comoment ξ ⊗ₜ 1 ∧
        π r = (Z.action (.inl i)).comoment ξ) ∧
      ∀ m ξ, ∃ r : M, (r : X.carrier ⊗[ℂ] Y.carrier) = 1 ⊗ₜ (Y.action (.inr m)).comoment ξ ∧
        π r = (Z.action (.inr m)).comoment ξ := by
  refine ⟨fun h ↦ ⟨h.exists_mem, h.eq_zero_iff, h.bracket, fun i g z ↦ ?_, fun m g z ↦ ?_,
    fun i ↦ h.comoment (.inl i), fun m ↦ h.comoment (.inr m)⟩,
    fun ⟨h₁, h₂, h₃, hl, hr, hml, hmr⟩ ↦ ⟨h₁, h₂, h₃, ?_, ?_⟩⟩
  · obtain ⟨r, h₁, h₂⟩ := h.act (.inl i) g z
    exact ⟨r, h₁.trans (DFunLike.congr_fun (outer_act_inl i g) _), h₂⟩
  · obtain ⟨r, h₁, h₂⟩ := h.act (.inr m) g z
    exact ⟨r, h₁.trans (DFunLike.congr_fun (outer_act_inr m g) _), h₂⟩
  · rintro (i | m) g z
    · obtain ⟨r, h₁, h₂⟩ := hl i g z
      exact ⟨r, h₁.trans (DFunLike.congr_fun (outer_act_inl i g) _).symm, h₂⟩
    · obtain ⟨r, h₁, h₂⟩ := hr m g z
      exact ⟨r, h₁.trans (DFunLike.congr_fun (outer_act_inr m g) _).symm, h₂⟩
  · rintro (i | m)
    exacts [hml i, hmr m]

/-- A composite is a quotient of the functions on the product that are invariant modulo the moment
ideal. -/
theorem isComposite_iff : IsComposite X Y Z ↔
    ∃ π : invariantsModulo X Y (momentIdeal X Y) →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (momentIdeal X Y) (invariantsModulo X Y (momentIdeal X Y)) π :=
  ⟨fun ⟨π, hπ, hker, hbr, h⟩ ↦ ⟨π, isSubquotient_outer_iff.2
    ⟨fun x ↦ (hπ x).imp fun z hz ↦ ⟨z.2, hz⟩, hker, fun z w _ _ ↦ hbr z w, h⟩⟩,
    fun ⟨π, h⟩ ↦ ⟨π, h.surjective, h.eq_zero_iff, fun z w ↦ h.bracket z w z.2 w.2,
      (isSubquotient_outer_iff.1 h).2.2.2⟩⟩

/-- A composite through the reduced zero locus is a quotient of the functions on the product that
are invariant modulo its ideal, with the brackets of those invariant modulo the moment ideal. -/
theorem isReducedComposite_iff : IsReducedComposite X Y Z ↔
    ∃ π : invariantsModulo X Y (momentIdeal X Y).radical →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (momentIdeal X Y).radical
        (invariantsModulo X Y (momentIdeal X Y)) π :=
  ⟨fun ⟨π, hπ, hker, hbr, h⟩ ↦ ⟨π, isSubquotient_outer_iff.2 ⟨hπ.forall.2 hbr.1, hker, hbr.2, h⟩⟩,
    fun ⟨π, h⟩ ↦ ⟨π, h.surjective, h.eq_zero_iff, ⟨fun z ↦ h.exists_mem (π z), h.bracket⟩,
      (isSubquotient_outer_iff.1 h).2.2.2⟩⟩

end FurtherNotions.Hamiltonian
