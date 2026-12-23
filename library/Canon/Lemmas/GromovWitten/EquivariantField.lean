/-
The universal property of the field of the equivariant parameters.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The field `ℚ(s₁, s₂)`

* `GromovWitten.exists_equivariantField_equiv`: the homomorphisms from `ℚ(s₁, s₂)` to a field of
  characteristic zero are the pairs of algebraically independent elements.
-/

namespace GromovWitten

/-- **The field of the equivariant parameters is `ℚ(s₁, s₂)`**: a homomorphism to a field `F` of
characteristic zero is given by the values of the two parameters, and the values are any two
elements of `F` that are algebraically independent over `ℚ`. -/
theorem exists_equivariantField_equiv (F : Type*) [Field F] [CharZero F] :
    ∃ e : (EquivariantField →+* F) ≃ {x : Fin 2 → F // AlgebraicIndependent ℚ x},
      ∀ f i, (e f : Fin 2 → F) i = f (equivariantParameter i) := by
  have key (f : EquivariantField →+* F) : (MvPolynomial.aeval (f ∘ equivariantParameter) :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F).toRingHom =
        f.comp (algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun i => by simp [equivariantParameter]
  refine ⟨.ofBijective (fun f => ⟨f ∘ equivariantParameter, ?_⟩) ⟨fun f f' h => ?_, fun x => ?_⟩,
    fun _ _ => rfl⟩
  · exact fun p q h => IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) EquivariantField
      (f.injective ((RingHom.congr_fun (key f) p).symm.trans
        (h.trans (RingHom.congr_fun (key f) q))))
  · have h1 : f ∘ equivariantParameter = f' ∘ equivariantParameter := congrArg Subtype.val h
    exact IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
      ((key f).symm.trans (h1 ▸ key f'))
  · refine ⟨IsFractionRing.lift (K := EquivariantField)
      (g := (MvPolynomial.aeval x.1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F).toRingHom) x.2,
      Subtype.ext (funext fun i => ?_)⟩
    exact (IsFractionRing.lift_algebraMap x.2 _).trans (MvPolynomial.aeval_X _ i)

end GromovWitten
