/-
Base change of the quantised quiver algebra to points of the classical locus.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Monomials
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding

/-!
# Fibres of the quantised quiver algebra

The algebra `D_q(Mat(P, d))°` at a root of unity of odd order `ℓ` is free over the image of the
Frobenius embedding, on the sorted monomials with exponents below `ℓ`.  So a point `y` of the
classical locus with values in a ring `T` gives a `T`-algebra with the same basis.

* `FurtherProofs.QuiverAzumaya.IsFibre`: it is the base change along `y`.
* `FurtherProofs.QuiverAzumaya.killedPart`: the elements of a left ideal of a graded algebra that
  have a given degree and are killed by given elements.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya

namespace FurtherProofs.QuiverAzumaya

/-- The `T`-algebra `B` is the base change of `D_q(Mat(P, d))°` along the point `y`. -/
structure IsFibre {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁]
    [LinearOrder P.I₁] {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) {T B : Type} [CommRing T] [Algebra ℂ T] [Ring B] [Algebra ℂ B]
    [Algebra T B] (y : FramedCoordinateRing ℂ P d →ₐ[ℂ] T)
    (j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B) : Prop where
  frobenius : ∀ z, j (frobeniusEmbedding P d hℓ hℓ1 hq z) = algebraMap T B (y z)
  linearIndependent : LinearIndependent T fun m : P.Entry d → Fin ℓ =>
    j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ))
  span : Submodule.span T (Set.range fun m : P.Entry d → Fin ℓ =>
    j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ))) = ⊤

/-- The elements of degree `g` of the left ideal of `t` that are killed by the elements of `S`. -/
def killedPart {κ B : Type} [Ring B] [Algebra ℂ B] (𝒜 : (κ → ℤ) → Submodule ℂ B) (t : B) (S : Set B)
    (g : κ → ℤ) : Submodule ℂ B where
  carrier := {w | w ∈ 𝒜 g ∧ w ∈ Submodule.span B {t} ∧ ∀ σ ∈ S, σ * w = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, fun σ _ => mul_zero σ⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, add_mem h.2.1 h'.2.1, fun σ hσ => by
    rw [mul_add, h.2.2 σ hσ, h'.2.2 σ hσ, add_zero]⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, Submodule.smul_of_tower_mem _ c h.2.1,
    fun σ hσ => by rw [mul_smul_comm, h.2.2 σ hσ, smul_zero]⟩

end FurtherProofs.QuiverAzumaya

end
