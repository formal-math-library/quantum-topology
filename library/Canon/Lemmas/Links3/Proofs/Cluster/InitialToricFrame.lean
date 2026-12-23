import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame.FractionRing
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionHom
import Canon.Published3.Cluster.InitialToricFrame

/-!
# The initial toric frame

The proofs form the toric frame of the monomials of a quantum torus in the skew field of fractions
of a based quantum torus.  This skew field is the official one, and the isomorphism carries the
frame to the official initial toric frame.

## Main results

* `Published3.Links.ToricFrame.existsUnique_ofMatrix`
-/

namespace Published3.Links.ToricFrame

open Skein

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The based quantum torus of a matrix is the official quantum torus of its form. -/
private noncomputable def torusEquiv (v : Rˣ) (Λ : Matrix ι ι ℤ) :
    Canon.BasedQuantumTorus v Λ ≃ₐ[R] QuantumTorus R v (Cluster.quiverForm Λ) :=
  AlgEquiv.ofAlgHom
    (Canon.BasedQuantumTorus.lift (QuantumTorus.e v _) QuantumTorus.e_zero fun _ _ =>
      QuantumTorus.e_mul_e _ _)
    (QuantumTorus.lift (Canon.BasedQuantumTorus.monomial v Λ)
      (fun _ _ => Canon.BasedQuantumTorus.monomial_mul_monomial _ _ _ _)
      (Canon.BasedQuantumTorus.monomial_zero v Λ))
    (QuantumTorus.algHom_ext fun a =>
      (congrArg _ (QuantumTorus.lift_e _ _ _ a)).trans
        (Canon.BasedQuantumTorus.lift_monomial _ _ _ a))
    (Canon.BasedQuantumTorus.algHom_ext fun a =>
      (congrArg _ (Canon.BasedQuantumTorus.lift_monomial _ _ _ a)).trans
        (QuantumTorus.lift_e _ _ _ a))

/-- **The initial toric frame**: exactly one isomorphism of the skew field of the proofs with the
official one carries the toric frame of the monomials to the official initial toric frame. -/
theorem existsUnique_ofMatrix [IsDomain R] (v : Rˣ) (Λ : Matrix ι ι ℤ)
    (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ∃! f : Canon.BasedQuantumTorus.FractionRing v Λ ≃ₐ[R]
        QuantumTorus.FractionField R v (Cluster.quiverForm Λ),
      ∀ c, f ((Canon.ToricFrame.ofMatrix v Λ hΛ).M c) = initialToricFrame v Λ c := by
  have h : ∀ c, OreLocalization.congrAlgEquiv (torusEquiv v Λ)
      ((Canon.ToricFrame.ofMatrix v Λ hΛ).M c) = initialToricFrame v Λ c := fun c =>
    (OreLocalization.congrAlgEquiv_numeratorHom (torusEquiv v Λ) _).trans
      (congrArg (QuantumTorus.toFractionField v _) (Canon.BasedQuantumTorus.lift_monomial _ _ _ c))
  refine ⟨_, h, fun g hg => AlgEquiv.ext fun x => ?_⟩
  have hg' : g.toAlgHom = (OreLocalization.congrAlgEquiv (torusEquiv v Λ)).toAlgHom :=
    Canon.BasedQuantumTorus.fractionAlgHom_ext fun c => (hg c).trans (h c).symm
  exact DFunLike.congr_fun hg' x

end Published3.Links.ToricFrame
