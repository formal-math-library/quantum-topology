import Canon.Lemmas.LanglandsSpectral.LS.Nilp.EigenvectorAttractor
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentReduction
import Canon.Lemmas.SatakeTheory.Parabolic.LeviContraction
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Contraction of a group with an eigenvector

Let an affine group act on the Lie algebra of a connected reductive group through a homomorphism,
with an eigenvector which is not central.  If the eigenvector is fixed or nilpotent, then the
homomorphism is a member of a family over the affine line, with another member that maps to a
smaller Levi subgroup.

## Main results

* `HopfAlgebra.exists_contraction`
-/

noncomputable section

universe u

open Module Polynomial SatakeTheory.Parabolic TensorProduct WithConv

namespace HopfAlgebra

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing M] [HopfAlgebra k M]

/-- **The contraction to a Levi subgroup** of a group with an eigenvector in the Lie algebra which
is not central, and is fixed or nilpotent. -/
theorem exists_contraction [Algebra.FiniteType k M] [ConnectedSpace (PrimeSpectrum M)]
    (hM : IsReductive k M) (ρ : M →ₐc[k] H) {e : PointDerivation k M}
    (he : e ∉ LieAlgebra.center k (PointDerivation k M)) {χ : H}
    (hχ : (ρ : M →ₐ[k] H).toLinearMap.lTensor (PointDerivation k M) (adjointCoact k M e) = e ⊗ₜ χ)
    (h : χ = 1 ∨ e ∈ nilpotentCone k M) :
    ∃ (L : Type u) (_ : CommRing L) (_ : HopfAlgebra k L) (π : M →ₐc[k] L) (ρ' : L →ₐc[k] H)
      (φ : HomFamily k H M k[X]), Function.Surjective π ∧ IsReductive k L ∧
      ConnectedSpace (PrimeSpectrum L) ∧ ContainsCentraliser π ∧
      finrank k (PointDerivation k L) < finrank k (PointDerivation k M) ∧
      (∀ {T : Type u} [CommRing T] [Algebra k T] (δ : k[X] →ₐ[k] T) g, δ X = 1 →
        φ.hom δ g = pointsComap ρ T g) ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (δ : k[X] →ₐ[k] T) g, δ X = 0 →
        φ.hom δ g = pointsComap (ρ'.comp π) T g := by
  obtain ⟨X, _, _, φ, ι, _, R, _, F, N, hnd⟩ := LanglandsSpectral.exists_orbit_data hM
  have heig (p : H →ₐ[k] k) :
      lieAdjointRepresentation k M (toConv (p.comp (ρ : M →ₐ[k] H))) e = p χ • e := by
    have h1 := congrArg (fun z => TensorProduct.rid k _ (p.toLinearMap.lTensor _ z)) hχ
    rw [← LinearMap.lTensor_comp_apply] at h1
    exact (convAction_adjointComodule_point _ e).symm.trans (h1.trans (TensorProduct.rid_tmul _ _))
  obtain ⟨g, l, i, hi, hg⟩ := LanglandsSpectral.exists_attractor_of_forall_eigenvector hM F hnd he
    (S := Set.range fun p : H →ₐ[k] k => toConv (p.comp (ρ : M →ₐ[k] H)))
    (by rintro _ ⟨p, rfl⟩; exact ⟨_, heig p⟩)
    (h.imp_left (by rintro rfl _ ⟨p, rfl⟩; rw [heig, map_one, one_smul]))
  have : IsReduced H := isReduced_of_charZero (k := k)
  refine exists_contraction_of_attractor F l hi ρ (pointConjugationEquiv g.ofConv) fun a ha =>
    OpenOrbit.eq_zero_of_forall_point (k := k) _ fun p => ?_
  exact (apply_conj g _ a).symm.trans (hg _ ⟨p, rfl⟩ a ha)

end HopfAlgebra

end
