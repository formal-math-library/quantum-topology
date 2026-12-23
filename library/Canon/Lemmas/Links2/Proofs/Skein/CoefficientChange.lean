/-
Change of coefficients of skein modules and skein algebras, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.AlgebraWithBoundary
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Canon.Published2.SkeinCoefficients

/-!
# Change of coefficients of skein modules and skein algebras

A homomorphism of commutative rings that carries one parameter to another changes the coefficients
of skein modules.  In the proofs the resulting semilinear map is chosen by its values at framed
links; officially it applies the homomorphism to the coefficients of combinations of isotopy
classes.  The isomorphisms between the two kinds of skein modules, and of skein algebras, carry the
one to the other.

## Main results

* `Published2.Links.SkeinModule.moduleEquiv_coeffMap`: change of coefficients of skein modules.
* `Published2.Links.SkeinBoundary.algebraEquiv_coeffRingHom`: change of coefficients of skein
  algebras.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Published2.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] (o : Manifold.Orientation I M)
  {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {A : Rˣ} {B : Sˣ}
  (hA : algebraMap R S (A : R) = (B : S))

/-- **Change of coefficients of skein modules**: the isomorphisms of the skein modules over the two
rings carry the change of coefficients of the proofs to the official one. -/
theorem SkeinModule.moduleEquiv_coeffMap (hE : Module.finrank ℝ E = 3)
    (x : Canon.SkeinModule o.toOther R A) :
    moduleEquiv o hE S B (Canon.SkeinModule.coeffMap (algebraMap R S) (Units.ext hA) x) =
      SkeinCoefficients.moduleEquiv o hA (1 ⊗ₜ moduleEquiv o hE R A x) := by
  rw [SkeinCoefficients.moduleEquiv_tmul, one_smul]
  induction x using Canon.SkeinModule.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L =>
    obtain ⟨K, hK⟩ := Quotient.exists_rep (LinkClass.linkClassEquiv o hE (Canon.LinkClass.mk L))
    rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, Canon.SkeinModule.coeffMap_mk,
      moduleEquiv_mk o hE R A L K hK.symm, moduleEquiv_mk o hE S B L K hK.symm,
      Skein.SkeinModule.coeffChange_mk]

/-- **Change of coefficients of skein algebras**: the isomorphisms of the skein algebras of a
surface over the two rings carry the change of coefficients of the proofs to the official one. -/
theorem SkeinBoundary.algebraEquiv_coeffRingHom (hF : Module.finrank ℝ E = 2)
    (x : Canon.SkeinAlgebra o.toOther R A) :
    algebraEquiv o hF S B (Canon.SkeinAlgebra.coeffRingHom (algebraMap R S) (Units.ext hA) x) =
      SkeinCoefficients.algEquiv o hA (1 ⊗ₜ algebraEquiv o hF R A x) := by
  refine Eq.trans ?_ ((SkeinCoefficients.moduleEquiv_tmul _ hA 1 _).trans (one_smul _ _)).symm
  change algebraEquiv o hF S B (Canon.SkeinAlgebra.coeffMap (algebraMap R S) _ x) = _
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L =>
    obtain ⟨L', hL, hL'⟩ := LinkClass.exists_isIsotopic_isInterior L
    obtain ⟨K, hK⟩ := Quotient.exists_rep (Skein.OtherBridge.thickeningClass L')
    rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, Canon.SkeinAlgebra.coeffMap_mk,
      Canon.SkeinAlgebra.mk_eq_of_isIsotopic o.toOther R A hL,
      Canon.SkeinAlgebra.mk_eq_of_isIsotopic o.toOther S B hL,
      algebraEquiv_mk o hF R A hL' hK.symm, algebraEquiv_mk o hF S B hL' hK.symm]
    exact congrArg _ (Skein.SkeinModule.coeffChange_mk _ _ _ K).symm

end Published2.Links
