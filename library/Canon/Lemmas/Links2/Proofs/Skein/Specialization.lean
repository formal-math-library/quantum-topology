import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.GenericParameter
import Canon.Skein.MullerBracelet
import Canon.Skein.MullerBracelet.Proofs.ClosedAlgebra

/-!
# Specialisation of the parameter of the skein algebra

Two versions of the specialisation of the generic skein algebra of an oriented surface at a unit
are compared.  One is on the Kauffman bracket skein algebra of links of `F × (0, 1)`, the other on
the skein algebra of tangles of a marked surface.  For a surface without boundary the two skein
algebras are isomorphic, and the isomorphisms carry one specialisation to the other.

## Main results

* `Published2.Links.SkeinAlgebra.mullerEquiv`: the isomorphism of the skein algebras.
* `Published2.Links.SkeinAlgebra.mullerEquiv_specialize`: the specialisations agree.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Published2.Links.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F]
  (o : Manifold.Orientation I F) (hE : Module.finrank ℝ E = 2) (P : Set F)

/-- **The skein algebras of links and of tangles** of a surface without boundary. -/
def mullerEquiv (R : Type*) [CommRing R] (A : Rˣ) :
    Canon.SkeinAlgebra o.toOther R A ≃ₐ[R] Skein.MullerSkein o P R A :=
  (Skein.OtherBridge.skeinAlgebraEquiv R A o hE).trans <| AlgEquiv.ofBijective _
    (FurtherProofs.MullerBracelet.exists_algHom_bijective_mullerSkein o P R A hE).choose_spec.1

/-- The tangle that is the thickening of a link. -/
def thickening (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    Skein.MarkedTangle I P :=
  Skein.RibbonCurl.ofLink P Unit (Skein.OtherBridge.thickeningClass K).out

/-- A link goes to the class of its thickening. -/
theorem mullerEquiv_mk (R : Type*) [CommRing R] (A : Rˣ)
    (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    mullerEquiv o hE P R A (Canon.SkeinAlgebra.mk o.toOther R A K) =
      Skein.MullerSkein.mk o P R A (thickening P K) := by
  refine Eq.trans ?_ ((FurtherProofs.MullerBracelet.exists_algHom_bijective_mullerSkein o P R A
    hE).choose_spec.2 (Skein.OtherBridge.thickeningClass K).out)
  exact congrArg _
    (Skein.OtherBridge.skeinAlgebraEquiv_mk R A o hE K _ (Quotient.out_eq _).symm)

open LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}

/-- The isomorphisms commute with changes of coefficients. -/
theorem mullerEquiv_coeffMap (f : R →+* S) (h : Units.map (f : R →* S) A = B) (h' : f A = B)
    (x : Canon.SkeinAlgebra o.toOther R A) :
    mullerEquiv o hE P S B (Canon.SkeinAlgebra.coeffMap f h x) =
      Skein.MullerSkein.baseChange o P f h' (mullerEquiv o hE P R A x) := by
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r K =>
    rw [LinearMap.map_smulₛₗ, Canon.SkeinAlgebra.coeffMap_mk, map_smul, map_smul,
      LinearMap.map_smulₛₗ, mullerEquiv_mk, mullerEquiv_mk, Skein.MullerSkein.baseChange_mk]

/-- To evaluate a Laurent polynomial is to change its constants and then to evaluate. -/
theorem eval₂_eval₂_C (g : R →+* S) (a : Sˣ) (p : R[T;T⁻¹]) :
    eval₂ (RingHom.id S) a (eval₂ (C.comp g) (isUnit_T 1).unit p) = eval₂ g a p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n r =>
    have h : Units.map (eval₂ (RingHom.id S) a : S[T;T⁻¹] →* S) (isUnit_T 1).unit = a :=
      Units.ext (Skein.MullerSkein.eval₂_isUnit_T_unit a)
    have h' := congrArg Units.val (congrArg (· ^ n) h)
    rw [← map_zpow] at h'
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, RingHom.comp_apply, eval₂_C, RingHom.id_apply]
    exact congrArg _ h'

/-- A change of constants keeps the variable. -/
theorem eval₂_C_genericParameter (g : ℂ →+* S) :
    eval₂ (C.comp g) (isUnit_T 1).unit (Canon.SkeinAlgebra.genericParameter : ℂ[T;T⁻¹]) =
      ((isUnit_T 1).unit : S[T;T⁻¹]ˣ) :=
  congrArg Units.val (Canon.SkeinAlgebra.map_eval₂_genericParameter (C.comp g) _)

/-- **The specialisations agree.**  The specialisation of the generic skein algebra of links at a
unit of a complex algebra is that of the generic skein algebra of tangles over this algebra. -/
theorem mullerEquiv_specialize (g : ℂ →+* S) (a : Sˣ)
    (x : Canon.SkeinAlgebra o.toOther ℂ[T;T⁻¹] Canon.SkeinAlgebra.genericParameter) :
    mullerEquiv o hE P S a (Canon.SkeinAlgebra.specialize g a x) =
      Skein.MullerSkein.specialize o P a (Skein.MullerSkein.baseChange o P
        (eval₂ (C.comp g) (isUnit_T 1).unit) (eval₂_C_genericParameter g)
        (mullerEquiv o hE P _ _ x)) := by
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero, Skein.MullerSkein.specialize]
  | hadd u v hu hv => simp only [map_add, hu, hv, Skein.MullerSkein.specialize]
  | hmk r K =>
    rw [LinearMap.map_smulₛₗ, Canon.SkeinAlgebra.specialize_mk, map_smul, map_smul,
      LinearMap.map_smulₛₗ, mullerEquiv_mk, mullerEquiv_mk, Skein.MullerSkein.baseChange_mk,
      Skein.MullerSkein.specialize, LinearMap.map_smulₛₗ, Skein.MullerSkein.baseChange_mk,
      eval₂_eval₂_C]

/-- At a complex number no change of constants is needed. -/
theorem mullerEquiv_specialize_id (a : ℂˣ)
    (x : Canon.SkeinAlgebra o.toOther ℂ[T;T⁻¹] Canon.SkeinAlgebra.genericParameter) :
    mullerEquiv o hE P ℂ a (Canon.SkeinAlgebra.specialize (RingHom.id ℂ) a x) =
      Skein.MullerSkein.specialize o P a (mullerEquiv o hE P _ _ x) :=
  mullerEquiv_coeffMap o hE P _ _ _ x

end Published2.Links.SkeinAlgebra

end
