/-
Lemmas only: the ends of a colouring over the completed scalars.
-/
import Canon.Lemmas.FloerLinks.Webster.TopFunctional
import Canon.Lemmas.FloerLinks.Webster.DualLowering
import Canon.Lemmas.FloerLinks.Webster.LatticeMap

/-!
# The module of an end of a colouring

The vector of an end has the weight of its label and is killed by the `E_i`.  So a weight basis
of the integral form of the label maps into the module of the end, and its images span after
extension of scalars.

## Main results

* `FloerLinks.Webster.lowerSpan_signedVec_eq_top`: the lowered vectors of an end span.
* `FloerLinks.Webster.exists_endLattice`: the map of the integral form into an end.
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup Module

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w)

/-- The vector of an end has the weight of its label. -/
theorem signedVec_mem (e : (I → ℕ) × Bool) :
    col.signedVec e ∈ (RibbonDiagramB.signedObj (signed col.obj e)).obj.weight
      fun i => ((if e.2 then e.1 else dualWeight C w e.1) i : ℤ) := by
  obtain ⟨μ, up⟩ := e
  cases up
  · refine fun x hx u hu => col.dualVec_eq_zero μ x (fun h => hx ?_) u hu
    funext i
    simp [h]
  · exact col.vec_mem μ

/-- The `E_i` kill the vector of an end. -/
theorem E_signedVec (e : (I → ℕ) × Bool) (i : I) :
    (RibbonDiagramB.signedObj (signed col.obj e)).obj.ρ (RestrictedUq.E
      (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i 1)
        (col.signedVec e) = 0 := by
  obtain ⟨μ, up⟩ := e
  cases up
  · exact contragredient_E_dualVec S col μ i 1 one_ne_zero
  · exact col.E_vec μ i 1 one_ne_zero

/-- The vector of an end is not zero. -/
theorem signedVec_ne_zero (e : (I → ℕ) × Bool) : col.signedVec e ≠ 0 := by
  obtain ⟨μ, up⟩ := e
  cases up
  · intro h
    exact one_ne_zero ((col.dualVec_lowVector μ).symm.trans (LinearMap.congr_fun h _))
  · exact col.vec_ne_zero μ

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  (hR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap ℤ[T;T⁻¹] R (((S.q ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - 1)))
include hR

/-- **The lowered vectors of an end span** over scalars in which the `q^m - 1` are units. -/
theorem lowerSpan_signedVec_eq_top (e : (I → ℕ) × Bool) :
    lowerSpan R (RibbonDiagramB.signedObj (signed col.obj e)).obj (col.signedVec e) = ⊤ := by
  obtain ⟨μ, up⟩ := e
  cases up
  · exact lowerSpan_dual_eq_top (X := (col.obj μ).obj) (x := fun i => (μ i : ℤ))
      (y := fun i => (dualWeight C w μ i : ℤ)) (n := μ) (fun _ => rfl) (col.vec_mem μ)
      (fun i => col.E_vec μ i 1 one_ne_zero) (col.generated μ)
      (signedVec_mem col (μ, false)) (fun i => contragredient_E_dualVec S col μ i 1 one_ne_zero)
      ⟨_, col.dualVec_lowVector μ⟩ R hR
  · exact lowerSpan_eq_top (col.vec_mem μ) (fun i => col.E_vec μ i 1 one_ne_zero) hR
      (col.generated μ)

/-- **The integral form maps into an end**: equivariantly, carrying the highest weight vector
to the vector of the end; the basis has as many vectors as the rank and its images span. -/
theorem exists_endLattice [Nontrivial R] (ε : (I → ℕ) × Bool) {n : I → ℕ}
    (hn : (if ε.2 then ε.1 else dualWeight C w ε.1) = n) {N : ℕ}
    (e : Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C n)) (deg : Fin N → I →₀ ℕ)
    (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace C n (deg s))
    (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
      IntegrableModule.RootForm.integralForm C n) :
    let G := ReductiveDatum.simplyConnected C hC hN
    ∃ g : (Fin N → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (RibbonDiagramB.signedObj (signed col.obj ε)).obj.V,
      g (specVec G n e ℤ[T;T⁻¹] S.q (IntegrableModule.RootForm.vector C n)) = col.signedVec ε ∧
      (∀ a z, g (weylRep G n (fun i => (n i : ℤ)) (fun _ => rfl) e deg he hspan ℤ[T;T⁻¹] S.q a z)
        = (RibbonDiagramB.signedObj (signed col.obj ε)).obj.ρ a (g z)) ∧
      Module.finrank ℤ[T;T⁻¹] (RibbonDiagramB.signedObj (signed col.obj ε)).obj.V = N ∧
      Submodule.span R (Set.range fun s => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] g (Pi.single s 1)) = ⊤ := by
  subst hn
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]))
  exact exists_latticeMap (G := ReductiveDatum.simplyConnected C hC hN)
    (lam := fun i => ((if ε.2 then ε.1 else dualWeight C w ε.1) i : ℤ))
    (n := if ε.2 then ε.1 else dualWeight C w ε.1)
    (X := (RibbonDiagramB.signedObj (signed col.obj ε)).obj) (R := R)
    (fun _ => rfl) e deg he hspan (qL := Units.map φ S.q) rfl
    (StandardForms.SkeinBaseChange.fractionRing_parameter_pow_ne_one S.datum S.qRoot_eq)
    (signedVec_mem col ε) (signedVec_ne_zero col ε) (E_signedVec col ε)
    (lowerSpan_signedVec_eq_top col R hR ε)

end FloerLinks.Webster
