import Canon.Lemmas.Links2.Proofs.LocalCoefficients.DualityMap
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.RationalDuality
import Canon.Published2.LocalCoefficients.Kronecker

/-!
# The Kronecker pairing with coefficients in a system of rank one

For a system of units on the singular edges of a space the proofs evaluate cocycles, which are
functions on the singular simplices, on twisted homology classes.  A function on the simplices is
the same thing as a cochain with coefficients in the dual of the system of rank one, and the value
is that of the official Kronecker pairing.  The same holds for cocycles with supports.

## Main definitions

* `Published2.Links.LocalCoefficients.absoluteHomologyEquiv`: the twisted homology of the space.
* `Published2.Links.LocalCoefficients.dualCocycleClass`: the class of a cocycle.
* `Published2.Links.LocalCoefficients.supportedToCohomology`: the class of a cocycle with supports.

## Main results

* `Published2.Links.LocalCoefficients.kronecker_dualCocycleClass`: the pairings agree.
* `Published2.Links.LocalCoefficients.kronecker_supportedToCohomology`: the same with supports.
-/

open CategoryTheory Canon Published2.LocalCoefficients

noncomputable section

namespace Published2.Links.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] (θ : EdgeTwist X R) {k : ℕ}

/-- The boundary is the differential of the official chain complex. -/
theorem chainEquiv_boundary_eq_d (k : ℕ) (c : TwistedChains X R (k + 1)) :
    (chainEquiv θ k).toLinearMap (θ.boundary k c) =
      ((chainComplex (ofUnits (edgeTwistEquiv θ))).d (k + 1) k).hom
        ((chainEquiv θ (k + 1)).toLinearMap c) := by
  rw [chainComplex_d]
  exact chainEquiv_boundary θ k c

/-- Every chain is a chain of the whole space. -/
theorem mem_twistedWithin_univ (k : ℕ) (c : TwistedChains X R k) :
    c ∈ twistedWithin R Set.univ k := by
  rw [twistedWithin_univ]
  trivial

/-- The **twisted homology of a space** is its official homology with coefficients in the system of
rank one. -/
def absoluteHomologyEquiv (k : ℕ) :
    θ.Homology Set.univ k ≃ₗ[R] (chainComplex (ofUnits (edgeTwistEquiv θ))).homology k :=
  quotientHomologyEquiv (q := fun k => (chainEquiv θ k).toLinearMap)
    (fun k => (chainEquiv θ k).surjective) mem_twistedWithin_univ
    (fun k _ => (chainEquiv θ k).map_eq_zero_iff) (chainEquiv_boundary_eq_d θ) k

/-- A function on the singular simplices is a cochain with coefficients in the dual system. -/
def dualCochain (k : ℕ) :
    (SingularSimplex X k → R) ≃ₗ[R] Cochain (dual (ofUnits (edgeTwistEquiv θ))) k :=
  LinearEquiv.piCongrRight fun _ => (LinearMap.ringLmapEquivSelf R R R).symm

/-- The value of a function on a chain is that of the cochain. -/
theorem evaluation_dualCochain (φ : SingularSimplex X k → R) (c : TwistedChains X R k) :
    evaluation (ofUnits (edgeTwistEquiv θ)) k (dualCochain θ k φ) (chainEquiv θ k c) =
      Finsupp.linearCombination R φ c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [chainEquiv_single, Finsupp.linearCombination_single]
    exact evaluation_single _ _ _ _

/-- A cochain with coefficients in the dual system is determined by its values on chains. -/
theorem cochain_ext {L : LocalSystem.{0, 0, 0} R X} {c c' : Cochain (dual L) k}
    (h : ∀ z, evaluation L k c z = evaluation L k c' z) : c = c' := by
  classical
  refine funext fun σ => LinearMap.ext fun a => ?_
  exact (evaluation_single L c σ a).symm.trans ((h _).trans (evaluation_single L c' σ a))

/-- The coboundaries agree. -/
theorem coboundary_dualCochain (φ : SingularSimplex X k → R) :
    coboundary (dual (ofUnits (edgeTwistEquiv θ))) k (dualCochain θ k φ) =
      dualCochain θ (k + 1) (θ.coboundary k φ) := by
  refine cochain_ext fun z => ?_
  obtain ⟨c, rfl⟩ := (chainEquiv θ (k + 1)).surjective z
  rw [evaluation_coboundary, ← chainEquiv_boundary, evaluation_dualCochain,
    evaluation_dualCochain, θ.linearCombination_boundary]

/-- The differential of the official cochain complex. -/
theorem cochainComplex_d_apply (L : LocalSystem.{0, 0, 0} R X) (c : Cochain L k) :
    ((cochainComplex L).d k (k + 1)).hom c = coboundary L k c := by
  have h : (cochainComplex L).d k (k + 1) = ModuleCat.ofHom (coboundary L k) :=
    CochainComplex.of_d (fun n => ModuleCat.of R (Cochain L n))
      (fun n => ModuleCat.ofHom (coboundary L n)) k
  exact ConcreteCategory.congr_hom h c

/-- A cocycle of the proofs as a cocycle of the official cochain complex. -/
def dualCocycle (k : ℕ) : LinearMap.ker (θ.coboundary k) →ₗ[R]
    LinearMap.ker ((cochainComplex (dual (ofUnits (edgeTwistEquiv θ)))).d k (k + 1)).hom where
  toFun φ := ⟨dualCochain θ k φ, (cochainComplex_d_apply _ _).trans
    ((coboundary_dualCochain θ φ.1).trans ((congrArg _ φ.2).trans (map_zero _)))⟩
  map_add' φ ψ := Subtype.ext (map_add (dualCochain θ k) φ.1 ψ.1)
  map_smul' r φ := Subtype.ext (map_smul (dualCochain θ k) r φ.1)

/-- The official cohomology class of a cocycle. -/
def dualCocycleClass (k : ℕ) : LinearMap.ker (θ.coboundary k) →ₗ[R]
    (cochainComplex (dual (ofUnits (edgeTwistEquiv θ)))).homology k :=
  Algebra.cycleClass (cochainComplex (dual (ofUnits (edgeTwistEquiv θ)))) (i := k) (j := k + 1)
    (by simp) ∘ₗ dualCocycle θ k

/-- Every official cohomology class is the class of a cocycle of the proofs. -/
theorem surjective_dualCocycleClass (k : ℕ) : Function.Surjective (dualCocycleClass θ k) := by
  intro y
  obtain ⟨⟨c, hc⟩, rfl⟩ := Algebra.surjective_cycleClass
    (cochainComplex (dual (ofUnits (edgeTwistEquiv θ)))) (i := k) (j := k + 1) (by simp) y
  obtain ⟨φ, rfl⟩ := (dualCochain θ k).surjective c
  refine ⟨⟨φ, (dualCochain θ (k + 1)).map_eq_zero_iff.1 ?_⟩, rfl⟩
  exact (coboundary_dualCochain θ φ).symm.trans ((cochainComplex_d_apply _ _).symm.trans hc)

/-- The official pairing of the class of a cocycle with the class of a cycle is the value. -/
theorem kronecker_cycleClass (L : LocalSystem.{0, 0, 0} R X)
    (c : LinearMap.ker ((cochainComplex (dual L)).d k (k + 1)).hom)
    (z : LinearMap.ker ((chainComplex L).d k ((ComplexShape.down ℕ).next k)).hom) :
    kronecker L k (Algebra.cycleClass (cochainComplex (dual L)) (by simp) c)
      (Algebra.cycleClass (chainComplex L) rfl z) = evaluation L k c.1 z.1 := by
  rw [kronecker, Algebra.factor_apply]
  exact LinearMap.congr_fun (Algebra.factor_apply _ _ _ z) c

/-- **The pairings agree.**  The value of a cocycle on a twisted homology class is the official
Kronecker pairing of its class, with coefficients in the dual of the system of rank one, with the
homology class. -/
theorem kronecker_dualCocycleClass (φ : LinearMap.ker (θ.coboundary k))
    (a : θ.Homology Set.univ k) :
    kronecker (ofUnits (edgeTwistEquiv θ)) k (dualCocycleClass θ k φ)
      (absoluteHomologyEquiv θ k a) = θ.cocycleEval k φ a := by
  obtain ⟨z, rfl⟩ := relClass_surjective a
  have hz : ((chainComplex (ofUnits (edgeTwistEquiv θ))).d k ((ComplexShape.down ℕ).next k)).hom
      (chainEquiv θ k z) = 0 :=
    (mem_relCycles_iff (K := chainComplex (ofUnits (edgeTwistEquiv θ)))
      (q := fun k => (chainEquiv θ k).toLinearMap) mem_twistedWithin_univ
      (fun k _ => (chainEquiv θ k).map_eq_zero_iff) (chainEquiv_boundary_eq_d θ)).1 z.2
  have h : absoluteHomologyEquiv θ k (relClass _ _ _ k z) =
      Algebra.cycleClass (chainComplex (ofUnits (edgeTwistEquiv θ))) rfl ⟨chainEquiv θ k z, hz⟩ :=
    (quotientHomologyEquiv_relClass _ _ _ _ z).trans 
      (cycleClass_eq (chainComplex (ofUnits (edgeTwistEquiv θ))) rfl ⟨chainEquiv θ k z, hz⟩).symm
  rw [h]
  exact (kronecker_cycleClass _ (dualCocycle θ k φ) ⟨chainEquiv θ k z, hz⟩).trans
    (evaluation_dualCochain θ φ.1 z.1)

/-- The official class of a coboundary is zero. -/
theorem dualCocycleClass_eq_zero (φ : LinearMap.ker (θ.coboundary (k + 1)))
    (ψ : SingularSimplex X k → R) (h : θ.coboundary k ψ = φ) :
    dualCocycleClass θ (k + 1) φ = 0 := by
  refine (Algebra.cycleClass_eq_zero_iff (cochainComplex (dual (ofUnits (edgeTwistEquiv θ))))
    (k := k) (by simp) (by simp) (dualCocycle θ (k + 1) φ)).2 ⟨dualCochain θ k ψ, ?_⟩
  exact (cochainComplex_d_apply _ _).trans ((coboundary_dualCochain θ ψ).trans (congrArg _ h))

variable {W : Set X} (η : EdgeTwist W R)

/-- The official class of a cocycle with supports, when the supports are forgotten. -/
def supportedToCohomology (k : ℕ) : η.SupportedCohomology k →ₗ[R]
    (cochainComplex (dual (ofUnits (edgeTwistEquiv η.inv)))).homology k :=
  Submodule.liftQ _ (dualCocycleClass η.inv k ∘ₗ Submodule.inclusion
    (show η.supportedCocycles k ≤ LinearMap.ker (η.inv.coboundary k) from inf_le_right)) (by
      rintro ⟨φ, hφ⟩ h
      cases k with
      | zero =>
        obtain rfl : φ = 0 := h
        exact map_zero (dualCocycleClass η.inv 0)
      | succ k =>
        obtain ⟨ψ, -, hψ⟩ := h
        exact dualCocycleClass_eq_zero η.inv ⟨φ, hφ.2⟩ ψ hψ)

/-- **The pairings agree for cocycles with supports.**  The value of a class with supports on a
twisted homology class is the official Kronecker pairing of its class. -/
theorem kronecker_supportedToCohomology (x : η.SupportedCohomology k)
    (a : η.inv.Homology Set.univ k) :
    kronecker (ofUnits (edgeTwistEquiv η.inv)) k (supportedToCohomology η k x)
      (absoluteHomologyEquiv η.inv k a) = η.supportedEval k x a := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact kronecker_dualCocycleClass η.inv ⟨φ.1, φ.2.2⟩ a

end Published2.Links.LocalCoefficients
