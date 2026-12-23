/-
Two copies of a closed 3-manifold at the ends of its cylinder, with characters from circle maps.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Knot.UnknotBoundingPair

/-!
# Two copies of a 3-manifold bounded by its cylinder

A closed oriented 3-manifold with an orientation reversing diffeomorphism has a cylinder bounding
two positive copies of it.  Characters are read from maps to the circle.

## Main results

* `Knot.exists_cylinder_copies`: the two copies at the ends of the cylinder.
* `Knot.UnknotSurgery.exists_greatCircle_copies`: two copies of `S¹ × S²` at the great circle.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set

noncomputable section

namespace Knot

open IsZeroSurgeryOfLift (circleSimplex chainImage chainClass)

section Winding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pull-back of the winding cocycle along a map to the circle. -/
def windingCocycle (h : C(X, Circle)) : singularCocyclesB ℤ X ℤ 1 :=
  singularCocycleMap ℤ ℤ 1 h ⟨circleCochain ℤ 1, by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles ℤ 1⟩

/-- The winding number of a map to the circle, on first homology. -/
def windingNumber (h : C(X, Circle)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) →+ ℤ :=
  (singularCohomologyB.kronecker ℤ X ℤ 1 (Submodule.Quotient.mk (windingCocycle h))).toAddMonoidHom

/-- The winding number of the class of a cycle. -/
theorem windingNumber_chainClass (h : C(X, Circle)) {c : singularChain X 1}
    (hc : singularChainBoundary X 1 c = 0) :
    windingNumber h (chainClass c) =
      Finsupp.linearCombination ℤ (windingCocycle h : singularCochain X ℤ 1) c := by
  exact kronecker_mk_cycleClass_symm _ _ hc

/-- The image of a cycle is a cycle. -/
theorem singularChainBoundary_chainImage (i : C(Y, X)) {c : singularChain Y 1}
    (hc : singularChainBoundary Y 1 c = 0) : singularChainBoundary X 1 (chainImage i c) = 0 := by
  change singularChainBoundary X 1 (singularChainPush 1 i c) = 0
  rw [singularChainBoundary_singularChainPush, hc, map_zero]

/-- A pair of winding cocycles of `W`, pushed to pairs by `φ` and `ψ`. -/
def pairCochain {A : Type} [AddCommGroup A] (φ ψ : ℤ →+ A) (h h' : C(X, Circle)) :
    singularCochain X A 1 := fun σ =>
  φ ((windingCocycle h : singularCochain X ℤ 1) σ) +
    ψ ((windingCocycle h' : singularCochain X ℤ 1) σ)

/-- A pair of winding cocycles is a cocycle. -/
theorem pairCochain_mem {A : Type} [AddCommGroup A] (φ ψ : ℤ →+ A) (h h' : C(X, Circle)) :
    pairCochain φ ψ h h' ∈ singularCocyclesB ℤ X A 1 := by
  have key : ∀ (θ : ℤ →+ A) (f : C(X, Circle)),
      (fun σ => θ ((windingCocycle f : singularCochain X ℤ 1) σ)) ∈
        singularCocyclesB ℤ X A 1 := by
    intro θ f
    refine mem_singularCocycles_iff.2 (funext fun σ => ?_)
    have hσ := congrFun (mem_singularCocycles_iff.1 (windingCocycle f).2) σ
    rw [singularCoboundary_apply_eq_sum] at hσ ⊢
    simp only [← map_zsmul, ← map_sum]
    rw [hσ]
    exact map_zero θ
  exact (singularCocyclesB ℤ X A 1).add_mem (key φ h) (key ψ h')

/-- A pair of winding cocycles on the image of a cycle, in winding numbers. -/
theorem linearCombination_pairCochain {A : Type} [AddCommGroup A] (φ ψ : ℤ →+ A)
    (h h' : C(X, Circle)) (G : C(Y, X)) {c : singularChain Y 1}
    (hc : singularChainBoundary Y 1 c = 0) :
    Finsupp.linearCombination ℤ (pairCochain φ ψ h h') (chainImage G c) =
      φ (windingNumber (h.comp G) (chainClass c)) +
        ψ (windingNumber (h'.comp G) (chainClass c)) := by
  rw [windingNumber_chainClass _ hc, windingNumber_chainClass _ hc]
  change Finsupp.linearCombination ℤ (pairCochain φ ψ h h') (singularChainPush 1 G c) = _
  rw [linearCombination_singularChainPush]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, ← Finset.sum_add_distrib,
    ← smul_add]
  rfl

/-- Winding numbers only depend on the composite with the map. -/
theorem windingNumber_chainImage (h : C(X, Circle)) (G : C(Y, X)) {c : singularChain Y 1}
    (hc : singularChainBoundary Y 1 c = 0) :
    windingNumber h (chainClass (chainImage G c)) = windingNumber (h.comp G) (chainClass c) := by
  rw [windingNumber_chainClass _ hc, windingNumber_chainClass _ (singularChainBoundary_chainImage G hc)]
  change Finsupp.linearCombination ℤ _ (singularChainPush 1 G c) = _
  rw [linearCombination_singularChainPush]
  rfl

end Winding

open UnknotSurgery in
/-- The cylinder over a closed 3-manifold with an orientation reversing diffeomorphism bounds two
positive copies of it: at the outgoing end, and at the incoming end turned over.  The copies are
smooth with injective differentials. -/
theorem exists_cylinder_copies (N : BordismB.ClosedOrientedManifold 3)
    (T : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (hT : N.orientation.Preserves (-N.orientation) T) :
    ∃ (g : Fin 2 → C(N.carrier, (BordismB.cylinder N).carrier)) (zN : singularChain N.carrier 3)
      (z : singularChain (BordismB.cylinder N).carrier 4),
      Function.Injective (fun x : Fin 2 × N.carrier => g x.1 x.2) ∧
      range (fun x : Fin 2 × N.carrier => g x.1 x.2) =
        (𝓡∂ 4).boundary (BordismB.cylinder N).carrier ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
        ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x)) ∧
      Manifold.IsFundamentalCycle (BordismB.cylinder N).orientation z ∧
      Manifold.IsFundamentalCycle N.orientation zN ∧
      singularChainBoundary (BordismB.cylinder N).carrier 4 z =
        ∑ j, chainImage (g j) zN ∧
      ∀ j x, BordismB.cylinderSnd N (g j x) = x ∨ BordismB.cylinderSnd N (g j x) = T x := by
  let W := BordismB.cylinder N
  obtain ⟨zN, hzN⟩ := N.exists_isFundamentalCycle
  let R : C(N.carrier, N.carrier) := ⟨T, T.continuous⟩
  have hy : Manifold.IsFundamentalCycle N.orientation (-singularChainPush 3 R zN) := by
    have h := (hzN.push_diffeomorph T hT).neg_orientation
    rwa [Manifold.Orientation.neg_neg] at h
  obtain ⟨z, hz, hdz⟩ := BordismB.exists_isFundamentalCycle_boundary_eq W hy hzN
  let g : Fin 2 → C(N.carrier, W.carrier) := ![W.outEnd, W.inEnd.comp R]
  have hdisj : ∀ x y, W.outEnd x ≠ W.inEnd y := fun x y h =>
    Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨(Manifold.halfLineMk 0, x), h⟩
  refine ⟨g, zN, z, ?_, ?_, fun j => ?_, hz, hzN, ?_, fun j x => ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    fin_cases i <;> fin_cases j
    · have hxy : x = y := (Prod.ext_iff.1 (W.injective_outCollar h)).2
      exact Prod.ext rfl hxy
    · exact absurd h (hdisj x (R y))
    · exact absurd h.symm (hdisj y (R x))
    · have hxy : T x = T y := (Prod.ext_iff.1 (W.injective_inCollar h)).2
      exact Prod.ext rfl (T.injective hxy)
  · rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    ext p
    constructor
    · rintro ⟨⟨j, x⟩, rfl⟩
      fin_cases j
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl ⟨R x, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨(1, T.symm x), congrArg W.inEnd (T.apply_symm_apply x)⟩
      · exact ⟨(0, x), rfl⟩
  · fin_cases j
    · exact ⟨BordismB.contMDiff_outEnd W, BordismB.injective_mfderiv_outEnd W⟩
    · refine ⟨(BordismB.contMDiff_inEnd W).comp T.contMDiff, fun x => ?_⟩
      change Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (W.inEnd ∘ T) x)
      rw [mfderiv_comp x ((BordismB.contMDiff_inEnd W).mdifferentiable (by simp) (T x))
        (T.mdifferentiable (by simp) x)]
      refine (BordismB.injective_mfderiv_inEnd W (T x)).comp ?_
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe T (by simp)]
      exact ContinuousLinearEquiv.injective _
  · rw [hdz, Fin.sum_univ_two, map_neg, sub_neg_eq_add, ← singularChainPush_comp]
    rfl
  · fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A loop is a cycle. -/
theorem singularChainBoundary_circleSimplex {Y : Type} [TopologicalSpace Y] (δ : C(Circle, Y)) :
    singularChainBoundary Y 1 (Finsupp.single (circleSimplex δ) 1) = 0 :=
  UnknotSurgery.singularChainBoundary_single_of_loop δ _ fun _ => rfl

namespace UnknotSurgery

/-- The meridian winds once around the circle factor. -/
theorem windingNumber_angle_meridian :
    windingNumber angle (chainClass (chainImage inclusion
      (Finsupp.single (circleSimplex meridian) 1))) = 1 := by
  rw [windingNumber_chainClass _
    (singularChainBoundary_chainImage _ (singularChainBoundary_circleSimplex _)),
    chainImage, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
  exact circleCochain_angle_meridian _ fun _ => rfl

/-- The great circle: two copies of the surgery bounded by the cylinder, each with the angle of
the cylinder restricting to the angle. -/
theorem exists_greatCircle_copies {n : ℕ}
    (h : IsSmoothCyclicBranchedCover n SphereTube.greatCircle (Manifold.sphereOrientation 3) id) :
    ∃ (oN : Manifold.Orientation (𝓡 3) Carrier) (g : Fin 2 → C(Carrier, Cylinder oN))
      (zN : singularChain Carrier 3) (z : singularChain (Cylinder oN) 4),
      IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3) id oN inclusion
        (chainClass (chainImage inclusion (Finsupp.single (circleSimplex meridian) 1))) ∧
      Function.Injective (fun x : Fin 2 × Carrier => g x.1 x.2) ∧
      range (fun x : Fin 2 × Carrier => g x.1 x.2) = (𝓡∂ 4).boundary (Cylinder oN) ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
        ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x)) ∧
      Manifold.IsFundamentalCycle (BordismB.cylinder (closed oN)).orientation z ∧
      Manifold.IsFundamentalCycle oN zN ∧
      singularChainBoundary (Cylinder oN) 4 z = ∑ j, chainImage (g j) zN ∧
      ∀ j, cylinderAngle.comp (g j) = angle := by
  obtain ⟨oN, hN⟩ := exists_isLiftMeridian h
  obtain ⟨g, zN, z, hinj, hran, hsm, hz, hzN, hdz, hg⟩ :=
    exists_cylinder_copies (closed oN) turnOver (preserves_neg_turnOver oN)
  exact ⟨oN, g, zN, z, hN, hinj, hran, hsm, hz, hzN, hdz, fun j => ContinuousMap.ext fun x =>
    (hg j x).elim (fun h => congrArg angle h)
      fun h => (congrArg angle h).trans (angle_turnOver x)⟩

end UnknotSurgery

end Knot
