/-
Functions on the boundary of a polarised manifold with given derivative at a point.
-/
import Canon.Bordism.Cylinder
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.ExistsMFDerivEq

/-!
# Functions on the boundary with given derivative at a point

In every dimension at least two there is a polarised manifold with boundary in both representations,
a cylinder over a sphere.  On each part of its boundary some function has a derivative that is not
zero.

## Main results

* `FurtherNotions.BVBFV.exists_polarisedManifold`
* `FurtherNotions.BVBFV.exists_function_extDeriv_eq_one`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

/-- **In every dimension at least two** there is a manifold with boundary in both
representations. -/
theorem exists_polarisedManifold (n : ℕ) [NeZero n] :
    ∃ P : PolarisedManifold n, P.aPart.Nonempty ∧ P.bPart.Nonempty := by
  let S := BordismB.ClosedOrientedManifold.sphere n
  let W := BordismB.cylinder S
  have y : S.carrier := (BordismB.ClosedOrientedManifold.nonempty_sphere_carrier n).some
  exact ⟨{ M := W.carrier
           orientation := W.orientation
           N := S.carrier ⊕ S.carrier
           boundaryOrientation := (-S.orientation).sum S.orientation
           incl := Sum.elim W.inEnd W.outEnd
           smooth_incl := W.contMDiff_sumElim_ends
           isBoundary := W.isBoundary_sumElim_ends
           aPart := range Sum.inl
           isClopen_aPart := isClopen_range_inl }, ⟨Sum.inl y, y, rfl⟩, Sum.inr y, by
      rintro ⟨x, hx⟩
      exact Sum.inl_ne_inr hx⟩

/-- **A function on a part of the boundary with derivative one** at a point of the part, along some
tangent vector. -/
theorem exists_function_extDeriv_eq_one {n : ℕ} [NeZero n] {P : PolarisedManifold n} {t : Set P.N}
    (ht : IsClopen t) {y : P.N} (hy : y ∈ t) :
    ∃ (η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ) (v : TangentSpace (𝓡 n) y),
      Manifold.IsSmoothForm (𝓡 n) η ∧ (∀ z ∉ t, η z = 0) ∧
        Manifold.extDeriv (𝓡 n) η y ![v] = 1 := by
  classical
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_contMDiffMap_mfderiv_eq (E := EuclideanSpace ℝ (Fin n)) y
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hin : ∀ z ∈ t, (fun z => if z ∈ t then φ z else 0) =ᶠ[nhds z] φ := fun z hz =>
    Filter.eventually_of_mem (ht.isOpen.mem_nhds hz) fun w hw => if_pos hw
  have hsmooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z => if z ∈ t then φ z else 0 := fun z => by
    by_cases hz : z ∈ t
    · exact φ.contMDiff.contMDiffAt.congr_of_eventuallyEq (hin z hz)
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ht.compl.isOpen.mem_nhds hz) fun w hw => if_neg hw)
  refine ⟨_, (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)),
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 hsmooth, fun z hz => ?_,
    (Manifold.extDeriv_constOfIsEmpty_apply _ y ((hsmooth y).mdifferentiableAt (by simp)) _).trans
      ?_⟩
  · ext v
    exact if_neg hz
  · rw [(hin y hy).mfderiv_eq, hφ]
    exact (PiLp.single_apply 2 ℝ i 1 i).trans (if_pos rfl)

end FurtherNotions.BVBFV
