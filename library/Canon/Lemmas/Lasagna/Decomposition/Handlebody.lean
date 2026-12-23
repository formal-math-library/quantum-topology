/-
The second homology of a 2-handlebody.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Algebra.DirectSum.Module

/-!
# The second homology of a 2-handlebody

The trace of `m` tubes is the ball with `m` handles `D² × D²` attached.  Off the cores it retracts
onto the ball, the open handles are contractible, and the two meet in `m` copies of a thickened
circle.  So by Mayer–Vietoris its second homology is free of rank `m`.

## Main results

* `AlgebraicTopology.nonempty_homologyOne_fin_prod_linearEquiv`: finitely many spaces with the
  homotopy type of the circle.
* `AlgebraicTopology.nonempty_homologyTwo_of_handles`: a contractible set with 2-handles attached.
* `Kirby.nonempty_homologyTwo_twoHandlebody`: the second homology of a 2-handlebody.
-/

open scoped Manifold ContDiff
open CategoryTheory Limits Metric Set

noncomputable section

namespace AlgebraicTopology

open SingularHomology

/-- The first homology of `m` copies of a space homotopy equivalent to the circle is `ℤᵐ`. -/
theorem nonempty_homologyOne_fin_prod_linearEquiv {Y : Type} [TopologicalSpace Y] {m : ℕ}
    (e : ContinuousMap.HomotopyEquiv Y Circle) :
    Nonempty (((singularHomologyB ℤ 1).obj (TopCat.of (Fin m × Y))) ≃ₗ[ℤ] (Fin m → ℤ)) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let W : Fin m → Set (Fin m × Y) := fun i => {i} ×ˢ univ
  have hW : ⋃ i, W i = univ := eq_univ_of_forall fun p => mem_iUnion.2 ⟨p.1, rfl, trivial⟩
  have hb := bijective_toModule_homologyMap_iUnion (R := ℤ) W
    (fun i j h => disjoint_left.2 fun p hp hq => h (hp.1.symm.trans hq.1))
    (fun i => ⟨W i, (isOpen_discrete _).prod isOpen_univ,
      inter_eq_left.2 (subset_iUnion W i)⟩) 1
  obtain ⟨c⟩ := nonempty_singularHomology_sphere_linearEquiv (M := Z) (d := 1) one_ne_zero
  let piece : ∀ i, (singularChainComplexB ℤ (W i)).homology 1 ≃ₗ[ℤ] ℤ := fun i =>
    ((singularHomologyLinearEquivOfHomotopyEquiv Z 1
      ((((Homeomorph.Set.prod ({i} : Set (Fin m)) (univ : Set Y)).trans
        ((Homeomorph.uniqueProd _ _).trans (Homeomorph.Set.univ Y))).toHomotopyEquiv.trans e).trans
          Circle.homeomorphEuclideanSphere.toHomotopyEquiv)).trans c).trans ULift.moduleEquiv
  exact ⟨(((singularHomologyLinearEquivOfHomotopyEquiv Z 1
    ((Homeomorph.Set.univ (Fin m × Y)).symm.trans
      (Homeomorph.setCongr hW.symm)).toHomotopyEquiv).trans
      (LinearEquiv.ofBijective _ hb).symm).trans (DFinsupp.mapRange.linearEquiv piece)).trans
      (DirectSum.linearEquivFunOnFintype ℤ (Fin m) fun _ => ℤ)⟩

/-- The second homology of a contractible closed set with `m` handles `D² × K` attached along
`S¹ × K`, for contractible `K`, is `ℤᵐ`. -/
theorem nonempty_homologyTwo_of_handles {X K : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] [ContractibleSpace K] {m : ℕ} {A : Set X}
    [ContractibleSpace A] (hA : IsClosed A)
    (e : Fin m → closedBall (0 : ℂ) 1 × K → X) (he : ∀ i, Continuous (e i))
    (hinj : ∀ i j p q, e i p = e j q → i = j ∧ p = q)
    (hcov : ∀ x, x ∈ A ∨ ∃ i p, e i p = x)
    (hbd : ∀ i p, e i p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1) :
    Nonempty (((singularHomologyB ℤ 2).obj (TopCat.of X)) ≃ₗ[ℤ] (Fin m → ℤ)) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨U, V, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eI⟩⟩ := exists_cover_of_handles hA e he hinj hcov hbd
  have := eU.symm.contractibleSpace
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  obtain ⟨eB⟩ := ContractibleSpace.hequiv_unit (ball (0 : ℂ) 1)
  obtain ⟨eK⟩ := ContractibleSpace.hequiv_unit K
  obtain ⟨eT⟩ := ContractibleSpace.hequiv_unit (Ioo (0 : ℝ) 1)
  have hU : ∀ k, k ≠ 0 → IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).obj
      (TopCat.of U)) := fun k hk =>
    isZero_singularHomologyFunctor_of_contractibleSpace Z hk U
  have hV : ∀ k, k ≠ 0 → IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).obj
      (TopCat.of V)) := fun k hk => by
    refine ModuleCat.isZero_iff_subsingleton.2 ?_
    have hd : ContinuousMap.HomotopyEquiv V (Fin m) :=
      eV.symm.toHomotopyEquiv.trans (((ContinuousMap.HomotopyEquiv.refl (Fin m)).prodCongr
        ((eB.prodCongr eK).trans (Homeomorph.prodPUnit _).toHomotopyEquiv)).trans
          (Homeomorph.prodPUnit _).toHomotopyEquiv)
    have := subsingleton_singularHomology_of_contractibleSpace_fibres Z
      (ℓ := (id : Fin m → Fin m)) continuous_id (fun j => ?_) hk
    · exact (singularHomologyLinearEquivOfHomotopyEquiv Z k hd).toEquiv.subsingleton
    · have : Unique ((id : Fin m → Fin m) ⁻¹' {j}) :=
        ⟨⟨⟨j, rfl⟩⟩, fun p => Subtype.ext p.2⟩
      exact inferInstance
  have := isIso_mayerVietorisδ Z U V hUV 1 (hU 1 one_ne_zero) (hV 1 one_ne_zero)
    (hU 2 two_ne_zero) (hV 2 two_ne_zero)
  obtain ⟨l⟩ := nonempty_homologyOne_fin_prod_linearEquiv (m := m)
    (((((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr eK).trans
      (Homeomorph.prodPUnit Circle).toHomotopyEquiv).prodCongr eT).trans
        (Homeomorph.prodPUnit Circle).toHomotopyEquiv)
  exact ⟨((asIso (mayerVietorisδ Z U V hUV 1)).toLinearEquiv.trans
    (singularHomologyLinearEquivOfHomotopyEquiv Z 1 eI.symm.toHomotopyEquiv)).trans l⟩

end AlgebraicTopology

namespace Kirby

/-- The second homology of a 2-handlebody of a link with `m` components is `ℤᵐ`. -/
theorem nonempty_homologyTwo_twoHandlebody {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {W : Type}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
    (hW : IsTwoHandlebody L W o) :
    Nonempty (((AlgebraicTopology.singularHomologyB ℤ 2).obj (TopCat.of W)) ≃ₗ[ℤ]
      (Fin m → ℤ)) := by
  obtain ⟨-, T, -, φ, -⟩ := hW
  set t := attachingMap T with ht
  have hc : ∀ i, Continuous (t i) := continuous_attachingMap T
  have := Trace.t2Space t hc
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (range (Trace.ball t)) := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    exact (Trace.isClosedEmbedding_ball t hc).isEmbedding.toHomeomorph.symm.contractibleSpace
  obtain ⟨l⟩ := AlgebraicTopology.nonempty_homologyTwo_of_handles
    (Trace.isClosedEmbedding_ball t hc).isClosed_range (Trace.handle t) (Trace.continuous_handle t)
    (fun i j p q h => Trace.handle_injective t (attachingMap_injective T) h)
    (fun x => (Trace.exists_ball_or_handle t x).imp id fun ⟨i, q, h⟩ => ⟨i, q, h⟩)
    (fun i p => ⟨fun ⟨x, hx⟩ => ((Trace.ball_eq_handle_iff t).1 hx).1, fun h =>
      ⟨_, (Trace.ball_eq_handle_iff t).2 ⟨h, rfl⟩⟩⟩)
  exact ⟨(AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 φ.symm.toHomotopyEquiv).trans l⟩

end Kirby

end
