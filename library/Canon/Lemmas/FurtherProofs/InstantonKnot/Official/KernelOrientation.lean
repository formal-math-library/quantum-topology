/-
A basis of the kernel along a trajectory orients it in one way.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectorySigns

/-!
# Orientations of the kernel along a trajectory

The linearised operator along a trajectory of the instanton complex is onto for good data, and its
kernel is the tangent space of the moduli space.

## Main results

* `FurtherProofs.InstantonKnot.Official.eq_of_isKernelOrientation`: **a basis of the kernel gives
  one orientation.**
* `FurtherProofs.InstantonKnot.Official.existsUnique_sum_smul_eq`: the vectors which orient the
  kernel are a basis of it.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M] [Nonempty M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {P : BifoldBundle A} {w : Set M}
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {ξ : UnitField g}
  {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}
  {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
  (hB : IsFlowLine g π L α β B)

include ho hA hα hβ hB

/-- **A basis of the kernel gives one orientation** of the determinant line of the linearised
operator along a trajectory. -/
theorem eq_of_isKernelOrientation {k : ℕ} {v : Fin k → FramePairPath A}
    {o o' : DetOrientation P (pathOperator ξ π L B fun _ => 0)}
    (h : DetOrientation.IsGivenByKernel o v) (h' : DetOrientation.IsGivenByKernel o' v) :
    o = o' := by
  obtain ⟨hv, b, ⟨hb, rfl⟩, hbm, h1⟩ := h
  obtain ⟨-, c, ⟨hc, rfl⟩, hcm, h2⟩ := h'
  replace hv (j) := And.intro (mem_weightedSections_of_mem_cylinderSections (hv j).1) (hv j).2.1
  refine Quot.sound (show HasRelSign P _ b c 1 from ?_)
  obtain ⟨⟨K, hK⟩, -⟩ := exists_isSlidingFamily_of_isFlowLine (I := I) ho hA ξ hα hβ hB
  have hl : IsLinearMap ℝ fun u : weightedSubmodule P => pathOperator ξ π L B (fun _ => 0) u :=
    ⟨fun u v => by simpa using pathOperator_add_smul π L ho ξ hB.1 (fun _ => 0) u.2 v.2 1,
      fun c v => by
        simpa [pathOperator_zero ho ξ π L hB.1] using pathOperator_add_smul π L ho ξ hB.1
          (fun _ => 0) (weightedSubmodule P).zero_mem v.2 c⟩
  have he : switchedOperator ξ π L (closedPath α β B) ⊤ 0 = pathOperator ξ π L B fun _ => 0 :=
    switchedOperator_top_zero ..
  rw [← he] at hb hc hv hl ⊢
  refine (hK.hasRelSign_iff hb hc).2 ?_
  have h3 := ((hK.isFraming_iff _ _).1 hb).2
  have h4 := ((hK.isFraming_iff _ _).1 hc).2
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := c
  obtain rfl : m = 0 := hbm
  obtain rfl : m' = 0 := hcm
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨e, h2⟩ := h2
  obtain rfl : n' = n := e
  have h5 := FarFloer.Signs.relSign_mul_sign_det (U0 := weightedSubmodule P)
    (T0 := weightedSubmodule P) hl h3 h4 (fun j => (hv j).1) fun j => (hv j).2
  have h6 : SignType.sign (FarFloer.Signs.valueMatrix Q' v).det = 1 := sign_pos h2
  have h7 : SignType.sign (FarFloer.Signs.valueMatrix Q v).det = 1 := sign_pos h1
  simp only [h6, h7, SignType.coe_one, mul_one] at h5
  exact h5

/-- **The vectors which orient the kernel are a basis of it.** -/
theorem existsUnique_sum_smul_eq {k : ℕ} {v : Fin k → FramePairPath A}
    {o : DetOrientation P (pathOperator ξ π L B fun _ => 0)}
    (h : DetOrientation.IsGivenByKernel o v)
    {u : FramePairPath A} (hu : u ∈ weightedSections P)
    (h0 : pathOperator ξ π L B (fun _ => 0) u = 0) : ∃! c : Fin k → ℝ, ∑ j, c j • v j = u := by
  obtain ⟨hv, b, ⟨hb, rfl⟩, hbm, h1⟩ := h
  replace hv (j) := And.intro (mem_weightedSections_of_mem_cylinderSections (hv j).1) (hv j).2.1
  obtain ⟨⟨K, hK⟩, -⟩ := exists_isSlidingFamily_of_isFlowLine (I := I) ho hA ξ hα hβ hB
  have hl : IsLinearMap ℝ fun u : weightedSubmodule P => pathOperator ξ π L B (fun _ => 0) u :=
    ⟨fun u v => by simpa using pathOperator_add_smul π L ho ξ hB.1 (fun _ => 0) u.2 v.2 1,
      fun c v => by
        simpa [pathOperator_zero ho ξ π L hB.1] using pathOperator_add_smul π L ho ξ hB.1
          (fun _ => 0) (weightedSubmodule P).zero_mem v.2 c⟩
  have he : switchedOperator ξ π L (closedPath α β B) ⊤ 0 = pathOperator ξ π L B fun _ => 0 :=
    switchedOperator_top_zero ..
  rw [← he] at hb hv hl h0
  have h3 := ((hK.isFraming_iff _ _).1 hb).2
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain rfl : m = 0 := hbm
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨-, -, hadd, hsmul, huniq⟩ := h3
  obtain ⟨D, hD⟩ : ∃ D : weightedSubmodule P →ₗ[ℝ] FramePairPath A, ∀ u,
      D u = switchedOperator ξ π L (closedPath α β B) ⊤ 0 u := ⟨hl.mk' _, fun _ => rfl⟩
  let q : weightedSubmodule P →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun u => Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  let w (j) : weightedSubmodule P := ⟨v j, (hv j).1⟩
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Q (v j) i
  have hR : IsUnit R.det := (ne_of_gt (show 0 < R.det from h1)).isUnit
  have hq (c : Fin n → ℝ) : q (∑ j, c j • w j) = R.mulVec c := by
    rw [map_sum]
    funext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hw (c : Fin n → ℝ) : ((∑ j, c j • w j : weightedSubmodule P) : FramePairPath A) =
      ∑ j, c j • v j := by
    simp [w]
  have hx (x : weightedSubmodule P) (hx : D x = 0) (hx' : q x = q ⟨u, hu⟩) : x = ⟨u, hu⟩ := by
    have h2 (x : weightedSubmodule P) (h : D x = 0) : Border.extend
        (switchedOperator ξ π L (closedPath α β B) ⊤ 0) ψ Q N (x.1, 0) = (0, q x) :=
      Prod.ext ((add_zero _).trans ((hD x).symm.trans h))
        (by simp only [Border.extend, Matrix.mulVec_zero, add_zero]; rfl)
    exact Subtype.ext (congrArg Prod.fst ((huniq 0 (weightedSubmodule P).zero_mem _).unique
      (y₁ := (x.1, 0)) (y₂ := (u, 0)) ⟨x.2, (h2 x hx).trans (congrArg (Prod.mk 0) hx')⟩
      ⟨hu, h2 ⟨u, hu⟩ ((hD _).trans h0)⟩))
  refine ⟨R⁻¹.mulVec (q ⟨u, hu⟩), ?_, fun c hc => ?_⟩
  · refine (hw _).symm.trans (congrArg Subtype.val (hx _ ?_ ?_))
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, hD, (hv j).2, smul_zero]
    · rw [hq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]
  · have h2 : q (∑ j, c j • w j) = q ⟨u, hu⟩ := congrArg q (Subtype.ext ((hw c).trans hc))
    rw [← h2, hq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]

end FurtherProofs.InstantonKnot.Official
