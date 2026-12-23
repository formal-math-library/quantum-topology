/-
Series of cylinder functions as perturbations of singular instanton homology.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.TameSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.CylinderTerms
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularForms.PartCylinders
import Canon.Lemmas.FurtherProofs.SingularForms.PerturbationSpace
import Canon.Lemmas.FurtherProofs.SingularForms.RegularPath

/-!
# Series of cylinder functions

Over the three-sphere with cone angle `π` along a link, a series of cylinder functions with
coefficients that decay fast enough is a tame holonomy perturbation.  It is admissible if all
critical connections of the slice term are non-degenerate and all trajectories are regular.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_forall_isTame`: series are tame perturbations.
-/

open scoped Manifold Quaternion NNReal
open Set TopologicalSpace SingularInstanton
open InstantonFloer.Closed (CylinderData OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram}
  {A₀ : Form} {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
  [MeasurableSpace (ConeSphere ζ)] [BorelSpace (ConeSphere ζ)]
  {U : Opens (RegularPart (𝓡 3) (ConeSphere ζ))} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o}

/-- **Series of cylinder functions are tame perturbations**, if their coefficients decay fast
enough. -/
theorem IsSphere.exists_forall_isTame (h : IsSphere Γ.complement G A₀ R F fun x => x.1)
    (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) (hU : ∀ x, x ∈ U ↔ x.1.1 ∈ Γ.complement)
    (he : F.IsPart e fun i x => ∑ a, R x.1.1.1 i a • A₀ a x.1.1.1) (D : ℕ → CylinderData U) :
    ∃ B : ℕ → ℝ≥0, ∀ (c : ℕ → ℝ) (Q : SliceTerm F), (Summable fun i => ‖c i‖₊ * B i) →
      (∀ a, F.IsConnection a → HasSum (fun i => c i * (D i).eval e
        ((fun i x => ∑ a, R x.1.1.1 i a • A₀ a x.1.1.1) + onPart U a)) (Q.function a)) →
      Q.IsRegular → (∀ α β a (ha : Q.IsTrajectory α β a),
        Q.IsOntoAlong ha.isFlowLine.isConnectionPath) →
      ∃ f, IsTame Γ.complement G A₀ f ∧ IsAdmissible Γ G A₀ f A₀ ∧
        ∀ B ∈ configurationSpace Γ.complement G A₀,
          Q.function (toForm Γ.complement R (fun x => x.1) F (B - A₀)) = f B := by
  set V := Γ.complement
  let F' (i : ℕ) : Form → ℝ :=
    cylinderFunctional (fun j t y => ((D i).q j t y).1.1.1) (D i).h (D i).μ
  have hF (i : ℕ) := h.isCylinder_of_cylinderData hU (D i)
  choose P hP hPD using fun i => he.exists_sliceTerm (D i)
  have hPF (i) (B : Form) (hB : B ∈ configurationSpace V G A₀) :
      (P i).function (toForm V R (fun x => x.1) F (B - A₀)) = F' i B := by
    rw [hPD i _ (h.isConnection_toForm hB), h.eval_eq_cylinderFunctional hU he]
  obtain ⟨C₀, hC₀⟩ := h.exists_isPerturbationSpace (fun i => ⟨_, _, _, _, hF i, rfl⟩)
    (fun i => (hP i).1) hPF
  obtain ⟨C₁, hC₁⟩ := exists_forall_isTameSpace hG hA (F := F') fun i => ⟨_, _, _, _, hF i, by
    obtain ⟨η, hη, h1⟩ := (D i).base_q
    exact ⟨η, hη, fun j k t y ht hy => by rw [h1 j k t y ht hy]⟩, rfl⟩
  let C (i : ℕ) : ℝ := max (C₀ i) (C₁ i)
  have hC := hC₀ C fun i => le_max_left _ _
  refine ⟨fun i => (C i).toNNReal, fun c Q hc hQf hQr hQo => ?_⟩
  have hc' : c ∈ perturbationSequences C := by
    refine (NNReal.summable_coe.2 hc).congr fun i => ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hC.1 i).le, mul_comm]
    rfl
  set f : Form → ℝ := fun B => ∑' i, c i * F' i B with hf
  have hQf' (B : Form) (hB : B ∈ configurationSpace V G A₀) :
      Q.function (toForm V R (fun x => x.1) F (B - A₀)) = f B := by
    have h1 := (hQf _ (h.isConnection_toForm hB)).tsum_eq
    simp only [← h1, hf, h.eval_eq_cylinderFunctional hU he]
    rfl
  have hT := h.isTermOf hQf'
  refine ⟨f, ⟨⟨n, Γ, rfl, hG, hA⟩, F', C, hC₁ C fun i => le_max_right _ _, c, hc', fun _ _ => rfl⟩,
    ⟨fun β hβ => ?_, fun α hα β hβ A hAl => ?_, hG, ⟨F', C, hC, c, hc', rfl⟩,
      h.hasDifferentiableGradient hQf', hA, ?_⟩, hQf'⟩
  · have h1 := (h.hasInjectiveHessian_iff hT hβ.1 (h.isConnection_toForm hβ.1)).2
      (hQr _ ((h.isCritical_toForm_iff hT hβ.1).2 hβ.2))
    exact ⟨h1, h.isIrreducible_of_hasInjectiveHessian hβ.1 h1⟩
  · obtain ⟨h1, h2, h3⟩ := h.isFlowLine_toForm hT hα.1 hβ.1 hAl
    exact (h.isRegularPath_iff hT hAl.2.2.1 h1.isConnectionPath).2
      (hQo _ _ _ ⟨h1, h2, fun x => (h3 x).1, fun x => (h3 x).2⟩)
  · rw [configurationSpace, mem_ofPred_eq, sub_self]
    exact isOrbifoldSmooth_zero_direction V G A₀

end FurtherProofs.Orbifold
