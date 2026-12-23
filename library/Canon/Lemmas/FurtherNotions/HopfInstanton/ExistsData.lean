/-
Auxiliary data with the flat connections as critical points.
-/
import Canon.Lemmas.InstantonFloer.TameSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.RegularSeries
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.SingularForms.FlatSections
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularForms.PartCylinders
import Canon.Lemmas.FurtherProofs.SingularForms.PerturbationSpace
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice

/-!
# Auxiliary data with the flat connections as critical points

Let all flat singular connections of a link with an arc be non-degenerate.  Then there is a tame
holonomy perturbation for which all trajectories are regular, and which has no other critical points
than the flat connections.

## Main results

* `FurtherNotions.HopfInstanton.exists_regular_series`: series of cylinder functions which keep the
  critical connections.
* `FurtherNotions.HopfInstanton.exists_isTame_of_hasInjectiveHessian`: tame auxiliary data with the flat
  connections as critical points.
-/

open scoped Manifold Quaternion NNReal
open Set TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame)
open FurtherProofs.Orbifold OrbifoldSpace SingularInstanton

noncomputable section

namespace FurtherNotions.HopfInstanton

section Series

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsInvolutive (𝓡 3) X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  {A₀ : InstantonFloer.Closed.Form U} {S : SliceTerm F}

/-- Let all critical connections be non-degenerate.  Then a series of cylinder functions over the
part, with coefficients as small as one likes, makes the linearised equation onto along all
trajectories and does not change the critical connections and the Hessians there. -/
theorem exists_regular_series (h : F.IsPart e A₀) (hS : S.IsRegular) (hS' : S.IsSmoothTerm) :
    ∃ D : ℕ → CylinderData U, ∀ B : ℕ → ℝ≥0, ∃ (c : ℕ → ℝ) (P : SliceTerm F),
      (Summable fun i => ‖c i‖₊ * B i) ∧ P.IsSmoothTerm ∧ P.IsRegular ∧
      (∀ a, F.IsConnection a → HasSum (fun i => c i * (D i).eval e (A₀ + onPart U a))
        (P.function a - S.function a)) ∧ (∀ a, P.IsCritical a ↔ S.IsCritical a) ∧
      (∀ a, S.IsCritical a → ∀ b, F.IsConnection b → P.deriv a b = S.deriv a b) ∧
      ∀ α β a (ha : P.IsTrajectory α β a), P.IsOntoAlong ha.isFlowLine.isConnectionPath := by
  obtain ⟨D, B', hD⟩ := hS.exists_cylinderData_isRegularWith_empty hS' h
  refine ⟨D, fun B => ?_⟩
  obtain ⟨δ, hδ, s, hs, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have hB (b : ℕ → ℝ≥0) (hb : ∀ i, b i ≤ B' i + B i) :
      Summable fun i => δ i / (1 + B' i + B i) * b i := by
    refine NNReal.summable_of_le (fun i => ?_) hs.summable
    rw [div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ zero_le zero_le (mul_le_mul' le_rfl ((hb i).trans ?_))
    rw [add_assoc]
    exact le_add_self
  obtain ⟨c, W, hc, hW, hW1, hr, hcr, hd, hreg⟩ := hD (fun i => δ i / (1 + B' i + B i))
    (fun i => by have := hδ i; positivity) (hB B' fun i => le_self_add)
  refine ⟨c, S + W, NNReal.summable_of_le (fun i => mul_le_mul' (by exact_mod_cast hc i) le_rfl)
    (hB B fun i => le_add_self), SliceTerm.isSmoothTerm_ofField (hS'.add hW), hr, fun a ha => ?_,
    hcr, fun a ha b hb => add_eq_left.2 (hd a b ha hb),
    fun α β a ha => ha.isOntoAlong finrank_euclideanSpace_fin hr hreg⟩
  rw [SliceTerm.add_function, add_sub_cancel_left]
  exact hW1 a ha

end Series

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ : Form}

/-- **Auxiliary data with the flat connections as critical points.**  If all flat singular
connections are non-degenerate, then some tame holonomy perturbation makes all trajectories regular
and has the flat connections as critical points, with the same Hessians. -/
theorem exists_isTame_of_hasInjectiveHessian (hG : IsOrbifoldMetric Γ G)
    (hA : IsSingularModel Γ A₀) (h0 : ∀ β ∈ criticalSet Γ.complement G A₀ (fun _ => 0),
      HasInjectiveHessian Γ.complement G A₀ (fun _ => 0) β) :
    ∃ f, IsTame Γ.complement G A₀ f ∧ IsAdmissible Γ G A₀ f A₀ ∧
      criticalSet Γ.complement G A₀ f = criticalSet Γ.complement G A₀ (fun _ => 0) ∧
      ∀ β ∈ criticalSet Γ.complement G A₀ f, ∀ u, IsOrbifoldSmooth Γ.complement G A₀ u →
        ∀ a, ∀ x ∈ Γ.complement, starTwo G (fun b y =>
          deriv (fun s : ℝ => variation Γ.complement f (β + s • u.2) b y) 0) a x = 0 := by
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  have _ : SecondCountableTopology (ConeSphere ζ) :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℍ[ℝ]) 1))
  set V := Γ.complement
  -- cylinder functions over the trivial part
  obtain ⟨U, o, e, hU, he⟩ := h.exists_isPart fun y => mem_regular_coneSphere hζ
  have hT₀ := h.isTermOf (S := 0) (f := fun _ => 0) fun B _ => rfl
  obtain ⟨D, hD⟩ := exists_regular_series he (h.isRegular hT₀ h0)
    (SliceTerm.isSmoothTerm_ofField .zero)
  -- the weights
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
  -- the perturbation
  obtain ⟨c, Q, hc, hQ, hQr, hQf, hQc, hQd, hQo⟩ := hD fun i => (C i).toNNReal
  have hc' : c ∈ perturbationSequences C := by
    refine (NNReal.summable_coe.2 hc).congr fun i => ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hC.1 i).le, mul_comm]
    rfl
  set f : Form → ℝ := fun B => ∑' i, c i * F' i B with hf
  have hQf' (B : Form) (hB : B ∈ configurationSpace V G A₀) :
      Q.function (toForm V R (fun x => x.1) F (B - A₀)) = f B := by
    have h1 := (hQf _ (h.isConnection_toForm hB)).tsum_eq
    rw [SliceTerm.zero_function, sub_zero] at h1
    simp only [← h1, hf, h.eval_eq_cylinderFunctional hU he]
    rfl
  have hT := h.isTermOf hQf'
  refine ⟨f, ⟨⟨n, Γ, rfl, hG, hA⟩, F', C, hC₁ C fun i => le_max_right _ _, c, hc', fun _ _ => rfl⟩,
    ⟨fun β hβ => ?_, fun α hα β hβ A hAl => ?_, hG, ⟨F', C, hC, c, hc', rfl⟩,
    h.hasDifferentiableGradient hQf', hA, ?_⟩, Set.ext fun β => and_congr_right fun hβ => ?_,
    fun β hβ u hu a x hx => ?_⟩
  · have h1 := (h.hasInjectiveHessian_iff hT hβ.1 (h.isConnection_toForm hβ.1)).2
      (hQr _ ((h.isCritical_toForm_iff hT hβ.1).2 hβ.2))
    exact ⟨h1, h.isIrreducible_of_hasInjectiveHessian hβ.1 h1⟩
  · obtain ⟨h1, h2, h3⟩ := h.isFlowLine_toForm hT hα.1 hβ.1 hAl
    exact (h.isRegularPath_iff hT hAl.2.2.1 h1.isConnectionPath).2
      (hQo _ _ _ ⟨h1, h2, fun x => (h3 x).1, fun x => (h3 x).2⟩)
  · rw [configurationSpace, mem_ofPred_eq, sub_self]
    exact isOrbifoldSmooth_zero_direction V G A₀
  · rw [← h.isCritical_toForm_iff hT hβ, hQc, h.isCritical_toForm_iff hT₀ hβ]
  · obtain ⟨y, rfl⟩ := h.subset_range hx
    have h1 := (hQc _).1 ((h.isCritical_toForm_iff hT hβ.1).2 hβ.2)
    have h2 := (h.readPair_perturbedHessian hT hβ.1 hu hx).trans
      (Eq.trans (by rw [hQd _ h1 _ ⟨(MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hu)).2,
        fun x => (h.re_toSection hu x).2⟩]) (h.readPair_perturbedHessian hT₀ hβ.1 hu hx).symm)
    have h3 (B : Form) : variation V (fun _ => 0) B = 0 :=
      variation_const Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter 0 B
    refine (add_left_cancel (((h.readPair_inj hx).1 h2).2 a)).trans ?_
    simp [h3, starTwo]

end FurtherNotions.HopfInstanton
