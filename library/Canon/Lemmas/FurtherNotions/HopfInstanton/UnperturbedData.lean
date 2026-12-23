/-
Unperturbed auxiliary data over orbifolds of positive curvature.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Exists
import Canon.Lemmas.FurtherNotions.HopfInstanton.ExistsData
import Canon.Lemmas.FurtherNotions.HopfInstanton.RoundCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Good.PositiveTerm

/-!
# Unperturbed auxiliary data

Let the curvature term of the cylinder over the three-sphere with an orbifold metric be positive.
Then all flat singular connections are non-degenerate and all trajectories of the Chern-Simons
functional are regular.  So no perturbation is needed.  This is the case for the Hopf link with its
round metric.

## Main definition

* `FurtherNotions.HopfInstanton.roundData`: unperturbed auxiliary data of the Hopf link.

## Main results

* `FurtherNotions.HopfInstanton.eq_zero_of_hessian_eq_zero`: flat connections are non-degenerate.
* `FurtherNotions.HopfInstanton.isTame_zero`: the perturbation zero is tame.
* `FurtherNotions.HopfInstanton.isAdmissible_zero`: it is admissible for positive curvature.
-/

open scoped Manifold Quaternion NNReal
open Set TopologicalSpace
open FurtherProofs.Orbifold OrbifoldSpace SingularInstanton

noncomputable section

namespace FurtherNotions.HopfInstanton

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {c : ℝ}

/-- **Flat connections are non-degenerate** if the curvature term of the cylinder is positive. -/
theorem eq_zero_of_hessian_eq_zero (hT : T.cylinder.cover.HasPositiveTerm c) (hc : 0 < c)
    {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : (0 : SliceTerm F).IsCritical a)
    (hirr : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
    {u : SmoothSection F.imaginaryPairs} (hu : (0 : SliceTerm F).hessian ha.1 u = 0) : u = 0 := by
  set F' := F.recentre ha.1.1 with hF'
  have hs : F'.forms.IsSmooth 0 := MetricBundle.isSmooth_zero
  let u' : SmoothSection F'.imaginaryPairs :=
    .mk _ u ((QuaternionBundle.isSmooth_imaginaryPairs_recentre ha.1.1).2 u.isSmooth)
  have h1 : u' = 0 := by
    refine QuaternionBundle.eq_zero_of_hessian_eq_zero hT hc hs (fun i x => ?_)
      (fun f hf h0 hp => hirr f hf h0 ?_) (DFunLike.ext _ _ fun x => Subtype.ext ?_)
    · rw [hF', QuaternionBundle.curvature_recentre ha.1, add_zero]
      exact (add_zero _).symm.trans (ha.2 i x)
    · rw [← QuaternionBundle.gradient_recentre ha.1.1]
      exact hp
    · have h1 : (F.hessian ha.1.1 u x).1 = 0 := by
        have h2 := congrArg Subtype.val (DFunLike.congr_fun hu x)
        refine Eq.trans (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) h2
        · exact (add_zero _).symm
        · exact (add_zero _).symm
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
      · refine Eq.trans ?_ (congrArg WithLp.fst h1)
        refine (QuaternionBundle.hessian_fst hs u' x).trans
          (Eq.trans ?_ (QuaternionBundle.hessian_fst ha.1.1 u x).symm)
        rw [QuaternionBundle.divergence_recentre ha.1.1]
        simp [Ring.lie_def, u']
      · refine Eq.trans ?_ (congrArg (fun p => p.snd i) h1)
        refine (QuaternionBundle.hessian_snd hs u' x i).trans
          (Eq.trans ?_ (QuaternionBundle.hessian_snd ha.1.1 u x i).symm)
        rw [QuaternionBundle.covExtDeriv_zero, QuaternionBundle.extDeriv_recentre ha.1.1,
          QuaternionBundle.covForm_zero, QuaternionBundle.gradient_recentre ha.1.1]
        rfl
  exact DFunLike.ext _ _ fun x => DFunLike.congr_fun h1 x

end Hessian

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram}
  {A₀ : Form}

/-- The perturbation zero is tame. -/
theorem isTame_zero (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) :
    IsTame Γ.complement G A₀ fun _ => 0 := by
  obtain ⟨μ, hμ1, hμ2, hμ3, hμ4⟩ := exists_discDensity
  obtain ⟨C, hC⟩ := exists_forall_isTameSpace hG hA (F := fun _ _ => 0) fun i =>
    ⟨0, Fin.elim0, fun _ => 0, μ, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, contDiff_const, fun _ _ _ => rfl, hμ1, hμ2, hμ3, hμ4⟩,
      ⟨1, one_pos, fun j => j.elim0⟩, by
        funext B
        simp [cylinderFunctional]⟩
  exact ⟨⟨n, Γ, rfl, hG, hA⟩, _, C, hC C fun _ => le_rfl, 0,
    by simp [perturbationSequences, summable_zero], fun B _ => by simp⟩

variable {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
  {c : ℝ}

/-- **Unperturbed auxiliary data** if the curvature term of the cylinder is positive. -/
theorem isAdmissible_zero (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (h : IsSphere Γ.complement G A₀ R F fun x => x.1) (hT : T.cylinder.cover.HasPositiveTerm c)
    (hc : 0 < c) : IsAdmissible Γ G A₀ (fun _ => 0) A₀ := by
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  have _ : SecondCountableTopology (ConeSphere ζ) :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℍ[ℝ]) 1))
  have hT₀ := h.isTermOf (S := 0) (f := fun _ => 0) fun B _ => rfl
  have h0 (β) (hβ : β ∈ criticalSet Γ.complement G A₀ fun _ => 0) :
      HasInjectiveHessian Γ.complement G A₀ (fun _ => 0) β := by
    have h1 := (h.isCritical_toForm_iff hT₀ hβ.1).2 hβ.2
    exact (h.hasInjectiveHessian_iff hT₀ hβ.1 h1.1).2 fun u hu =>
      eq_zero_of_hessian_eq_zero hT hc h1 (fun f hf h2 h3 =>
        h.eq_zero_of_covForm hG hA h1.1 hf h2 h3) hu
  refine ⟨fun β hβ => ⟨h0 β hβ, h.isIrreducible_of_hasInjectiveHessian hβ.1 (h0 β hβ)⟩,
    fun α hα β hβ A hAl => ?_, hG,
    isHolonomyPerturbation_zero_of_isOpen Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
      G A₀, h.hasDifferentiableGradient (S := 0) fun B _ => rfl, hA, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.isFlowLine_toForm hT₀ hα.1 hβ.1 hAl
    refine (h.isRegularPath_iff hT₀ hAl.2.2.1 h1.isConnectionPath).2 ?_
    have h4 : (0 : SliceTerm F).IsTrajectory _ _ _ := ⟨h1, h2, fun x => (h3 x).1, fun x => (h3 x).2⟩
    exact h4.isOntoAlong finrank_euclideanSpace_fin (h.isRegular hT₀ h0) fun B hB ψ hψ _ =>
      hB.toIsSolutionOn.eq_zero_of_isObstruction hT hc.le hψ
  · rw [configurationSpace, mem_ofPred_eq, sub_self]
    exact isOrbifoldSmooth_zero_direction Γ.complement G A₀

/-- **Unperturbed auxiliary data of the Hopf link** with its arc: the round metric, the perturbation
zero and the flat connection as base point. -/
def roundData : AuxData greatHopf hopfModel where
  metric := roundGram
  perturbation _ := 0
  basepoint := hopfModel
  isAdmissible := by
    obtain ⟨ζ, T, F, R, -, h⟩ :=
      isOrbifoldMetric_roundGram.exists_isSphere isSingularModel_hopfModel
    exact isAdmissible_zero isOrbifoldMetric_roundGram isSingularModel_hopfModel h
      (hasPositiveTerm_of_isSphere h) four_pos

end FurtherNotions.HopfInstanton
