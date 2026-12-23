/-
Perturbations of singular instanton homology which keep the flat connections critical.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Injective
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice

/-!
# Auxiliary data with known critical points

If the flat connections of a link with an arc are non-degenerate, then a perturbation which makes
the trajectories regular can be chosen so that it does not change the critical points.  So the Hopf
link with an arc has auxiliary data with one class of critical points.

## Main results

* `SingularInstanton.IsOrbifoldMetric.exists_isTame_criticalSet_eq`: perturbations which keep the
  critical points.
* `SingularInstanton.exists_auxData_greatHopf`: auxiliary data of the Hopf link.
-/

open scoped Manifold Quaternion NNReal
open Set

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold OrbifoldSpace

/-- **Perturbations which keep the critical points.**  If the flat connections are non-degenerate,
there is a tame perturbation with regular trajectories, the same critical points and the same
Hessians at these points. -/
theorem IsOrbifoldMetric.exists_isTame_criticalSet_eq {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {A₀ : Form}
    (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (h0 : ∀ β ∈ criticalSet Γ.complement G A₀ (fun _ => 0),
      HasInjectiveHessian Γ.complement G A₀ (fun _ => 0) β) :
    ∃ f, IsTame Γ.complement G A₀ f ∧ IsAdmissible Γ G A₀ f A₀ ∧
      criticalSet Γ.complement G A₀ f = criticalSet Γ.complement G A₀ (fun _ => 0) ∧
      ∀ β ∈ criticalSet Γ.complement G A₀ (fun _ => 0), ∀ u, IsOrbifoldSmooth Γ.complement G A₀ u →
        ∀ a, ∀ x ∈ Γ.complement,
          HasDerivAt (fun s : ℝ => variation Γ.complement f (β + s • u.2) a x) 0 0 := by
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  have _ : SecondCountableTopology (ConeSphere ζ) :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℍ[ℝ]) 1))
  obtain ⟨U, o, e, hU, he⟩ := h.exists_isPart fun y => mem_regular_coneSphere hζ
  have hf := h.isTermOf (S := 0) (f := fun _ => 0) fun _ _ => rfl
  obtain ⟨D, B, hD⟩ := (h.isRegular hf h0).exists_cylinderData_isRegularWith_empty
    (SliceTerm.isSmoothTerm_ofField .zero) he
  obtain ⟨C, hC⟩ := h.exists_forall_isTame hG hA hU he D
  obtain ⟨δ, hδ, s, hs, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have hsum (b : ℕ → ℝ≥0) (hb : ∀ i, b i ≤ B i + C i) :
      Summable fun i => δ i / (1 + B i + C i) * b i := by
    refine NNReal.summable_of_le (fun i => ?_) hs.summable
    rw [div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ zero_le zero_le (mul_le_mul' le_rfl ((hb i).trans ?_))
    rw [add_assoc]
    exact le_add_self
  obtain ⟨c, W, hc, -, hW, hr, hcrit, hess, hreg⟩ := hD (fun i => δ i / (1 + B i + C i))
    (fun i => by have := hδ i; positivity) (hsum B fun i => le_self_add)
  obtain ⟨f, h1, h2, h3⟩ := hC c (0 + W)
    (NNReal.summable_of_le (fun i => mul_le_mul' (by exact_mod_cast hc i) le_rfl)
      (hsum C fun i => le_add_self)) (fun a ha => by
        rw [SliceTerm.add_function]
        exact (zero_add (W.function a)).symm ▸ hW a ha) hr
    fun α β a ha => ha.isOntoAlong finrank_euclideanSpace_fin hr hreg
  refine ⟨f, h1, h2, Set.ext fun β => ⟨fun hβ => ⟨hβ.1, ?_⟩, fun hβ => ⟨hβ.1, ?_⟩⟩,
    fun β hβ u hu a q hq => ?_⟩
  · exact (h.isCritical_toForm_iff hf hβ.1).1
      ((hcrit _).1 ((h.isCritical_toForm_iff (h.isTermOf h3) hβ.1).2 hβ.2))
  · exact (h.isCritical_toForm_iff (h.isTermOf h3) hβ.1).1
      ((hcrit _).2 ((h.isCritical_toForm_iff hf hβ.1).2 hβ.2))
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    have h4 := congrFun (hess _ _ ((h.isCritical_toForm_iff hf hβ.1).2 hβ.2)
      ⟨(MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hu)).2,
        fun x => (h.re_toSection hu x).2⟩) x
    obtain ⟨L, hL⟩ := h.exists_starOne_eq hq a
    refine (h.hasDerivAt_variation h3 hβ.1 hu a hq).congr_deriv ?_
    exact (hL _).trans ((congrArg L ((zero_add _).trans h4)).trans (map_zero L))

/-- **Auxiliary data of the Hopf link** with its arc: for the cone metric there is a tame
perturbation for which the flat connections are the critical points.  The model is the base point,
and the perturbation has no Hessian there. -/
theorem exists_auxData_greatHopf : ∃ a : AuxData greatHopf hopfModel,
    a.metric = coneMetric hopfFn ∧
      IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
      criticalSet greatHopf.complement a.metric hopfModel a.perturbation =
        criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel (fun _ => 0) ∧
      a.basepoint = hopfModel ∧
      ∀ u, IsOrbifoldSmooth greatHopf.complement a.metric hopfModel u → ∀ i,
        ∀ x ∈ greatHopf.complement, HasDerivAt (fun s : ℝ =>
          variation greatHopf.complement a.perturbation (hopfModel + s • u.2) i x) 0 0 := by
  obtain ⟨f, h1, h2, h3, h4⟩ := (GaugeAnalysis.isOrbifoldMetric_coneMetric
    isDefiningFunction_hopfFn).exists_isTame_criticalSet_eq isSingularModel_hopfModel
      fun _ => GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf
  exact ⟨⟨_, f, _, h2⟩, rfl, h1, h3, rfl, h4 _ GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet⟩

end SingularInstanton
