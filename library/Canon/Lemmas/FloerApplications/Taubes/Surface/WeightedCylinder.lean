/-
Functions with exponential weights on the cylinder over the circle, in L².
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.EndPotentials
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions

/-!
# Exponential weights on the cylinder

The product with the exponential of `r s` carries the functions on the cylinder that decay fast as
`s → ∞` and grow less than every exponential as `s → -∞` to functions that decay at both ends.  So
an operator `∂/∂s + i ∂/∂t + S` on these functions is realised by the bounded operator from `L²_1`
to `L²` with the term `S - r`.

## Main definition

* `FarFloer.Taubes.weightedSquare`: decaying functions in `L²`.

## Main results

* `FarFloer.Taubes.IsEndPotential.realises_weightedSquare`: the operator.
* `FarFloer.Taubes.exists_weightedCylinderSpaces`: exponential weights in `L²`.
-/

open Complex EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {r δ : ℝ} {f : CylinderField}

/-- Decaying functions after the product with an exponential, on the cylinder. -/
theorem contMDiff_expWeight (hf : f ∈ decayingFields δ) (r : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (onCylinder fun p => (Real.exp (r * p.1) * f p.1 p.2 : ℂ)) := by
  have h := GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (r * s)) (by fun_prop) hf.1
  exact contMDiff_onCylinder h.smooth h.periodic

theorem onCylinder_expWeight (hf : f ∈ decayingFields δ) (r s t : ℝ) :
    onCylinder (fun p => (Real.exp (r * p.1) * f p.1 p.2 : ℂ))
      (s, Circle.exp (2 * Real.pi * t)) = Real.exp (r * s) * f s t :=
  onCylinder_exp (f := fun p => (Real.exp (r * p.1) * f p.1 p.2 : ℂ))
    (fun s t => by rw [hf.1.periodic s t]) s t

/-- They are square integrable. -/
theorem memLp_expWeight (hr : 0 < r) (hrδ : r < δ) (hf : f ∈ decayingFields δ) :
    MemLp (onCylinder fun p => (Real.exp (r * p.1) * f p.1 p.2 : ℂ)) 2
      circleMetric.cylinder.volume := by
  obtain ⟨C, κ, hκ, h⟩ := exists_norm_exp_mul_le_exp hr hrδ hf
  exact memLp_of_norm_le (contMDiff_expWeight hf r).continuous hκ fun p => h (p.1, _)

/-- Decaying functions after the product with an exponential, in `L²`. -/
def weightedSquare (hr : 0 < r) (hrδ : r < δ) :
    WeakSpaces (decayingFields δ) CylinderSobolev CylinderSquare where
  value := {
    toFun f := (memLp_expWeight hr hrδ f.2).toLp _
    map_add' f g := (MemLp.toLp_congr _ ((memLp_expWeight hr hrδ f.2).add
      (memLp_expWeight hr hrδ g.2)) (ae_of_all _ fun p => mul_add _ _ _)).trans (MemLp.toLp_add _ _)
    map_smul' c f := (MemLp.toLp_congr _ ((memLp_expWeight hr hrδ f.2).const_smul c)
      (ae_of_all _ fun p => mul_smul_comm c (Real.exp (r * p.1) : ℂ) _)).trans
        (MemLp.toLp_const_smul _ _) }
  incl := (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue
  value_injective f g h := by
    have h1 := (Continuous.ae_eq_iff_eq _ (contMDiff_expWeight f.2 r).continuous
      (contMDiff_expWeight g.2 r).continuous).1 
        (((memLp_expWeight hr hrδ f.2).toLp_eq_toLp_iff (memLp_expWeight hr hrδ g.2)).1 h)
    refine Subtype.ext (funext₂ fun s t => ?_)
    have h2 := congrFun h1 (s, Circle.exp (2 * Real.pi * t))
    rw [onCylinder_expWeight f.2, onCylinder_expWeight g.2] at h2
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_ne_zero (r * s))) h2
  incl_injective := MetricBundle.injective_jetValue _
  denseRange_value := by
    set F := MetricBundle.trivial circleMetric.cylinder ℂ
    refine fun G => closure_minimal (range_subset_iff.2 fun J => ?_) isClosed_closure
      (F.denseRange_jetValue G)
    refine MetricBundle.jets_induction (isClosed_closure.preimage F.jetValue.continuous)
      (fun J u hu hJ => subset_closure ?_) J
    have h1 := isPeriodicField_comp_exp (MetricBundle.isSmooth_trivial.1 hJ.isSmooth)
    have h2 := GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (-(r * s)))
      (by fun_prop) h1
    obtain ⟨R, hR⟩ := (hu.isCompact.image continuous_fst).isBounded.exists_norm_le
    have h3 := mem_decayingFields_of_forall_eq_zero (δ := δ) h2 (R := R) fun s t hs => by
      have h4 : u (s, Circle.exp (2 * Real.pi * t)) = 0 := image_eq_zero_of_notMem_tsupport
        fun h => hs.not_ge (hR _ (mem_image_of_mem _ h))
      rw [h4, mul_zero]
    refine ⟨⟨_, h3⟩, Lp.ext ((memLp_expWeight hr hrδ h3).coeFn_toLp.trans
      (.trans (.of_eq (funext fun p => ?_)) hJ.fst_ae_eq.symm))⟩
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective p
    refine (onCylinder_expWeight h3 r ζ.re ζ.im).trans ?_
    rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      one_mul]
    rfl

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ}

/-- **The operator in `L²`.** -/
theorem IsEndPotential.realises_weightedSquare (h : IsEndPotential S A B)
    (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hr : 0 < r) (hrδ : r < δ) :
    (weightedSquare hr hrδ).Realises (cylinderOperator S)
      (periodicMap fun p => S p.1 p.2 - r • .id ℝ ℂ) := by
  set a : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun p => S p.1 p.2 - r • .id ℝ ℂ
  have ha := h.sub_smul r
  have hap (s t : ℝ) : a (s, t + 1) = a (s, t) := ha.periodic s t
  obtain ⟨C, hC⟩ := ha.bounded
  have ha' : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume := memLp_top_of_bound
    (contMDiff_onCylinder ha.smooth hap).continuous.aestronglyMeasurable C
      (ae_of_all _ fun p => hC (p.1, _))
  refine ⟨isLinearMap_cylinderOperator S, fun u f huf => ?_, fun x f hx => ?_⟩
  · refine exists_periodicMap_eq (contMDiff_expWeight u.2 r) ha' (memLp_expWeight hr hrδ u.2)
      (memLp_expWeight hr hrδ f.2) fun p => ?_
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective p
    refine (cylinderOperator_comp_exp (contMDiff_expWeight u.2 r) hap ζ.re ζ.im).symm.trans
      (Eq.trans ?_ (onCylinder_expWeight f.2 r ζ.re ζ.im).symm)
    simp only [onCylinder_expWeight u.2]
    rw [← huf]
    exact cylinderOperator_sub_smul S u.2.1 r ζ.re ζ.im
  · obtain ⟨w, hw, hxw, hwf⟩ := exists_of_periodicMap_ae_eq ha.smooth hap ha'
      (contMDiff_expWeight f.2 r) ((Lp.ext_iff.1 hx).trans (memLp_expWeight hr hrδ f.2).coeFn_toLp)
    obtain ⟨D, hD⟩ := exists_norm_exp_mul_le ⟨hr, hrδ.le⟩ f.2
    obtain ⟨E, hE⟩ := exists_norm_le_of_memLp (a := a) hw ((memLp_congr_ae hxw).1 (Lp.memLp _))
      (fun p => hC (p.1, _)) (D := D) fun p => (congrArg norm (hwf p)).trans_le (hD (p.1, _))
    obtain ⟨u, hu, huf, huw⟩ := h.exists_solution_of_bounded hn ⟨hr, hrδ.le⟩ f.2
      (isPeriodicField_comp_exp hw) ⟨E, fun s t => hE _⟩ fun s t => by
        rw [← onCylinder_expWeight f.2 r s t, ← hwf, ← cylinderOperator_comp_exp hw hap]
    refine ⟨⟨u, hu⟩, Lp.ext (hxw.trans (.trans (.of_eq (funext fun p => ?_))
      (memLp_expWeight hr hrδ hu).coeFn_toLp.symm)), huf⟩
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective p
    exact (huw ζ.re ζ.im).symm.trans (onCylinder_expWeight hu r ζ.re ζ.im).symm

/-- **Exponential weights in `L²`.** -/
theorem exists_weightedCylinderSpaces {r δ : ℝ} (hr : 0 < r) (hrδ : r < δ) :
    ∃ W : WeakSpaces (decayingFields δ) CylinderSobolev CylinderSquare,
      (∀ f, W.value f =ᵐ[circleMetric.cylinder.volume]
        onCylinder fun p => Real.exp (r * p.1) * f.1 p.1 p.2) ∧
      (∀ K, W.incl K = (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue K) ∧
      ∀ {S A B}, IsEndPotential S A B → (∀ c ∈ Ioc 0 δ,
        IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
          IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) →
        W.Realises (cylinderOperator S) (periodicMap fun p => S p.1 p.2 - r • .id ℝ ℂ) :=
  ⟨weightedSquare hr hrδ, fun f => (memLp_expWeight hr hrδ f.2).coeFn_toLp, fun _ => rfl,
    fun h hn => h.realises_weightedSquare hn hr hrδ⟩

end FarFloer.Taubes
