/-
The winding number of the boundary of a curve and its class.
-/
import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Analysis.WindingIntegral
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryCycle
import Canon.Lemmas.SkeinCount.CircleTurn

/-!
# The winding number of the boundary

## Main result

* `SkeinCount.HasClass.turn_boundary`: the boundary of the class of a curve turns as its boundary
  curves do.
-/

open AlgebraicTopology Function Module Set SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- A closed curve in the punctured plane has a continuous angle, whose change over a period is the
winding integral. -/
theorem exists_angle {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (h0 : ∀ t, f t ≠ 0) (h1 : f 1 = f 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, Complex.exp (g t * Complex.I) = f t / (‖f t‖ : ℂ)) ∧
      ∫ t in (0 : ℝ)..1, f' t / f t = ((g 1 - g 0 : ℝ) : ℂ) * Complex.I := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hq : Continuous fun t => f' t / f t := hf'.div hfc h0
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, f' s / f s
  have hF : ∀ t, Complex.exp (F t) * f 0 = f t := fun t => by
    have := LogIntegral.exp_integral_mul hf hf' (a := 0) (b := t) (q := 0) fun s _ => h0 s
    simpa only [sub_zero] using this
  refine ⟨fun t => (f 0).arg + (F t).im, continuous_const.add (Complex.continuous_im.comp
    (intervalIntegral.continuous_primitive (fun a b => hq.intervalIntegrable a b) 0)), fun t => ?_,
    ?_⟩
  · have h2 : (‖f 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 0))
    have h3 : Complex.exp (F t) =
        Complex.exp (F t).re * Complex.exp ((F t).im * Complex.I) := by
      rw [← Complex.exp_add, Complex.re_add_im]
    have h4 := Complex.exp_ne_zero (F t).re
    conv_rhs => rw [← hF t, norm_mul, Complex.norm_exp, h3]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (f 0)]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    push_cast
    rw [add_mul, Complex.exp_add]
    field_simp
  · obtain ⟨k, hk⟩ := WindingIntegral.exists_int_integral_div_eq hf hf' h0 h1
    have h2 : F 0 = 0 := intervalIntegral.integral_same
    show F 1 = (((f 0).arg + (F 1).im - ((f 0).arg + (F 0).im) : ℝ) : ℂ) * Complex.I
    rw [h2, show F 1 = _ from hk]
    simp
    ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {X : Type} [TopologicalSpace X] {L : Set X} {u : S → X}
  {A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}

/-- **The boundary of the class of a curve** turns as its boundary curves do. -/
theorem HasClass.turn_boundary [CompactSpace S] (h : HasClass L u A) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) ∧ Periodic (γ j) 1)
    (hb : ∀ j t, γ j t ∈ (𝓡∂ 2).boundary S ∧ 0 < BorderedRiemannSurface.boundarySpeed (γ j) univ t)
    (hu : ∀ p ∈ (𝓡∂ 2).boundary S, ∃! q : Fin n × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p)
    (ψ : C(L, Circle)) {g : Fin n → ℝ → ℝ} (hg : ∀ j, Continuous (g j))
    (hψ : ∀ j t (ht : u (γ j t) ∈ L), Circle.exp (g j t) = ψ ⟨u (γ j t), ht⟩) :
    turn ψ ((relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom A) =
      ∑ j, (g j 1 - g j 0) := by
  obtain ⟨c, hc, hA⟩ := h.boundary_eq_sum hγ hb hu
  rw [hA, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [turn_cycleClass ψ _ (isCycle_singularChainLinearEquivFinsupp_symm _
    (singularChainBoundary_loopChain _)), symm_loopChain]
  refine (turnChain_simplexChain ψ ((c j).comp Circle.loopSimplex)).trans ?_
  refine (TopCat.sweptAngle_eq _ ⟨fun x => g j (stdSimplexHomeomorphUnitInterval x),
    (hg j).comp (continuous_subtype_val.comp (Homeomorph.continuous _))⟩ fun x => ?_).trans ?_
  · have h1 : (c j (Circle.loopSimplex x) : X) = u (γ j (stdSimplexHomeomorphUnitInterval x)) :=
      hc j _
    exact (hψ j _ (h1 ▸ (c j (Circle.loopSimplex x)).2)).trans (congrArg ψ (Subtype.ext h1.symm))
  · show g j (stdSimplexHomeomorphUnitInterval _) - g j (stdSimplexHomeomorphUnitInterval _) = _
    rw [Circle.homeo_vertex_zero, Circle.homeo_vertex_one, Icc.coe_zero, Icc.coe_one]

end SkeinCount
