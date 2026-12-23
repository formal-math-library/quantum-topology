/-
Immersed twisted curves read in the coordinates of the cycles.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Immersion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BranchModel

/-!
# Immersion of the moving map at the branch points

The moving map of a twisted curve, together with the projection to the strip, is immersed over a
point of the open strip exactly when it is immersed in the coordinates of the cycles with exponent
at least two.

## Main results

* `BorderedFloer.Isotopy.Adjunction.isImmersedCycles_iff`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer CauchyTransform DiscBranchedCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.Adjunction

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {N : Set H.Surface} {c : ℂ} {r : ℝ} {K : ℕ} {q : Fin K → X} {n : Fin K → ℕ}
  {Φ : Fin K → OpenPartialHomeomorph X ℂ}

/-- Inside, the moving map is the twist of the surface projection. -/
theorem moving_param_eventuallyEq (h : IsCurveData H J x y ρs Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    {z : ℂ} (hz : 0 < z.im) (ht : EuclideanHalfSpace.ofComplex z ∈ e.target) :
    H.moving Pm Pp u v ∘ param e =ᶠ[𝓝 z] (fun q => H.twist (v q) (u q)) ∘ param e := by
  have := h.source.2
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_preimage_target e)).mem_nhds ⟨hz, ht⟩] with w hw
  refine TwistedDiagram.moving_of_notMem fun hP => ?_
  have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨le_of_lt hw.1, hw.2⟩)).2
    (h.isStripMap.subset_boundary hP)
  rw [coord_param e ⟨le_of_lt hw.1, hw.2⟩] at h1
  exact (ne_of_gt hw.1) h1

/-- So immersion can be read on the moving map. -/
theorem isImmersedOver_moving_iff (h : IsCurveData H J x y ρs Pm Pp E u v) :
    IsImmersedOver (H.moving Pm Pp u v) v c ↔
      IsImmersedOver (fun q => H.twist (v q) (u q)) v c := by
  refine forall₂_congr fun e he => forall_congr' fun z => forall₃_congr fun hz ht _ => ?_
  rw [(moving_param_eventuallyEq h he hz ht).mfderiv_eq]
  exact Iff.rfl

/-- **Immersion in the coordinates of the cycles.** -/
theorem isImmersedCycles_iff (hs : IsCycleSystem H.1 J Pm Pp E (H.moving Pm Pp u v) v c r q n Φ)
    (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    IsImmersedCycles (H.moving Pm Pp u v) q n Φ ↔ IsImmersedOver (H.moving Pm Pp u v) v c := by
  have hI := h.isInsideCurve hJ
  set U := H.moving Pm Pp u v
  have := h.source.1
  have := h.source.2
  -- a coordinate at a centre
  have key : ∀ j, ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im →
      EuclideanHalfSpace.ofComplex z ∈ e.target → param e z = q j →
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ param e) z (1 : ℂ) : ℂ) = 0 ↔
        fderiv ℝ (chartAt ℂ (U (q j)) ∘ U ∘ (Φ j).symm) 0 1 = 0) ∧
      (deriv (v ∘ param e) z = 0 ↔ 2 ≤ n j) := by
    intro j e he z hz ht hp
    obtain ⟨hmem, h0⟩ := hs.centre j
    obtain ⟨hd, hd'⟩ := hs.holomorphic j e he z hz ht (hp ▸ hmem)
    set ψ : ℂ → ℂ := fun w => Φ j (param e w)
    have hψ0 : ψ z = 0 := by simp only [ψ, hp, h0]
    have hev : ∀ᶠ w in 𝓝 z, param e w ∈ (Φ j).source :=
      ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds ht)).eventually_mem
        ((Φ j).open_source.mem_nhds (hp ▸ hmem))
    constructor
    · set F := chartAt ℂ (U (q j)) ∘ U ∘ (Φ j).symm
      have hU0 : (U ∘ (Φ j).symm) 0 = U (q j) := by
        rw [Function.comp_apply, ← h0, (Φ j).left_inv hmem]
      have hF : HasFDerivAt F (fderiv ℝ F 0) 0 := by
        have := (isCurveAt_chart (hs.curve j) (mem_ball_self hs.r_pos)).smooth.differentiableAt
          (by norm_num)
        rw [hU0] at this
        exact this.hasFDerivAt
      have hcomp : HasFDerivAt (fun w => F (ψ w))
          ((fderiv ℝ F 0).comp (deriv ψ z • (1 : ℂ →L[ℝ] ℂ))) z :=
        (show HasFDerivAt F (fderiv ℝ F 0) (ψ z) by rwa [hψ0]).comp z
          hd.hasDerivAt.complexToReal_fderiv
      have hsmooth : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ param e) z :=
        (((hI.curve e he).smooth z ⟨hz, ht⟩).contMDiffAt
          (((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_preimage_target e)).mem_nhds ⟨hz, ht⟩)).mdifferentiableAt (by simp)
      have heq : (chartAt ℂ (U (q j)) ∘ U ∘ param e) =ᶠ[𝓝 z] fun w => F (ψ w) := by
        filter_upwards [hev] with w hw
        simp only [F, ψ, Function.comp_apply, (Φ j).left_inv hw]
      rw [mfderiv_eq_fderiv_chart hsmooth, Function.comp_apply, hp,
        (hcomp.congr_of_eventuallyEq heq).fderiv]
      show fderiv ℝ F 0 ((deriv ψ z • (1 : ℂ →L[ℝ] ℂ)) 1) = 0 ↔ fderiv ℝ F 0 1 = 0
      refine ⟨fun h1 => by_contra fun hne => ?_, fun h1 => ?_⟩
      · have hpos : 0 < (fderiv ℝ F 0).det := by
          have := det_fderiv_pos (hs.curve j) (mem_ball_self hs.r_pos) (by rw [hU0]; exact hne)
          rwa [hU0] at this
        have hinj : Function.Injective (fderiv ℝ F 0) :=
          (LinearMap.equivOfDetNeZero _ hpos.ne').injective
        have h2 := hinj (h1.trans (map_zero _).symm)
        simp at h2
        exact hd' h2
      · have hz0 := hasFDerivAt_chart_zero (hs.curve j) (mem_ball_self hs.r_pos)
          (by rw [hU0]; exact h1)
        rw [hU0] at hz0
        rw [hz0.fderiv]
        rfl
    · have heq : (v ∘ param e) =ᶠ[𝓝 z] fun w => c + ψ w ^ n j := by
        filter_upwards [hev] with w hw using (hs.value j _ hw).2
      have hdd : HasDerivAt (fun w => c + ψ w ^ n j) _ z := (hd.hasDerivAt.pow (n j)).const_add c
      rw [heq.deriv_eq, hdd.deriv, hψ0]
      rcases Nat.lt_or_ge (n j) 2 with hlt | hge
      · have h1 : n j = 1 := by have := hs.pos j; omega
        simp [h1, hd']
      · simp only [hge, iff_true]
        rw [zero_pow (by omega), mul_zero, zero_mul]
  constructor
  · intro himm e he z hz ht hv
    obtain ⟨j, hj⟩ : ∃ j, q j = param e z := by
      have hmem : param e z ∈ {p | p ∉ Pm ∪ Pp ∧ v p = c} :=
        ⟨fun hP => by
          have hb := h.isStripMap.subset_boundary hP
          have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.le, ht⟩)).2 hb
          rw [coord_param e ⟨hz.le, ht⟩] at h1
          exact hz.ne' h1, hv⟩
      obtain ⟨j, hj⟩ := hs.fibre.self_of_nhds _ hmem.1 hv
      have h0 := (hs.value j _ hj).2
      rw [hv, left_eq_add, pow_eq_zero_iff (hs.pos j).ne'] at h0
      exact ⟨j, (Φ j).injOn (hs.centre j).1 hj ((hs.centre j).2.trans h0.symm)⟩
    obtain ⟨k1, k2⟩ := key j e he z hz ht hj.symm
    by_cases hn : 2 ≤ n j
    · exact Or.inl fun e1 => himm j hn (k1.1 e1)
    · exact Or.inr fun e2 => hn (k2.1 e2)
  · intro himm j hn
    set p := q j
    set e := chartAt (EuclideanHalfSpace 2) p
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
    have hpe : p ∈ e.source := mem_chart_source _ _
    have hvp : v p = c := by
      rw [(hs.value j p (hs.centre j).1).2, (hs.centre j).2, zero_pow (hs.pos j).ne', add_zero]
    have hz : 0 < (coord e p).im := (coord_im_nonneg e p).lt_of_ne' fun h0 => by
      rcases h.isStripMap.boundary p ((coord_im_eq_zero_iff he hpe).1 h0)
        (fun hh => (hs.value j p (hs.centre j).1).1 (Or.inl hh)) with h1 | h1 <;> rw [hvp] at h1
      · exact hc.1.ne' h1
      · exact hc.2.ne h1
    obtain ⟨k1, k2⟩ := key j e he _ hz (coord_mem_half e hpe).2 (param_coord e hpe)
    rcases himm e he _ hz (coord_mem_half e hpe).2 (by rw [param_coord e hpe, hvp]) with h1 | h1
    · exact fun e1 => h1 (k1.2 e1)
    · exact absurd (k2.2 hn) h1

end BorderedFloer.Isotopy.Adjunction
