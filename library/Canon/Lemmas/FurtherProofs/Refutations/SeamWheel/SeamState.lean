/-
The state of BF theory with the propagator of the wheel.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.JoinBounds
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.SeamProduct

/-!
# The state with the propagator of the wheel

The integrals of all joins of three vertices and three boundary fields have one sign, so their sum,
a coefficient of the state of BF theory for the rotations, does not vanish.  If one of the first two
boundary fields is where the map of the edges to it is flat, the integrals vanish.

## Main results

* `FurtherProofs.SeamWheel.IsSeam.coeff_feynmanState_ne_zero`: **the state does not vanish.**
* `FurtherProofs.SeamWheel.IsSeam.coeff_feynmanState_eq_zero`: **the state vanishes.**
-/

open BVBFV Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {Q : PolarisedManifold 3} {G : GaugeData 3 Q.M Q.N} {s t : Q.N} {c c' : ℝ}
  {a b : Q.M → E₄}

/-- **The integral of a join has the sign of its integrand near the seam.** -/
theorem IsSeam.configurationIntegral_sign (h : IsSeam Q G s t c c' a b)
    (heta : IsSmoothOnTwoPoints Q G.eta)
    (hV : ∀ y, ‖b (Q.incl y)‖ < 1000 → y ∈ (extChartAt (𝓡 3) t).source) {q : Fin 3 → ℕ}
    {α : ∀ i, sideForms 3 Q.N G.aPart (q i)}
    (hα : ∀ i y, 1000 ≤ ‖b (Q.incl y)‖ → (α i).1 y = 0)
    {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3} (hT : ∀ s, T s ≠ Sum.inl s.1) {κ : ℝ}
    (hκ : ∀ v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
      IsNear Q s t a b v → 0 ≤ κ * (straightSign Q (fun _ => Q.incl s) (fun _ => t) v *
        wedgeValue (straightList (fun _ => Q.incl s) (fun _ => t) G (joinFactors α T) v)
          (configurationBasis 3 3 3))) :
    ∃ r : ℝ, configurationIntegral Q.orientation Q.boundaryOrientation (fun x y w =>
        (wedgeValue ((joinFactors α T).map fun j => (⟨j.degree, j.value G x y⟩ :
          HomForm (ConfigurationVector 3 3 3))) w : ℂ)) = r ∧ 0 ≤ κ * r ∧
      ((∃ v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
        0 < κ * (straightSign Q (fun _ => Q.incl s) (fun _ => t) v *
          wedgeValue (straightList (fun _ => Q.incl s) (fun _ => t) G (joinFactors α T) v)
            (configurationBasis 3 3 3))) → 0 < κ * r) := by
  refine FurtherProofs.configurationIntegral_sign h.incl_eq heta (fun j hj => ?_)
    (fun x y hxy hc w => h.wedgeValue_far hα hT hxy (fun hn => hc ?_) w) fun v hv => ?_
  · rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
      exact (α i).2.1
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hj
      exact (hT s).symm
  · exact ⟨⟨fun u => (h.left.eq_chart _ (hn.1 u)).1, fun j => hV _ (hn.2 j)⟩,
      fun j => (h.right.eq_chart _ (hn.2 j)).1⟩
  · by_cases hn : IsNear Q s t a b v
    · exact hκ v hv hn
    · rw [wedgeValue_straightList h.incl_eq _ hv.1.1,
        h.wedgeValue_far hα hT (injective_configurationPoint hv) hn, mul_zero, mul_zero]

/-- **All configurations in the half space occur near the seam.** -/
theorem IsSeam.exists_modelPoint_eq (h : IsSeam Q G s t c c' a b)
    (hV : ∀ y, ‖b (Q.incl y)‖ < 1000 → y ∈ (extChartAt (𝓡 3) t).source)
    {P : ConfigurationVector 3 3 3} (h0 : ∀ u, 0 < P.1 u 0) (h1 : ∀ u, ‖P.1 u‖ < 1000)
    (h2 : ∀ j, ‖horizontalLift 3 (P.2 j)‖ < 1000) (hinj : Function.Injective P.1)
    (hinj' : Function.Injective P.2) :
    ∃ v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
      IsNear Q s t a b v ∧ modelPoint Q s t c c' v = P := by
  set φ := extChartAt (𝓡∂ (3 + 1)) (Q.incl s)
  set ψ := extChartAt (𝓡∂ (3 + 1)) (Q.incl t)
  have hφ0 : φ (Q.incl s) 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1
      (isBoundaryPoint_incl Q s)
  have hψ0 : ψ (Q.incl t) 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1
      (isBoundaryPoint_incl Q t)
  have hlift : Function.Injective (horizontalLift 3) := fun p p' hp => by
    rw [← horizontalPart_horizontalLift p, hp, horizontalPart_horizontalLift]
  choose x hx using fun u => h.left.surj (P.1 u) (h0 u).le (h1 u)
  have hxn : ∀ u, ‖a (x u)‖ < 1000 := fun u => by rw [hx]; exact h1 u
  have hxs := fun u => h.left.eq_chart (x u) (hxn u)
  have hy : ∀ j, ∃ y, b (Q.incl y) = horizontalLift 3 (P.2 j) := fun j => by
    obtain ⟨z, hz⟩ := h.right.surj (horizontalLift 3 (P.2 j))
      (horizontalLift_apply_zero (P.2 j)).ge (h2 j)
    obtain ⟨hz1, hz2⟩ := h.right.eq_chart z (by rw [hz]; exact h2 j)
    have hz0 : ψ z 0 = 0 := by
      have h3 : horizontalLift 3 (P.2 j) 0 = c' * (ψ z 0 - ψ (Q.incl t) 0) :=
        congrArg (fun e : E₄ => e 0) (hz.symm.trans hz2)
      rw [horizontalLift_apply_zero, hψ0, sub_zero] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left h.right.pos.ne'
    have hz3 : z ∈ range Q.incl := by
      rw [Q.isBoundary.2.2.1]
      exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hz1).2 hz0
    obtain ⟨y, rfl⟩ := hz3
    exact ⟨y, hz⟩
  choose y hy using hy
  have hyn : ∀ j, ‖b (Q.incl (y j))‖ < 1000 := fun j => by rw [hy]; exact h2 j
  have hys := fun j => h.right.eq_chart (Q.incl (y j)) (hyn j)
  set v : ConfigurationVector 3 3 3 := (fun u => φ (x u), fun j => boundaryCoord Q t (y j))
  have e1 : straightBulk Q (fun _ => Q.incl s) v = x := funext fun u => φ.left_inv (hxs u).1
  have e2 : straightBoundary Q (fun _ => t) v = y := funext fun j =>
    boundaryParam_boundaryCoord (hys j).1
  have hreg : v ∈ straightRegion Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t :=
    ⟨fun u => φ.map_source (hxs u).1, fun j => boundaryCoord_mem_range (hys j).1⟩
  refine ⟨v, ⟨⟨hreg, fun j => ?_, ?_, ?_⟩, fun u => ?_⟩, ⟨fun u => ?_, fun j => ?_⟩, ?_⟩
  · rw [e2]
    exact hV _ (hyn j)
  · rw [e1]
    exact fun u u' hu => hinj (by rw [← hx, ← hx, hu])
  · rw [e2]
    exact fun j j' hj => hinj' (hlift (by rw [← hy, ← hy, hj]))
  · have h3 : P.1 u 0 = c * (φ (x u) 0 - φ (Q.incl s) 0) :=
      congrArg (fun e : E₄ => e 0) ((hx u).symm.trans (hxs u).2)
    rw [hφ0, sub_zero] at h3
    exact pos_of_mul_pos_right (h3 ▸ h0 u) h.left.pos.le
  · show ‖a (straightBulk Q (fun _ => Q.incl s) v u)‖ < 1000
    rw [e1]
    exact hxn u
  · show ‖b (Q.incl (straightBoundary Q (fun _ => t) v j))‖ < 1000
    rw [e2]
    exact hyn j
  · refine Prod.ext (funext fun u => (hxs u).2.symm.trans (hx u)) (funext fun j => hlift ?_)
    show horizontalLift 3 (c' • (boundaryCoord Q t (y j) - boundaryCoord Q t t)) = _
    rw [map_smul, map_sub, ← extChartAt_incl (hys j).1,
      ← extChartAt_incl (mem_extChartAt_source (Q.incl t)), ← hy, (hys j).2]

section State

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {B : Basis (Fin 3) ℝ 𝔤}

open Classical in
/-- **The state does not vanish** on the two functions and the volume form. -/
theorem IsSeam.coeff_feynmanState_ne_zero (h : IsSeam Q G s t c c' a b)
    (heta : IsSmoothOnTwoPoints Q G.eta)
    (hV : ∀ y, ‖b (Q.incl y)‖ < 1000 → y ∈ (extChartAt (𝓡 3) t).source) {σ : ℝ} (hσ₀ : σ ≠ 0)
    (hσ : ∀ v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
      IsNear Q s t a b v → straightSign Q (fun _ => Q.incl s) (fun _ => t) v = σ)
    (hB : ∀ i j k, B.repr ⁅B j, B k⁆ i = letterSign i j k)
    {α₀ α₁ : sideForms 3 Q.N G.aPart 0} {δ : sideForms 3 Q.N G.aPart 3} {ε : ℝ} (hε : ε ≠ 0)
    (h0 : ∀ y v, α₀.1 y v = slopeBox 0 (b (Q.incl y)))
    (h1 : ∀ y v, α₁.1 y v = slopeBox 1 (b (Q.incl y)))
    (hδ : ∀ y, δ.1 y = ε • coordinateDet (V := EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (fun z => fieldMap (b (Q.incl z))) y)) :
    PowerSeries.coeff 3 (feynmanState (Interaction.bf 3 Q.M B) G Q.orientation
      Q.boundaryOrientation (threeFields G id _ (tripleForms α₀ α₁ δ))) ≠ 0 := by
  obtain ⟨C, hC, hval⟩ := exists_coeff_feynmanState_threeFields G B id ![0, 0, 3]
  obtain ⟨κ, hκ, P, hP, hinj, τ₀, T₀, hT₀, hpos⟩ := exists_sign_joinForms
  have hD := det_scaling_pos h.left.pos h.right.pos
  have hfar : ∀ i y, 1000 ≤ ‖b (Q.incl y)‖ → (tripleForms α₀ α₁ δ i).1 y = 0 := fun i y hy => by
    match i with
    | 0 => exact ContinuousAlternatingMap.ext fun v => (h0 y v).trans (slopeBox_eq_zero hy)
    | 1 => exact ContinuousAlternatingMap.ext fun v => (h1 y v).trans (slopeBox_eq_zero hy)
    | 2 =>
      have hc : ContinuousAt (fun z => ‖b (Q.incl z)‖) y :=
        (h.right.contMDiff.continuous.norm.comp Q.smooth_incl.continuous).continuousAt
      have h2 : ∀ᶠ z in 𝓝 y, fieldMap (b (Q.incl z)) 0 = 0 := by
        filter_upwards [hc.eventually (lt_mem_nhds (show 800 < ‖b (Q.incl y)‖ by linarith))]
          with z hz
        by_contra h'
        have h'' : outerBox 2 (b (Q.incl z)) ≠ 0 := h'
        exact hz.not_ge (norm_le_of_boxPlateau_ne_zero (fun k => by norm_num)
          (fun k => by fin_cases k <;> norm_num) h'')
      have h3 := coordinateDet_mfderiv_eq_zero (I := 𝓡 3) (Φ := fun z => fieldMap (b (Q.incl z)))
        ((contDiff_fieldMap.contMDiff.comp (h.right.contMDiff.comp
          Q.smooth_incl)).mdifferentiableAt (by simp)) h2
      exact (hδ y).trans ((congrArg (ε • ·) h3).trans (smul_zero ε))
  set coef : (Fin 3 → Fin 3 × Fin 3 × Fin 3) → ℝ := fun τ =>
    ∏ v, B.repr ⁅B (τ v).2.1, B (τ v).2.2⁆ (τ v).1
  have hcoef : ∀ τ, coef τ = (∏ v, letterSign (τ v).1 (τ v).2.1 (τ v).2.2 : ℤ) := fun τ => by
    simp only [coef, hB]
    push_cast
    rfl
  -- the sign of the integrand at the near configurations
  have hnear : ∀ τ T, IsJoin τ id T →
      ∀ v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
        IsNear Q s t a b v → κ * σ * ε * coef τ *
          (straightSign Q (fun _ => Q.incl s) (fun _ => t) v *
            wedgeValue (straightList (fun _ => Q.incl s) (fun _ => t) G
              (joinFactors (tripleForms α₀ α₁ δ) T) v) (configurationBasis 3 3 3)) =
          (σ * ε) ^ 2 * LinearMap.det (scaling c c').toLinearMap *
            (κ * (slopeBox 0 (horizontalLift 3 ((modelPoint Q s t c c' v).2 0)) *
              slopeBox 1 (horizontalLift 3 ((modelPoint Q s t c c' v).2 1)) *
                ((∏ v, letterSign (τ v).1 (τ v).2.1 (τ v).2.2 : ℤ) *
                  wedgeValue (joinForms (modelPoint Q s t c c' v) T)
                    (configurationBasis 3 3 3)))) := fun τ T hT v hv hn => by
    rw [hσ v hv hn, h.wedgeValue_near hv hn (fun s => (hT s).1) h0 h1 hδ, hcoef]
    ring
  have hσε : 0 < (σ * ε) ^ 2 := by positivity
  choose! r hr using fun τ T (hT : IsJoin τ id T) =>
    h.configurationIntegral_sign heta hV hfar (fun s => (hT s).1) (κ := κ * σ * ε * coef τ)
      fun v hv hn => by
        rw [hnear τ T hT v hv hn]
        exact mul_nonneg (by positivity) (hκ τ T hT _ (h.modelPoint_pos hv))
  have hsum : 0 < κ * σ * ε * ∑ τ, ∑ T with IsJoin τ id T, coef τ * r τ T := by
    simp only [Finset.mul_sum]
    have hnn : ∀ τ, ∀ T ∈ Finset.univ.filter (IsJoin τ id), 0 ≤ κ * σ * ε * (coef τ * r τ T) :=
      fun τ T hT => by
        rw [← mul_assoc]
        exact (hr τ T (Finset.mem_filter.1 hT).2).2.1
    refine Finset.sum_pos' (fun τ _ => Finset.sum_nonneg (hnn τ)) ⟨τ₀, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (hnn τ₀) ⟨T₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT₀⟩, ?_⟩
    rw [← mul_assoc]
    refine (hr τ₀ T₀ hT₀).2.2 ?_
    have h2 := atPlaces_of_ne_zero (right_ne_zero_of_mul hpos.ne')
    obtain ⟨h3, h4⟩ := h2.1.injective
    obtain ⟨v, hv, hn, rfl⟩ := h.exists_modelPoint_eq hV hP
      (fun u => (norm_le_of_sum_edgeForm_ne_zero (h2.2 (u, 0))).trans_lt (by norm_num)) h3
        (fun u u' hu => hinj (congrArg (fun e : E₄ => e 0) hu)) h4
    refine ⟨v, hv, ?_⟩
    rw [hnear τ₀ T₀ hT₀ v hv hn]
    positivity
  have hint : ∑ τ, ∑ T with IsJoin τ id T, (coef τ : ℂ) *
      configurationIntegral Q.orientation Q.boundaryOrientation (fun x y w =>
        (wedgeValue ((joinFactors (tripleForms α₀ α₁ δ) T).map fun j => (⟨j.degree, j.value G x y⟩ :
          HomForm (ConfigurationVector 3 3 3))) w : ℂ)) =
            (∑ τ, ∑ T with IsJoin τ id T, coef τ * r τ T : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun T hT => by
      rw [(hr τ T (Finset.mem_filter.1 hT).2).1]
  rw [hval]
  refine mul_ne_zero ((map_ne_zero LaurentPolynomial.C).2 (mul_ne_zero hC ?_))
    (LaurentPolynomial.isUnit_T 0).ne_zero
  refine hint.trans_ne (Complex.ofReal_ne_zero.2 (right_ne_zero_of_mul hsum.ne'))

end State

open Classical in
/-- **The state vanishes** on boundary fields of which one of the first two is where the map of the
edges to it is flat. -/
theorem IsSeam.coeff_feynmanState_eq_zero {ι 𝔤 : Type} [Fintype ι] [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (B : Basis ι ℝ 𝔤) (h : IsSeam Q G s t c c' a b) (heta : IsSmoothOnTwoPoints Q G.eta)
    (hV : ∀ y, ‖b (Q.incl y)‖ < 1000 → y ∈ (extChartAt (𝓡 3) t).source) (l : Fin 3 → ι)
    {q : Fin 3 → ℕ} {α : ∀ i, sideForms 3 Q.N G.aPart (q i)}
    (hα : ∀ i y, 1000 ≤ ‖b (Q.incl y)‖ → (α i).1 y = 0) {j : Fin 3} (hj : j ≠ 2)
    (hαj : ∀ y, (α j).1 y ≠ 0 → slopeBox j (b (Q.incl y)) ≠ 0 ∧
      fderiv ℝ (outerBox j) (b (Q.incl y)) (EuclideanSpace.single 1 1) = 0) :
    PowerSeries.coeff 3 (feynmanState (Interaction.bf 3 Q.M B) G Q.orientation
      Q.boundaryOrientation (threeFields G l q α)) = 0 := by
  obtain ⟨C, -, hval⟩ := exists_coeff_feynmanState_threeFields G B l q
  have hzero : ∀ {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3}, (∀ s, T s ≠ Sum.inl s.1) →
      ∀ v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
        IsNear Q s t a b v → wedgeValue (straightList (fun _ => Q.incl s) (fun _ => t) G
          (joinFactors α T) v) (configurationBasis 3 3 3) = 0 := fun {T} hT v hv hn => by
    by_cases h0 : (α j).1 (straightBoundary Q (fun _ => t) v j) = 0
    · refine wedgeValue_eq_zero_of_mem (q := q j) (List.mem_map.2 ⟨PointFactor.boundary j (q j)
        (α j).1, List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩), ?_⟩) _
      refine congrArg (Sigma.mk (q j)) ((straightValue_eq h.incl_eq hv.1.1 _).symm.trans ?_)
      exact ContinuousAlternatingMap.ext fun e => DFunLike.congr_fun h0 _
    · obtain ⟨h1, h2⟩ := hαj _ h0
      have h3 := (position_modelPoint_inr h.right hv.1.1 (hn.2 j)).trans
        (configurationPosition_inr j (modelPoint Q s t c c' v))
      obtain ⟨s', hs'⟩ := exists_sum_edgeForm_eq_zero T hj (h3 ▸ h1) (h3 ▸ h2)
      refine wedgeValue_eq_zero_of_mem (q := 3) (List.mem_map.2 ⟨PointFactor.edge (Sum.inl s'.1)
        (T s'), List.mem_append_right _ (List.mem_map.2
          ⟨s', (by decide : ∀ s, s ∈ edgeList) s', rfl⟩), ?_⟩) _
      refine congrArg (Sigma.mk 3) ((h.straightValue_edge hv hn (hT s').symm).trans ?_)
      rw [hs']
      rfl
  have hint : ∀ {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3}, (∀ s, T s ≠ Sum.inl s.1) →
      configurationIntegral Q.orientation Q.boundaryOrientation (fun x y w =>
        (wedgeValue ((joinFactors α T).map fun j => (⟨j.degree, j.value G x y⟩ :
          HomForm (ConfigurationVector 3 3 3))) w : ℂ)) = 0 := fun {T} hT => by
    obtain ⟨r, hr, h1, -⟩ := h.configurationIntegral_sign heta hV hα hT (κ := 1)
      fun v hv hn => by rw [hzero hT v hv hn, mul_zero, mul_zero]
    obtain ⟨r', hr', h2, -⟩ := h.configurationIntegral_sign heta hV hα hT (κ := -1)
      fun v hv hn => by rw [hzero hT v hv hn, mul_zero, mul_zero]
    have h3 : r = r' := Complex.ofReal_injective (hr.symm.trans hr')
    rw [hr, Complex.ofReal_eq_zero]
    linarith
  rw [hval, Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun T hT => by
    rw [hint fun s => ((Finset.mem_filter.1 hT).2 s).1, mul_zero], mul_zero, hbarMonomial_zero]

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
