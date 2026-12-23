/-
Insertions with other base points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Congruence
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span

/-!
# Change of the base point

The paths of insertions are continued by a path to a new base point.  The sums of transports are
multiplied by a transport along this path, so the number of solutions does not change.

## Main definition

* `FurtherProofs.PropertyP.Insertions.rebase`: the insertions with the new base points.

## Main results

* `FurtherProofs.PropertyP.PathSystem.transportDeriv_append`: the first variation of the
  transports along composed paths.
* `FurtherProofs.PropertyP.HasValueOn.apply_smul`: continuous values of twisted jets are twisted.
* `FurtherProofs.PropertyP.Insertions.IsAdmissible.exists_isSimilar_rebase`: the conditions are
  similar.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Paths

section Step

variable {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1) {f : ℝ → ℍ[ℝ]}
  (hf : ContinuousOn f (Icc 0 1))

include hσ hσI hf

private theorem intervalIntegrable_step :
    IntervalIntegrable (fun s => deriv σ s • f (σ s)) volume 0 1 :=
  ((hσ.continuous_deriv (by simp)).smul
    (hf.comp_continuous hσ.continuous hσI)).intervalIntegrable _ _

private theorem integral_step (h0 : σ 0 = 0) (h1 : σ 1 = 1) :
    ∫ s in (0 : ℝ)..1, deriv σ s • f (σ s) = ∫ s in (0 : ℝ)..1, f s := by
  have h := intervalIntegral.integral_deriv_smul_comp'' (a := 0) (b := 1) (g := f)
    hσ.continuous.continuousOn
    (fun s _ => ((hσ.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt)
    (hσ.continuous_deriv (by simp)).continuousOn (hf.mono (image_subset_iff.2 fun s _ => hσI s))
  rwa [h0, h1] at h

end Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ x y : M} {A a : ι → M → ℍ[ℝ]}

theorem firstStep_mem (s : ℝ) : firstStep s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem lastStep_mem (s : ℝ) : lastStep s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem SmoothPath.isImaginaryPath_along (δ : SmoothPath e x₀ y) (hA : IsConnection I q A) :
    IsImaginaryPath (δ.along A) :=
  ⟨δ.continuous_along fun i => (hA i).1.continuous, fun s => by
    rw [along, ← realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [(hA i).2.1]⟩

theorem SmoothPath.norm_holonomy {g : G} (δ : SmoothPath e x₀ (g • y)) (hA : IsConnection I q A)
    (ht : IsTwist e q) : ‖δ.holonomy q A‖ = 1 := by
  rw [holonomy, norm_mul, norm_inv, ht.norm_eq_one, (δ.isImaginaryPath_along hA).norm_transport,
    inv_one, one_mul]

namespace PathSystem

variable {g : G} {δ : SmoothPath e x₀ (g • y)} {ε : PathSystem e G y} {O : Set M}

/-- **The first variation of the transport along a composed path.** -/
theorem transportDeriv_append (hA : IsConnection I q A) (ht : IsTwist e q) (hx : x ∈ ε.source)
    (hδ : ∀ s ∈ Icc (0 : ℝ) 1, δ.point s ∈ O) (hε : ∀ s ∈ Icc (0 : ℝ) 1, ε.point (s, x) ∈ O)
    (ha : ∀ i, ContinuousOn (a i) O) (hga : ∀ i, ∀ y ∈ O, a i (g • y) = q g * a i y * (q g)⁻¹) :
    transportDeriv ((append δ ε ht).along A x) ((append δ ε ht).along a x) =
      q g * transport (ε.along A x) 1 * (q g)⁻¹ * transportDeriv (δ.along A) (δ.along a) +
        q g * transportDeriv (ε.along A x) (ε.along a x) * (q g)⁻¹ * transport (δ.along A) 1 := by
  have h0 := ht.ne_zero g
  have hc : ∀ i, Continuous (A i) := fun i => (hA i).1.continuous
  have hTδ := continuous_transport (δ.continuous_along hc)
  have hTε := continuous_transport (continuous_along hc hx)
  have h1 : ContinuousOn (dressed (δ.along A) (δ.along a)) (Icc 0 1) :=
    ((continuous_star.comp hTδ).continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
      (δ.contDiff_velocity i).continuous.continuousOn.smul ((ha i).comp
        δ.contMDiff_point.continuous.continuousOn hδ))).mul hTδ.continuousOn
  have h2 : ContinuousOn (dressed (ε.along A x) (ε.along a x)) (Icc 0 1) :=
    ((continuous_star.comp hTε).continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
      (continuous_velocity hx i).continuousOn.smul ((ha i).comp
        (continuous_point hx).continuousOn hε))).mul hTε.continuousOn
  set T := transport (δ.along A) 1
  set L := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star T * q g) ((q g)⁻¹ * T)
  have h3 : ContinuousOn (fun s => L (dressed (ε.along A x) (ε.along a x) s)) (Icc 0 1) :=
    L.continuous.comp_continuousOn h2
  have h4 : ∀ s, dressed ((append δ ε ht).along A x) ((append δ ε ht).along a x) s =
      deriv firstStep s • dressed (δ.along A) (δ.along a) (firstStep s) +
        deriv lastStep s • L (dressed (ε.along A x) (ε.along a x) (lastStep s)) := fun s => by
    have h5 : star (q g) = (q g)⁻¹ := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one]
      simp
    have h6 : star (q g)⁻¹ = q g := by rw [← h5, star_star]
    rw [dressed, transport_append_apply hA ht hx]
    rcases lt_or_ge s (2 / 3) with hs | hs
    · rw [along_append_of_lt ht hx hs, deriv_lastStep hs, lastStep_eq_zero hs.le,
        transport_zero (continuous_along hc hx), zero_smul, add_zero, mul_one, mul_inv_cancel₀ h0,
        one_mul, mul_smul_comm, smul_mul_assoc]
      rfl
    · have hs' : 1 / 3 < s := by linarith
      rw [along_append_of_gt ht hx hs' fun i => hga i _ (hε _ (lastStep_mem s)),
        deriv_firstStep hs', firstStep_eq_one hs'.le, zero_smul, zero_add, mul_smul_comm,
        smul_mul_assoc, dressed]
      simp only [L, ContinuousLinearMap.mulLeftRight_apply, star_mul, h5, h6, mul_assoc,
        inv_mul_cancel_left₀ h0]
      rfl
  rw [transportDeriv, transportDeriv, transportDeriv, transport_append hA ht hx,
    intervalIntegral.integral_congr fun s _ => h4 s, intervalIntegral.integral_add
      (intervalIntegrable_step contDiff_firstStep firstStep_mem h1)
      (intervalIntegrable_step contDiff_lastStep lastStep_mem h3),
    integral_step contDiff_firstStep firstStep_mem h1 firstStep_zero
      (firstStep_eq_one (by norm_num)),
    integral_step contDiff_lastStep lastStep_mem h3 (lastStep_eq_zero (by norm_num)) lastStep_one,
    L.intervalIntegral_comp_comm (h2.intervalIntegrable_of_Icc zero_le_one)]
  have h5 : ∀ z, transport (δ.along A) 1 * (star (transport (δ.along A) 1) * z) = z := fun z => by
    rw [← mul_assoc, (δ.isImaginaryPath_along hA).transport_mul_star, one_mul]
  simp only [L, T, ContinuousLinearMap.mulLeftRight_apply, mul_add, neg_add, mul_neg, neg_mul,
    mul_assoc, h5, inv_mul_cancel_left₀ h0]

/-- The sign in the products of the transports and of their first variations does not depend on the
connection. -/
theorem exists_smul_holonomy_append (ht : IsTwist e q) (δ : SmoothPath e x₀ (g • y))
    (ε : PathSystem e G y) : ∃ σ : ℝ, ∀ {A}, IsConnection I q A → ∀ {x}, x ∈ ε.source →
      σ • (append δ ε ht).holonomy q A x = ε.holonomy q A x * δ.holonomy q A ∧
      ∀ {O a}, (∀ s ∈ Icc (0 : ℝ) 1, δ.point s ∈ O) → (∀ s ∈ Icc (0 : ℝ) 1, ε.point (s, x) ∈ O) →
        (∀ i, ContinuousOn (a i) O) → (∀ i, ∀ y ∈ O, a i (g • y) = q g * a i y * (q g)⁻¹) →
        σ • (append δ ε ht).holonomyDeriv q A a x = ε.holonomyDeriv q A a x * δ.holonomy q A +
          ε.holonomy q A x * ((q g)⁻¹ * transportDeriv (δ.along A) (δ.along a)) := by
  have h0 := ht.ne_zero g
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ • (q (g * ε.element))⁻¹ = (q ε.element)⁻¹ * (q g)⁻¹ := by
    rcases ht.mul g ε.element with h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp [inv_neg]⟩
  have h1 : (append δ ε ht).element = g * ε.element := rfl
  refine ⟨σ, fun {A} hA {x} hx => ⟨?_, fun {O a} hδ hε ha hga => ?_⟩⟩
  · rw [holonomy, holonomy, SmoothPath.holonomy, transport_append hA ht hx, h1, ← smul_mul_assoc,
      hσ]
    simp [mul_assoc, h0]
  · rw [holonomyDeriv, holonomyDeriv, holonomy, SmoothPath.holonomy,
      transportDeriv_append hA ht hx hδ hε ha hga, h1, ← smul_mul_assoc, hσ, add_comm]
    simp [mul_assoc, mul_add, h0]

end PathSystem

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Countable G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {O : Set M} {w : M → FormSpace}

/-- The continuous values of twisted jets are twisted. -/
theorem HasValueOn.apply_smul {J : TwistedJets (twistForm q) imaginaryForms he} (ht : IsTwist e q)
    (hO : IsOpen O) (hGO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) (h : HasValueOn J O w) (g : G) {x : M}
    (hx : x ∈ O) : w (g • x) = twistForm q g (w x) := by
  have := isOpenPosMeasure_frameVolume he
  have h1 := (ae_restrict_iff' hO.measurableSet).1 h.2
  have h2 := ((mem_twistedLp_iff fun g => (ht.measurePreserving g).quasiMeasurePreserving).1
    J.2).2 g
  have h3 : (fun x => w (g • x)) =ᵐ[(frameVolume e).restrict O] fun x => twistForm q g (w x) := by
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [h1, ht.ae_smul h1, h2] with x h3 h4 h5 hx
    exact (h4 g (hGO g x hx)).symm.trans ((congrArg Prod.fst h5).trans
      (congrArg (twistForm q g) (h3 hx)))
  exact Measure.eqOn_open_of_ae_eq h3 hO (h.1.comp (ht.contMDiff_smul g).continuous.continuousOn
    fun x hx => hGO g x hx) ((twistForm q g).continuous.comp_continuousOn h.1) hx

namespace Insertions

variable {ι κ Φ : Type*}

/-- The insertions with paths continued to other base points, and signs in the weights. -/
def rebase (C : Insertions e G ι κ Φ) (ht : IsTwist e q) {b : ι → M} {g : ι → G}
    (δ : ∀ i, SmoothPath e (b i) (g i • C.base i)) (σ : ι → κ → ℝ) : Insertions e G ι κ Φ where
  base := b
  path i k := .append (δ i) (C.path i k) ht
  region := C.region
  domain := C.domain
  weight i k x := σ i k * C.weight i k x
  place := C.place

variable [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ}
  {P : Perturbation (I := I) e q} (hC : C.IsAdmissible P) (ht : IsTwist e q) {b : ι → M} {g : ι → G}
  {δ : ∀ i, SmoothPath e (b i) (g i • C.base i)}
  (hGO : ∀ i (g : G), ∀ x ∈ C.region i, g • x ∈ C.region i)
  (hδ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (δ i).point s ∈ C.region i)

include hC hGO hδ

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [Countable G] [Fintype ι] [Fintype κ]
  [FiniteDimensional ℂ Φ] in
theorem IsAdmissible.rebase (σ : ι → κ → ℝ) : (C.rebase ht δ σ).IsAdmissible P where
  isOpen_region := hC.isOpen_region
  isOpen_domain := hC.isOpen_domain
  domain_subset := hC.domain_subset
  disjoint_support := hC.disjoint_support
  isTransportWeight i := ⟨fun k => contMDiff_const.mul ((hC.isTransportWeight i).contMDiff k),
    fun k => tsupport_mul_subset_right.trans ((hC.isTransportWeight i).tsupport_subset k)⟩
  point_mem i k x hx hxk s _ := by
    have h1 := hC.point_mem i k hx (tsupport_mul_subset_right hxk)
    show PathSystem.appendPoint (δ i) (C.path i k) (s, x) ∈ C.region i
    rw [PathSystem.appendPoint]
    split_ifs
    exacts [hδ i _ (firstStep_mem s), hGO i _ _ (h1 _ (lastStep_mem s))]
  contMDiff_place := hC.contMDiff_place

variable (he) in
/-- **The change of the base points** does not matter, with the right signs. -/
theorem IsAdmissible.exists_isSimilar_rebase : ∃ σ, C.IsSimilar he (C.rebase ht δ σ) q := by
  choose σ hσ using fun i k => PathSystem.exists_smul_holonomy_append ht (δ i) (C.path i k)
  have hsum : ∀ {A}, IsConnection I q A → ∀ i, transportSum q ((C.rebase ht δ σ).path i)
      ((C.rebase ht δ σ).weight i) A = fun x =>
        transportSum q (C.path i) (C.weight i) A x * (δ i).holonomy q A := fun {A} hA i => by
    funext x
    simp only [transportSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ (C.path i k).source
    · rw [smul_mul_assoc, ← (hσ i k hA hx).1, smul_smul, mul_comm]
      rfl
    · simp [Insertions.rebase, (hC.isTransportWeight i).eq_zero hx]
  have h0 : ∀ {A}, IsConnection I q A → ∀ i, (δ i).holonomy q A ≠ 0 := fun hA i =>
    norm_ne_zero_iff.1 (by simp [(δ i).norm_holonomy hA ht])
  refine ⟨σ, fun {A} hA x i => ?_, fun {A} hA {x} hx hval => ?_⟩
  · refine and_congr_right fun _ => ?_
    simp only [value, hsum hA, Prod.mk_eq_zero, mul_eq_zero, h0 hA i, or_false]
    rfl
  · obtain ⟨L, hL⟩ := isInvertible_conditionTurn (Φ := Φ) (a := fun _ : ι => 1)
      (b := fun i => (δ i).holonomy q A) (fun _ => one_ne_zero) (h0 hA)
    have hLv : ∀ v, L v = conditionTurn Φ _ _ v := fun v => congrArg (fun L => L v) hL
    refine ⟨L, ?_, fun ξ => ?_, fun {J w} hw _ => ?_⟩
    · have := FiniteDimensional.complexToReal Φ
      rw [hL]
      exact det_conditionTurn_pos (fun _ => norm_one) fun i => (δ i).norm_holonomy hA ht
    · rw [hLv]
      refine funext fun i => Prod.ext ?_ rfl
      have h1 := ((hC.isTransportWeight i).contMDiff_transportSum (q := q) hA).mdifferentiable
        (by simp) (x i)
      have h2 : ∀ j, frameDeriv e j (transportSum q ((C.rebase ht δ σ).path i)
          ((C.rebase ht δ σ).weight i) A) (x i) =
            frameDeriv e j (transportSum q (C.path i) (C.weight i) A) (x i) *
              (δ i).holonomy q A := fun j => by
        rw [hsum hA, frameDeriv_fun_mul e j h1 mdifferentiableAt_const, frameDeriv_fun_const,
          mul_zero, zero_add]
      simp only [conditionTurn_apply, derivPoints_apply, frameDifferential_apply, h2, one_mul,
        Finset.sum_mul, smul_mul_assoc]
    · rw [hLv]
      refine funext fun i => Prod.ext ?_ rfl
      have hO := hC.isOpen_region i
      have h1 : ∀ j, ContinuousOn (components w j) (C.region i) := fun j =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j).continuous.comp_continuousOn (hw i).1
      have h2 : ∀ j, ∀ y ∈ C.region i, components w j (g i • y) =
          q (g i) * components w j y * (q (g i))⁻¹ := fun j y hy =>
        congrArg (fun a : FormSpace => a j) ((hw i).apply_smul ht hO (hGO i) (g i) hy)
      have h3 : ∀ k, (C.rebase ht δ σ).weight i k (x i) • ((C.rebase ht δ σ).path i k).holonomyDeriv
          q A (components w) (x i) = C.weight i k (x i) • (C.path i k).holonomyDeriv q A
            (components w) (x i) * (δ i).holonomy q A + C.weight i k (x i) • (C.path i k).holonomy
              q A (x i) * ((q (g i))⁻¹ * transportDeriv ((δ i).along A)
                ((δ i).along (components w))) := fun k => by
        by_cases hk : x i ∈ tsupport (C.weight i k)
        · rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, ← (hσ i k hA
            ((hC.isTransportWeight i).tsupport_subset k hk)).2 (hδ i)
              (hC.point_mem i k (hC.domain_subset i (hx i)) hk) h1 h2, smul_smul, mul_comm]
          rfl
        · simp [Insertions.rebase, image_eq_zero_of_notMem_tsupport hk]
      have h4 : transportSum q (C.path i) (C.weight i) A (x i) = 0 :=
        congrArg Prod.fst (congrFun hval i)
      simp only [conditionTurn_apply, derivForm, transportSumDeriv, h3, Finset.sum_add_distrib,
        ← Finset.sum_mul, one_mul]
      rw [← transportSum, h4, zero_mul, add_zero]

end Insertions

end FurtherProofs.PropertyP
