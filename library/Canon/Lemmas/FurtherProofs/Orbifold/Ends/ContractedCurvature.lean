/-
The contraction of the curvature of a solution with the gradient of the time decays on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Contraction
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation

/-!
# The contracted curvature of a solution on the ends

Let a bounded connection over a four-orbifold with cylindrical ends solve the equation of
anti-self-duality with the slice terms far out, and have limits there.  The contraction of its
curvature with the gradient of the time decays exponentially with its first derivatives: in a gauge
without component in the direction of the time it is the derivative of the connection in this
direction.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_contraction_le_exp`.
-/

open scoped Manifold Quaternion Topology NNReal
open Filter
open FurtherProofs.InstantonKnot (headForm norm_headForm norm_tailForm_le tailForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {t : X → ℝ} {a : X → FormSpace}

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ς c : κ → ℝ}
  {Z : F.Ends N ς} {A : X → FormSpace} {k : κ} {q : ℝ × (N k).Slice} {R : ℝ}
  {B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

section Far

variable (hZ : Z.IsClock t c) (ha : F.IsConnection a) (hA : F.IsConnection A)
  (h0 : ∀ p : ℝ × (N k).Slice, R < ς k * p.1 → a ((Z.endAt k).map p) 0 = 0)
  (hAB : ∀ s y, R < ς k * s → A ((Z.endAt k).map (s, y)) = liftForm (B y)) (hR : 0 ≤ R)
  (hq : R < ς k * q.1)
include hZ ha hA h0 hAB hR hq

/-- Far out on an end the contraction of a connection without component in the direction of the
time is its derivative in this direction. -/
private theorem contraction_map : F.contraction t a ((Z.endAt k).map q) =
    headForm 3 ℍ[ℝ] ((N k).bundle.forms.cylinder.deriv 0
      (fun p => tailForm 3 ℍ[ℝ] (((fun x => a x - A x) ∘ (Z.endAt k).map) p)) q) := by
  have hp := ((Z.endAt k).mem_source_map q).2 (hR.trans_lt hq)
  have h1 : F.contraction t a ((Z.endAt k).map q) = F.curvatureForm a ((Z.endAt k).map q) 0 := by
    simp only [QuaternionBundle.contraction, hZ.frameDeriv_map k hp, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_smul, one_smul, Finset.sum_const_zero,
      add_zero]
  rw [h1]
  refine PiLp.ext (Fin.cases ?_ fun j => ?_)
  · have h2 := eq_neg_iff_add_eq_zero.1 (F.curvature_swap a 0 0 ((Z.endAt k).map q))
    rw [← two_smul ℝ, smul_eq_zero] at h2
    exact h2.resolve_left two_ne_zero
  · have h2 := MetricBundle.hasDerivAt_cylinder (MetricBundle.isDiffAt_forms_cylinder
      (((Z.endAt k).isIdentification.forms.isDiffAt_comp_iff hp).2
        ((ha.1.sub hA.1).isDiffAt _))).2
    have h3 : _ = _ := ((PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) j :
      _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt _ h2).deriv
    refine (QuaternionBundle.curvature_comp (F' := (N k).bundle.cylinder)
      (Z.endAt k).isIdentification hp (ha.1.isDiffAt _) 0 j.succ).symm.trans (Eq.trans ?_ h3)
    rw [QuaternionBundle.curvature_cylinder_zero
      (((Z.endAt k).isIdentification.forms.isDiffAt_comp_iff hp).2 (ha.1.isDiffAt _))]
    have h4 : (fun y => (a ∘ (Z.endAt k).map) (q.1, y) 0) = fun _ => 0 :=
      funext fun y => h0 (q.1, y) hq
    rw [h4]
    refine (congrArg₂ (· + ⁅·, _⁆) (sub_eq_self.2 (MetricBundle.deriv_eq_zero_of_notMem_tsupport j
      (by simp [tsupport]))) (h0 q hq)).trans ?_
    rw [Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero, ← deriv_sub_const
      (f := fun s => (a ∘ (Z.endAt k).map) (s, q.2) j.succ) (B q.2 j)]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hq]
      with s hs
    exact congrArg (fun v : FormSpace => a ((Z.endAt k).map (s, q.2)) j.succ - v j.succ)
      (hAB s q.2 hs).symm

/-- Far out on an end the contraction is bounded by the derivatives of the connection. -/
private theorem orderSize_contraction_le (m : ℕ) :
    F.forms.orderSize m (F.contraction t a) ((Z.endAt k).map q) ≤
      F.forms.orderSize (m + 1) (fun x => a x - A x) ((Z.endAt k).map q) := by
  have hp := ((Z.endAt k).mem_source_map q).2 (hR.trans_lt hq)
  have hz : F.IsConnection fun x => a x - A x := ⟨ha.1.sub hA.1, fun x i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, ha.2, hA.2, sub_zero]⟩
  obtain ⟨D, hD, hDz⟩ := exists_isConnection_cylinder (Z.endAt k).isIdentification
    (O := {s | 0 < ς k * s}) (Set.ext fun p => ((Z.endAt k).mem_source_map p).trans (by simp)) hz
    (K := {s | ς k * q.1 ≤ ς k * s}) (isClosed_le continuous_const
      (continuous_const.mul continuous_id)) fun s hs => (hR.trans_lt hq).trans_le hs
  replace hDz := hDz q (le_refl (ς k * q.1))
  have h1 := (N k).bundle.toMetricBundle.isParallel_tailForm.isSmooth hD.1
  have h2 : F.contraction t a ∘ (Z.endAt k).map =ᶠ[𝓝 q] fun p => headForm 3 ℍ[ℝ]
      ((N k).bundle.forms.cylinder.deriv 0 (fun p => tailForm 3 ℍ[ℝ] (D p)) p) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hq,
      hDz.eventuallyEq_nhds] with p hp hpD
    refine (contraction_map hZ ha hA h0 hAB hR hp).trans (congrArg (headForm 3 ℍ[ℝ])
      (MetricBundle.deriv_congr_of_eventuallyEq ?_ 0))
    exact hpD.symm.fun_comp _
  rw [← (Z.endAt k).isIdentification.forms.orderSize_comp m hp
      ((ha.contraction hZ.contMDiff).1.isSmoothAt _),
    MetricBundle.orderSize_congr_of_eventuallyEq m h2,
    ← (Z.endAt k).isIdentification.forms.orderSize_comp (m + 1) hp (hz.1.isSmoothAt _),
    ← MetricBundle.orderSize_congr_of_eventuallyEq (m + 1) hDz]
  exact ((N k).bundle.toMetricBundle.isParallel_headForm.orderSize_le
    (fun b => (norm_headForm b).le) m h1.cylinder_deriv_zero q).trans
      (((N k).bundle.forms.orderSize_deriv_zero_le m h1 q).trans
        ((N k).bundle.toMetricBundle.isParallel_tailForm.orderSize_le norm_tailForm_le _ hD.1 q))

end Far

/-- The contraction of the transform of a connection. -/
private theorem contraction_gaugeTransform {g : X → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (ha : F.IsConnection a) : F.contraction t (F.gaugeTransform g a) =
      fun x => WithLp.toLp 2 fun i => (g x)⁻¹ * F.contraction t a x i * g x :=
  funext fun x => PiLp.ext fun i => by
    have h (j : Fin 4) : F.curvatureForm (F.gaugeTransform g a) x j i =
        (g x)⁻¹ * F.curvatureForm a x j i * g x :=
      curvature_gaugeTransform (ha.1.isDiffAt x) (hg.1.isSmoothAt x)
        (ne_zero_of_mem_gaugeGroup hg x) j i
    simp only [contraction, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, h, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc]

/-- Gauge transformations with bounded derivatives keep exponential decay. -/
private theorem exists_orderSize_conj_le (g : F.boundedGaugeGroup) :
    ∃ C : ℝ≥0, ∀ z, F.forms.IsSmooth z → ∀ x, F.forms.orderSize 1
      (fun x => WithLp.toLp 2 fun i => (g.1.1 x)⁻¹ * z x i * g.1.1 x) x ≤
        C * F.forms.orderSize 1 z x := by
  have h (g : F.boundedGaugeGroup) : ∃ C : ℝ≥0, ∀ x, F.orderSize 1 g.1.1 x ≤ C := by
    obtain ⟨C, hC⟩ := g.2
    refine ⟨1 + 2 * C, fun x => ?_⟩
    rw [MetricBundle.orderSize_succ, ENNReal.coe_add]
    refine add_le_add (enorm_le_coe.2 (g.1.2.2 x).le) (enorm_le_coe.2
      ((sq_le_sq₀ (norm_nonneg _) (2 * C).coe_nonneg).1 ?_))
    have h (i : Fin 4) := pow_le_pow_left₀ (norm_nonneg _) (hC x i) 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    refine (add_le_add (add_le_add (add_le_add (h 0) (h 1)) (h 2)) (h 3)).trans_eq ?_
    push_cast
    ring
  obtain ⟨C, hC⟩ := h g
  obtain ⟨C', hC'⟩ := h g⁻¹
  obtain ⟨K, hK⟩ := F.isParallelPairing_mul.flip.forms.exists_orderSize_le_mul 1 C
  obtain ⟨K', hK'⟩ := F.isParallelPairing_mul.forms.exists_orderSize_le_mul 1 C'
  refine ⟨K' * K, fun z hz x => ?_⟩
  have h1 := F.isParallelPairing_mul.flip.forms.isSmooth g.1.2.1 hz
  have h2 := (hK' _ _ x (g⁻¹).1.2.1 h1 (hC' x)).trans (mul_le_mul' le_rfl (hK _ _ x g.1.2.1 hz
    (hC x)))
  rw [ENNReal.coe_mul, mul_assoc]
  refine Eq.trans_le (congrArg (F.forms.orderSize 1 · x) (funext fun y => PiLp.ext fun i => ?_)) h2
  exact mul_assoc _ _ _

variable [T2Space X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [Finite κ]

/-- **The contracted curvature of a solution decays** exponentially on the ends. -/
theorem exists_orderSize_contraction_le_exp (hZ : Z.IsClock t c) [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) {S : Perturbation F}
    (hS : ∀ k, ∃ R, (Z.toEnd k).IsSliceTermAfter S.toFun R) (ha : F.IsSolution S.toFun a)
    (hb : ∃ K, ∀ x, ‖a x‖ ≤ K) {x : ∀ k, (N k).CriticalClass} (hx : a ∈ Z.withLimits x) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ y, F.forms.orderSize 1 (F.contraction t a) y ≤
      C * ENNReal.ofReal (Real.exp (-δ * Z.time y)) := by
  have ha' := ha.isConnection
  obtain ⟨g, hg, h0, B, A, hA, hAB, -, δ, hδ, hd⟩ := exists_temporal_orderSize_sub_le_exp hN ha' hx
    fun k => (hS k).imp fun R h => h.isSolutionAfter ha
  have hga := ha'.gaugeTransform hg
  choose R hR using h0
  obtain ⟨C, hC⟩ := hd 2
  obtain ⟨K, hK⟩ := exists_orderSize_le_exp (W := Z) (m := 1) (hga.contraction hZ.contMDiff).1 hδ
    (δ := fun _ => δ) (fun _ => le_rfl) fun k => ⟨C, max (R k) 1 + 1, fun p hp => by
      have hp' : max (R k) 1 < ς k * p.1 := by linarith
      have h1 := Z.isEndSystem.apply_map k p (((Z.endAt k).mem_source_map p).2
        (one_pos.trans ((le_max_right _ _).trans_lt hp')))
      refine ((orderSize_contraction_le hZ hga hA
        (fun p hp => hR k p ((le_max_left _ _).trans_lt hp))
        (fun s y hs => hAB k s y ((le_max_right _ _).trans_lt hs))
        (one_pos.le.trans (le_max_right _ _)) hp' 1).trans (hC _)).trans_eq ?_
      exact congrArg (fun t => C * ENNReal.ofReal (Real.exp (-δ * t))) h1⟩
  obtain ⟨K₁, hK₁⟩ := exists_orderSize_le_of_sub_le hga hA hAB hδ hC
  obtain ⟨g', hg'⟩ := exists_boundedGaugeGroup (A := F.gaugeTransform g a) (B := a)
    ⟨hga, K₁, fun y => enorm_le_coe.1 ((F.forms.enorm_le_orderSize 2 _ y).trans (hK₁ y))⟩ ⟨ha', hb⟩
    (IsGaugeEquivalent.symm ⟨g, hg, rfl⟩)
  obtain ⟨K₂, hK₂⟩ := exists_orderSize_conj_le g'
  refine ⟨δ, hδ, K₂ * K, fun y => ?_⟩
  have h1 := hK₂ _ (hga.contraction hZ.contMDiff).1 y
  rw [← contraction_gaugeTransform g'.1.2 hga, hg'] at h1
  refine h1.trans ((mul_le_mul' le_rfl (hK y)).trans_eq ?_)
  rw [ENNReal.coe_mul, mul_assoc]

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
