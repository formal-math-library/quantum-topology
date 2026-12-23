/-
Gauge transformations and the derivative of a slice term.
-/
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermOperator

/-!
# The flow to a gauge transform with a slice term

A slice term is the gradient of an invariant function, so conjugation by a gauge transformation
carries its derivative at a connection to that at the transform.  So the operators on the slices
with the term correspond too, and the spectral flow between them is twice the difference of the
Chern-Simons functions.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.deriv_gaugeTransform`: the derivative at a gauge transform.
* `FurtherProofs.PropertyP.SliceTerm.boundedFlow_gaugeTransform`: the flow.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons)

/-- Further perturbations which correspond. -/
theorem intertwines_perturbed_add {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {K K' L L' : 𝓗 →L[ℝ] 𝓗}
    {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (h : Intertwines j (perturbed j T K) j (perturbed j T K') U 0)
    (hL : ∀ v, L' (U v) = U (L v)) :
    Intertwines j (perturbed j T (K + L)) j (perturbed j T (K' + L')) U 0 := by
  refine ⟨fun v => ?_, h.inv⟩
  obtain ⟨v', h1, h2⟩ := h.map v
  refine ⟨v', h1, ?_⟩
  rw [_root_.zero_apply, add_zero] at h2 ⊢
  rw [perturbed_apply, _root_.add_apply, ← add_assoc, ← perturbed_apply, h2, h1, hL, ← map_add,
    perturbed_apply, perturbed_apply, _root_.add_apply, add_assoc]

namespace SliceTerm

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] {G : Type*} [Group G] [MulAction G N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}
  {S : SliceTerm he q} {A a : Fin 3 → N → ℍ[ℝ]} {u : N → ℍ[ℝ]}

/-- **The derivative of the term at a gauge transform.** -/
theorem deriv_gaugeTransform (ht : IsTwist e q) (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hu : u ∈ gaugeGroup I q) (i : Fin 3) (x : N) :
    S.deriv (gaugeTransform e u A) (fun j y => (u y)⁻¹ * a j y * u y) i x =
      (u x)⁻¹ * S.deriv A a i x * u x := by
  set b : Fin 3 → N → ℍ[ℝ] := fun j y => (u y)⁻¹ * a j y * u y
  have hs : ∀ s : ℝ, gaugeTransform e u A + s • b = gaugeTransform e u (A + s • a) := fun s =>
    funext fun j => funext fun y => by
      simp only [b, gaugeTransform, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc]
      abel
  have hu0 := hA.gaugeTransform ht he hu
  have hb : IsConnection I q b := by
    have h1 : b = gaugeTransform e u (A + (1 : ℝ) • a) + (-1 : ℝ) • gaugeTransform e u A := by
      rw [← hs]
      simp
    rw [h1]
    exact ((((hA.line ha).isConnection 1).gaugeTransform ht he hu).line hu0).isConnection (-1)
  have h1 := S.deriv_toFun_line hu0 hb 0 i x
  have h2 := (S.hasDerivAt 0 i x (hA.line ha)).differentiableAt.hasDerivAt
  rw [S.deriv_toFun_line hA ha, zero_smul, add_zero] at h2
  rw [zero_smul, add_zero] at h1
  rw [← h1]
  simp only [hs, S.toFun_gaugeTransform ht ((hA.line ha).isConnection _) hu]
  exact ((h2.const_mul _).mul_const _).deriv

end Deriv

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {g : N → ℍ[ℝ]}
  {β β' : Fin 3 → N → ℍ[ℝ]}

/-- Conjugation by a gauge transformation carries smooth twisted forms to such forms. -/
theorem conjugation_mem_smoothTwisted (ht : IsTwist e.toFun q) (hg : g ∈ gaugeGroup (𝓡 3) q)
    {w : N → FormSpace} (hw : w ∈ smoothTwisted (twistForm q) imaginaryForms e.isFrame) :
    (fun y => componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) (w y)) ∈
      smoothTwisted (twistForm q) imaginaryForms e.isFrame := by
  have hg' : g ∈ InstantonFloer.Closed.gaugeGroup N := ⟨hg.1, hg.2.1⟩
  have hF := (isTwistedField_conjugation hg' fun c x => .inl (hg.2.2 c x)).1
  obtain ⟨_, hL⟩ := hw
  exact mem_smoothTwisted ht (isTwistedSymbol_sliceSymbol ht).source
    ((isGaugeField_slice hg').smooth.clm_apply hL.contMDiff)
    ⟨fun y => hF.mem y _ (hL.isCarried.mem y), fun c y => by rw [hL.isCarried.smul, hF.smul]⟩

/-- Conjugation by a gauge transformation carries the derivatives of the term along. -/
theorem formDeriv_conjugation (ht : IsTwist e.toFun q) (S : SliceTerm e.isFrame q)
    (hg : g ∈ gaugeGroup (𝓡 3) q) (hβ : IsConnection (𝓡 3) q β)
    (hββ' : β' = gaugeTransform e.toFun g β) {w : N → FormSpace}
    (hw : w ∈ smoothTwisted (twistForm q) imaginaryForms e.isFrame) (y : N) :
    S.formDeriv β (fun y => componentMap
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) (w y)) y =
        componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))
          (S.formDeriv β' w y) := by
  have hw' := isConnection_succ (conjugation_mem_smoothTwisted ht hg hw)
  have h1 : ∀ z, star (g z) = (g z)⁻¹ := fun z => (inv_eq_of_mul_eq_one_right
    (InstantonFloer.Closed.mul_star_of_mem_gaugeGroup ⟨hg.1, hg.2.1⟩ z)).symm
  simp only [h1] at hw' ⊢
  ext i : 1
  refine Fin.cases (by simp [formDeriv, selfDualForm]) (fun i => ?_) i
  have h2 := S.deriv_gaugeTransform ht hβ hw' hg i y
  have h3 : (fun (j : Fin 3) z => (g z)⁻¹ * components (fun y => componentMap
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (g y)⁻¹) (w y)) j.succ z * g z) =
      fun j => components w j.succ := funext fun j => funext fun z => by
    simp [components, mul_assoc, ne_zero_of_mem_gaugeGroup hg z]
  rw [h3, ← hββ'] at h2
  simp [formDeriv, selfDualForm, h2, mul_assoc, ne_zero_of_mem_gaugeGroup hg y]

/-- Conjugation by a gauge transformation carries the operators of the term along. -/
theorem operator_conjugation (ht : IsTwist e.toFun q) (S : SliceTerm e.isFrame q)
    (hg : g ∈ gaugeGroup (𝓡 3) q) (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β' = gaugeTransform e.toFun g β)
    {U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))) (w.1 x))
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))) :
    S.operator hβ (U v) = U (S.operator hβ' v) := by
  refine (denseRange_smoothForm (he := e.isFrame) ht).induction_on
    (p := fun v => S.operator hβ (U v) = U (S.operator hβ' v)) v
    (isClosed_eq ((S.operator hβ).continuous.comp U.continuous)
      (U.continuous.comp (S.operator hβ').continuous)) fun w => Subtype.ext (Lp.ext ?_)
  have h1 := coeFn_operator (S := S) ht hβ (conjugation_mem_smoothTwisted ht hg w.2)
    (u := U (smoothForm e.isFrame q w)) (by
      filter_upwards [hU (smoothForm e.isFrame q w), coeFn_smoothForm w] with y h1 h2
      rw [h1, h2])
  filter_upwards [h1, hU (S.operator hβ' (smoothForm e.isFrame q w)),
    coeFn_operator (S := S) ht hβ' w.2 (coeFn_smoothForm w)] with y h2 h3 h4
  rw [h2, h3, h4, S.formDeriv_conjugation ht hg hβ hββ' w.2]

/-- **The flow on the slices from a connection to its transform** with a slice term. -/
theorem boundedFlow_gaugeTransform (ht : IsTwist e.toFun q) {a b : G} {f f' : N → ℍ[ℝ]}
    (hf : IsOddPair a b f f') (S : SliceTerm e.isFrame q) (hg : g ∈ gaugeGroup (𝓡 3) q)
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β' = gaugeTransform e.toFun g β) :
    (boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      (connectionTerm ht e.isFrame hβ + S.operator hβ)
      (connectionTerm ht e.isFrame hβ' + S.operator hβ') : ℝ) =
        2 * (chernSimons e β' - chernSimons e β) := by
  have hg' : g ∈ InstantonFloer.Closed.gaugeGroup N := ⟨hg.1, hg.2.1⟩
  have hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x) :=
    fun c x => .inl (hg.2.2 c x)
  obtain ⟨U, hU, hi⟩ := exists_intertwines_gaugeTransform ht hg' hgq hβ' hβ hββ'
  have hL := twistedField_mem_symmOps (memLp_top_sliceField e.isFrame)
    (isTwistedField_sliceField ht e.isFrame) (inner_sliceField e.isFrame)
  have hs : ∀ {γ : Fin 3 → N → ℍ[ℝ]} (hγ : IsConnection (𝓡 3) q γ),
      connectionTerm ht e.isFrame hγ + S.operator hγ ∈ symmOps _ := fun hγ =>
    add_mem_symmOps (connectionTerm_mem_symmOps ht e.isFrame hγ) (operator_mem_symmOps ht hγ)
  have h1 : chernSimons e β' = chernSimons e β + InstantonFloer.Closed.gaugeDegree e g := by
    rw [hββ']
    exact InstantonFloer.Closed.chernSimons_gaugeTransform e (fun i => ⟨(hβ i).1, (hβ i).2.1⟩) hg'
  rw [h1, add_sub_cancel_left]
  exact boundedFlow_perturbed (intertwines_perturbed_add hi (operator_conjugation ht S hg hβ hβ'
    hββ' hU)) (boundedFlow_twistedDirac ht hf hg' hgq (add_mem_symmOps hL (hs hβ'))
      (add_mem_symmOps hL (hs hβ)) hU)

end SliceTerm

end FurtherProofs.PropertyP
