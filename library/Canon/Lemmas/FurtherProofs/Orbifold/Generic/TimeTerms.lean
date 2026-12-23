/-
Slice terms which change with the time, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermsOnEnds

/-!
# Slice terms which change with the time

A term of the equation of anti-self-duality may be a slice term at each time of an end, but another
one at another time.  Its derivative is still symmetric.

## Main results

* `FurtherProofs.Orbifold.Perturbation.isSymmetricOn_of_forall_exists`: the derivative is
  symmetric.
* `FurtherProofs.Orbifold.Family.hasSliceTerms_of_exists_eq`: families with such terms.
-/

open scoped Manifold NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (headForm timeSlice)
open FurtherProofs.InstantonKnot.QuaternionBundle (sliceForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [SigmaCompactSpace M] [T2Space M]

section Cylinder

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N]
  {T' : MetricFrame J N 3} {G : QuaternionBundle T'} {P : Perturbation F} {O : Set ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

omit [SigmaCompactSpace M] [T2Space M] in
/-- The derivative at a time at which the term is a slice term. -/
private theorem deriv_eq_liftForm
    (h : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j) {A a : M → FormSpace}
    (hA : F.IsConnection A) (ha : F.IsConnection a) {t : ℝ} (ht : ∀ y, (t, y) ∈ j.source)
    {S : SliceTerm G} (hS : ∀ A, F.IsConnection A → ∀ y,
      P.toFun A (j (t, y)) = liftForm (S.toFun (timeSlice (A ∘ j) t) y)) {y : N}
    (hy : P.majorant.toFun (fun y => ‖a y‖ₑ) (j (t, y)) ≠ ⊤) :
    P.deriv A a (j (t, y)) = liftForm (S.deriv (sliceForm j t A) (sliceForm j t a) y) := by
  have h1 := S.hasDerivAt 0 y ((isConnection_slice h ht hA).line (isConnection_slice h ht ha))
  have h2 (z : N) : _root_.deriv (fun s : ℝ => (sliceForm j t A + s • sliceForm j t a) z) 0 =
      sliceForm j t a z := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (sliceForm j t a z)).const_add
      (sliceForm j t A z)).deriv
  simp only [h2, zero_smul, add_zero] at h1
  exact (Perturbation.hasDerivAt_toFun hA ha _ hy).unique
    (((headForm 3 _).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
      (.of_forall fun s => hS _ (hA.add (ha.const_smul s)) y))

/-- **Slice terms which change with the time** have symmetric derivatives. -/
theorem Perturbation.isSymmetricOn_of_forall_exists [CompactSpace N]
    (h : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : ∀ t ∈ O, ∀ y, (t, y) ∈ j.source) (hP : ∀ t ∈ O, ∃ S : SliceTerm G,
      ∀ A, F.IsConnection A → ∀ y,
        P.toFun A (j (t, y)) = liftForm (S.toFun (timeSlice (A ∘ j) t) y)) :
    P.IsSymmetricOn (j.target ∩ (fun x => (j.symm x).1) ⁻¹' O) := by
  choose! S hS using hP
  have h0 {A a b : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a)
      (hac : HasCompactSupport a) (hb : F.IsConnection b) (hbc : HasCompactSupport b)
      (hb0 : tsupport b ⊆ j.target ∩ (fun x => (j.symm x).1) ⁻¹' O) :
      ∫ x, ⟪P.deriv A a x, b x⟫ ∂T.volume = ∫ t, O.indicator (fun t => ∫ y,
        ⟪(S t).deriv (sliceForm j t A) (sliceForm j t a) y, sliceForm j t b y⟫ ∂T'.volume) t := by
    have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient J N
    have hb1 {x : M} (hx : b x ≠ 0) := hb0 (subset_tsupport b hx)
    rw [h.toIsIdentification.integral_eq (integrable_inner_deriv hA ha hb hbc) fun x hx => by
      rw [not_imp_comm.1 (fun h0 => (hb1 h0).1) hx, inner_zero_right]]
    have h1 := h.toIsIdentification.ae_comp (ae_majorant_ne_top (P := P) ha.1
      (ha.1.memLp 2 hac).eLpNorm_ne_top)
    rw [MetricFrame.volume_cylinder] at h1
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with t ht
    by_cases htO : t ∈ O
    · rw [indicator_of_mem htO]
      refine integral_congr_ae ?_
      filter_upwards [ht] with y hy
      rw [indicator_of_mem (hO t htO y), Function.comp_apply,
        deriv_eq_liftForm h hA ha (hO t htO) (hS t htO) (hy (hO t htO y)), End.inner_liftForm]
      rfl
    · rw [indicator_of_notMem htO]
      refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      by_cases hy : (t, y) ∈ j.source
      · refine (indicator_of_mem hy _).trans ?_
        rw [Function.comp_apply, not_imp_comm.1 (fun h0 => (hb1 h0).2)
          (by rwa [mem_preimage, j.left_inv hy]), inner_zero_right]
        rfl
      · exact indicator_of_notMem hy _
  intro A a b hA ha hb hac haU hbc hbU
  have h1 : ∫ x, ⟪a x, P.deriv A b x⟫ ∂T.volume = ∫ x, ⟪P.deriv A b x, a x⟫ ∂T.volume := by
    simp only [real_inner_comm]
  rw [h1, h0 hA ha hac hb hbc hbU, h0 hA hb hbc ha hac haU]
  refine congrArg _ (funext fun t => ?_)
  by_cases ht : t ∈ O
  · rw [indicator_of_mem ht, indicator_of_mem ht, (S t).integral_inner_deriv
      (isConnection_slice h (hO t ht) hA) (isConnection_slice h (hO t ht) ha)
        (isConnection_slice h (hO t ht) hb)]
    simp only [real_inner_comm]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

end Cylinder

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ} {R : ℝ}

/-- **Families whose terms are slice terms** on the ends, which may change with the time. -/
theorem Family.hasSliceTerms_of_exists_eq (hR : 0 ≤ R)
    (h : ∀ k, ∃ C : ℝ≥0, ∀ t, R < ε k * t → ∃ S : SliceTerm (N k).bundle, S.majorant.bound ≤ C ∧
      ∀ A, F.IsConnection A → ∀ y,
        P.term l A ((W.endAt k).map (t, y)) = liftForm (S.toFun ((W.toEnd k).slice A t) y)) :
    P.HasSliceTerms l W R where
  isSymmetricOn {Q} k hQ := by
    obtain ⟨C, hC⟩ := h k
    refine (Perturbation.isSymmetricOn_of_forall_exists (P := Q) (O := {t | R < ε k * t})
      (W.endAt k).isIdentification
      (fun t ht y => ((W.endAt k).mem_source_map (t, y)).2 (hR.trans_lt ht)) fun t ht => ?_).mono
        fun x hx => ⟨hx.1, hx.2.trans_eq ?_⟩
    · obtain ⟨S, -, hS⟩ := hC t ht
      exact ⟨S, hQ ▸ hS⟩
    · exact (congrArg W.time ((W.endAt k).map.right_inv hx.1)).symm.trans
        (W.isEndSystem.apply_map k _ ((W.endAt k).map.map_target hx.1))
  exists_eq := h

end FurtherProofs.Orbifold
