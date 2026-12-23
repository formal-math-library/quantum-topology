/-
The smooth sections with compact support separate the square integrable sections over the cylinder,
and operators with an adjoint on them are closable.
-/
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.SobolevSections.Closable

/-!
# The fundamental lemma for sections over the cylinder

A square integrable section over an open part of the cylinder whose integral against every smooth
section with compact support is zero vanishes.  So the zero section has only the image zero under
the closure of an operator that has an adjoint on the smooth sections with compact support.

## Main results

* `SingularInstanton.SobolevData.eq_zero_of_forall_integralAgainst`: the fundamental lemma.
* `SingularInstanton.SobolevData.eq_zero_of_isImage_zero`: operators with an adjoint are closable.
-/

open scoped Quaternion ContDiff RealInnerProductSpace NNReal ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace SobolevData

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

/-- An imaginary quaternion orthogonal to the imaginary units is zero. -/
theorem eq_zero_of_inner_imUnit {x : ℍ[ℝ]} (h0 : x.re = 0) (h : ∀ b, ⟪imUnit b, x⟫ = 0) :
    x = 0 := by
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  simp only [inner_eq_components, imUnit] at e0 e1 e2
  ext <;> simp_all

/-- A section with finite weighted norm is integrable over a compact part of the open part. -/
theorem integrableOn_of_isCompact (h : S.IsQuadratic N) {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K)
    (hKS : ∀ q ∈ K, q.2 ∈ S.slice q.1) {u : SectionClass} (hu : S.normSq N ε u < ⊤) :
    IntegrableOn u {p | (p.1, toQuaternion p.2) ∈ K} cylinderMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_norm h ε hK hKS
  have hfin : IsFiniteMeasure (cylinderMeasure.restrict
      {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_preimage hK).measure_lt_top⟩
  have h2 : MemLp u 2 (cylinderMeasure.restrict
      {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K}) := by
    refine ⟨u.aestronglyMeasurable.restrict, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have e := (hC u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu)
    simpa using e
  exact h2.integrable (by norm_num)

/-- The section with the constant value `v` times the function `g` of the cylinder. -/
def bumpSection (g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : PairPath :=
  open Classical in fun t =>
    (fun x => if ‖x‖ = 1 then g (t, Quaternion.linearIsometryEquivTuple x) • v.1 else 0,
      fun a x => if ‖x‖ = 1 then g (t, Quaternion.linearIsometryEquivTuple x) • v.2 a else 0)

theorem valueAt_bumpSection (g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))
    {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hp : ‖toQuaternion p.2‖ = 1) :
    valueAt (bumpSection g v) p = g p • v := by
  have e : Quaternion.linearIsometryEquivTuple (toQuaternion p.2) = p.2 := by
    rw [toQuaternion_eq_symm, LinearIsometryEquiv.apply_symm_apply]
  refine Prod.ext ?_ (funext fun a => ?_) <;>
    simp only [valueAt, bumpSection, hp, if_true, e] <;> rfl

/-- A smooth function with compact support in the open part gives smooth sections. -/
theorem bumpSection_mem_testSections {U : Set (ℝ × ℍ[ℝ])}
    (hUS : ∀ t x, ‖x‖ = 1 → (t, x) ∈ U → x ∈ S.slice t)
    {g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {p | (p.1, toQuaternion p.2) ∈ U}) {v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])}
    (hv : v.1.re = 0 ∧ ∀ a, (v.2 a).re = 0) : bumpSection g v ∈ S.testSections := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] =>
      g (p.1, Quaternion.linearIsometryEquivTuple (‖p.2‖⁻¹ • p.2))) {p | p.2 ≠ 0} := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ‖q.2‖⁻¹ • q.2) p :=
      (contDiffAt_inv_norm_smul hp).comp p contDiffAt_snd
    exact (hg.contDiffAt.comp p (contDiffAt_fst.prodMk
      (Quaternion.linearIsometryEquivTuple.contDiff.contDiffAt.comp p h1))).contDiffWithinAt
  have hc : ∀ w : ℍ[ℝ], ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => open Classical in
      if ‖‖p.2‖⁻¹ • p.2‖ = 1 then
        g (p.1, Quaternion.linearIsometryEquivTuple (‖p.2‖⁻¹ • p.2)) • w else 0) {p | p.2 ≠ 0} :=
    fun w => (hs.smul_const w).congr fun p hp => if_pos (norm_inv_norm_smul hp)
  refine ⟨hc v.1, fun a => hc (v.2 a), fun t x => ?_,
    (fun p => (p.1, toQuaternion p.2)) '' tsupport g ∩ {q | ‖q.2‖ = 1}, ?_, ?_, ?_⟩
  · refine ⟨?_, fun a => ?_⟩ <;> simp only [bumpSection] <;> split_ifs <;> simp [hv]
  · exact (hgc.image (continuous_fst.prodMk (continuous_toQuaternion.comp
      continuous_snd))).inter_right (isClosed_eq continuous_snd.norm continuous_const)
  · rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
    exact hUS _ _ hn (hgU hp)
  · intro t x hx
    have h0 : ‖x‖ = 1 → g (t, Quaternion.linearIsometryEquivTuple x) = 0 := fun hn => by
      refine image_eq_zero_of_notMem_tsupport fun hp => hx ⟨⟨_, hp, Prod.ext rfl ?_⟩, hn⟩
      exact Quaternion.linearIsometryEquivTuple.symm_apply_apply x
    refine ⟨?_, fun a => ?_⟩ <;> simp only [bumpSection] <;> split_ifs with hn <;>
      first | rfl | rw [h0 hn, zero_smul]

/-- A square integrable section whose integral against every smooth section with compact support
is zero vanishes. -/
theorem eq_zero_of_forall_integralAgainst (h : S.IsQuadratic N) (hS : S.IsOpenPart)
    {w : SectionClass} (hw : w ∈ S.squareIntegrable N ε)
    (h0 : ∀ η ∈ S.testSections, integralAgainst η (ofClass w) = 0) : w = 0 := by
  obtain ⟨U, hU, hUS⟩ := hS.exists_isOpen
  have hU' : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ U} :=
    hU.preimage (continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd))
  have key : ∀ v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]), (v.1.re = 0 ∧ ∀ a, (v.2 a).re = 0) →
      ∀ᵐ p ∂cylinderMeasure, (p.1, toQuaternion p.2) ∈ U → valueInner v (w p) = 0 := by
    intro v hv
    have hvc : Continuous (valueInner v) := by unfold valueInner; fun_prop
    refine hU'.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc hgU => ?_
    · refine (locallyIntegrableOn_iff hU'.isLocallyClosed).2 fun k hk hkc => ?_
      have hK : IsCompact ((fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2)) '' k ∩
          {q | ‖q.2‖ = 1}) :=
        (hkc.image (continuous_fst.prodMk (continuous_toQuaternion.comp
          continuous_snd))).inter_right (isClosed_eq continuous_snd.norm continuous_const)
      have hi := integrableOn_of_isCompact h hK (by
        rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
        exact (hUS _ _ hn).2 (hk hp)) hw.2
      have hik : IntegrableOn w k cylinderMeasure := hi.mono_set_ae <|
        ae_norm_eq_one.mono fun p hp hpk => ⟨⟨p, hpk, rfl⟩, hp⟩
      refine (hik.norm.const_mul (4 * ‖v‖)).mono'
        (hvc.comp_aestronglyMeasurable hik.1) (Eventually.of_forall fun p => ?_)
      exact abs_valueInner_le v (w p)
    · have e := h0 _ (bumpSection_mem_testSections (fun t x hx => (hUS t x hx).2) hg hgc hgU hv)
      rw [integralAgainst_eq] at e
      refine (integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)).trans e
      simp only [valueAt_ofClass, valueAt_bumpSection g v hp, valueInner, Prod.smul_fst,
        Prod.smul_snd, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, mul_add,
        Finset.mul_sum]
  have k1 := ae_all_iff.2 fun b => key (imUnit b, 0) ⟨re_imUnit b, fun _ => rfl⟩
  have k2 := ae_all_iff.2 fun a => ae_all_iff.2 fun b => key (0, Pi.single a (imUnit b))
    ⟨rfl, fun c => by by_cases hc : c = a <;> simp [hc, re_imUnit]⟩
  refine AEEqFun.ext ?_
  filter_upwards [k1, k2, hw.1, ae_norm_eq_one, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h1 h2 h3 h4 h5
  rw [h5]
  by_cases hp : (p.1, toQuaternion p.2) ∈ U
  · refine Prod.ext (eq_zero_of_inner_imUnit h3.1 fun b => ?_) (funext fun a =>
      eq_zero_of_inner_imUnit (h3.2.1 a) fun b => ?_)
    · simpa [valueInner] using h1 b hp
    · have e := h2 a b hp
      rw [valueInner, Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)] at e
      simpa using e
  · exact h3.2.2 fun hs => hp ((hUS _ _ h4).1 hs)

/-- The zero section has only the image zero under the closure of an operator with an adjoint on
the smooth sections with compact support. -/
theorem eq_zero_of_isImage_zero (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm)
    (hS : S.IsOpenPart) {D : PairPath → PairPath} (hD : S.IsTestOperator D)
    (hadj : ∀ η ∈ S.testSections, ∃ η' ∈ S.testSections, ∀ φ ∈ S.testSections,
      integralAgainst η (D φ) = integralAgainst η' φ)
    {w : SectionClass} (hw : S.IsImage D ε 0 w) : w = 0 := by
  obtain ⟨h0, hw, φ, hφ, h1, h2⟩ := hw
  refine eq_zero_of_forall_integralAgainst hV hS hw fun η hη => ?_
  obtain ⟨η', hη', he⟩ := hadj η hη
  have e1 := tendsto_integralAgainst hV hη hw.2 h2
  have e2 := tendsto_integralAgainst hN hη' h0.2 h1
  have ez : integralAgainst η' (ofClass 0) = 0 := by
    rw [integralAgainst_eq]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
      (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
    rw [valueAt_ofClass, hp]
    simp [valueInner]
  rw [ez] at e2
  refine tendsto_nhds_unique e1 (e2.congr fun n => ?_)
  have c1 : integralAgainst η' (ofClass (toClass (φ n))) = integralAgainst η' (φ n) :=
    integralAgainst_congr η' (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (hφ n)))
  have c2 : integralAgainst η (ofClass (toClass (D (φ n)))) = integralAgainst η (D (φ n)) :=
    integralAgainst_congr η (valueAt_ofClass_toClass (hD.measurable _ (hφ n)))
  rw [c1, c2, he _ (hφ n)]

end SobolevData

end SingularInstanton
