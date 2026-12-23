/-
Transport of orientations through an operator with a kernel.
-/
import Canon.Lemmas.InstantonFloer.RankOneTransport
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples

/-!
# Transport through an operator with a kernel

An operator plus a multiple of an operator of rank one has the same domain.  If `D` is invertible
and `∫ ⟨η, u⟩ = 1`, the operators `φ ↦ D φ - 2 r ∫ ⟨η, φ⟩ D u`, `0 ≤ r ≤ 1`, are invertible except
for `r = 1 / 2`, where `u` is in the kernel, and transport along them reverses the orientation.

## Main results

* `SingularInstanton.SobolevData.isImage_addRankOne`: the closure of the sum.
* `SingularInstanton.SobolevData.isTransportSign_addRankOne`: transport through a kernel.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {D : PairPath → PairPath} {z η : PairPath} {ε : ℝ}

/-- The operator `φ ↦ D φ + c ∫ ⟨η, φ⟩ z`. -/
def addRankOne (D : PairPath → PairPath) (z η : PairPath) (c : ℝ) (φ : PairPath) : PairPath :=
  D φ + (c * integralAgainst η φ) • z

variable (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm)
  (hz : z ∈ S.testSections) (hη : η ∈ S.testSections)
include hN hV hz hη

/-- The closure of the sum has the values of the closure of the operator plus those of the operator
of rank one. -/
theorem isImage_addRankOne (hD : S.IsTestOperator D) (c : ℝ) {v w : SectionClass}
    (h : S.IsImage D ε v w) : S.IsImage (addRankOne D z η c) ε v
      (w + (c * integralAgainst η (ofClass v)) • toClass z) := by
  obtain ⟨hv, hw, φ, hφ, h1, h2⟩ := h
  have hDz := hV.toClass_mem ε hz
  have hs := isSupported_of_mem hDz
  refine ⟨hv, hV.add_smul_mem hw hDz _, φ, hφ, h1, ?_⟩
  have h3 := (tendsto_integralAgainst hN hη hv.2 h1).const_mul c
  have h4 (n : ℕ) : integralAgainst η (ofClass (toClass (φ n))) = integralAgainst η (φ n) :=
    integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (hφ n)))
  simp only [h4] at h3
  set a := c * integralAgainst η (ofClass v)
  have h5 : Tendsto (fun n => S.normSq S.valueNorm ε
      ((c * integralAgainst η (φ n)) • toClass z - a • toClass z)) atTop (𝓝 0) := by
    have h6 : Tendsto (fun n => ENNReal.ofReal (2 * (c * integralAgainst η (φ n) - a) ^ 2) *
        S.normSq S.valueNorm ε (toClass z)) atTop (𝓝 0) := by
      have h7 := ENNReal.tendsto_ofReal (((h3.sub_const a).pow 2).const_mul 2)
      rw [sub_self, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero] at h7
      simpa using ENNReal.Tendsto.mul_const h7 (Or.inr hDz.2.ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => bot_le)
      fun n => ?_
    have h7 := hV.normSq_add_smul_le isSupported_zero hs (c * integralAgainst η (φ n) - a) ε
    rwa [hV.normSq_zero, mul_zero, zero_add, zero_add,
      show (c * integralAgainst η (φ n) - a) • toClass z =
        (c * integralAgainst η (φ n)) • toClass z - a • toClass z by module] at h7
  have h6 (b : ℝ) : S.IsSupported (b • toClass z) := by
    simpa using isSupported_zero.add_smul hs b
  refine (hV.tendsto_add_smul (c := 1) (fun n => isSupported_toClass (hD.measurable _ (hφ n))
    (hD.supported _ (hφ n))) (fun n => h6 _) (isSupported_of_mem hw) (h6 a) h2 h5).congr fun n => ?_
  rw [addRankOne, toClass_add_smul (hD.measurable _ (hφ n)) (aestronglyMeasurable_of_test hz)]
  congr 1
  module

omit hV hz in
/-- The integral against a section is linear on smooth sections with compact support. -/
theorem integralAgainst_test {φ ψ : PairPath} (hφ : φ ∈ S.testSections) (hψ : ψ ∈ S.testSections)
    (c : ℝ) : integralAgainst η (φ + c • ψ) = integralAgainst η φ + c * integralAgainst η ψ := by
  have h (χ : PairPath) (hχ : χ ∈ S.testSections) :
      integralAgainst η (ofClass (toClass χ)) = integralAgainst η χ :=
    integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test hχ))
  have h1 := integralAgainst_add_smul hN hη (hN.toClass_mem 0 hφ).2 (hN.toClass_mem 0 hψ).2 c
  rwa [← toClass_add_smul (aestronglyMeasurable_of_test hφ) (aestronglyMeasurable_of_test hψ),
    h _ (add_smul_mem_testSections hφ hψ c), h φ hφ, h ψ hψ] at h1

/-- The sum is closable. -/
theorem IsClosable.addRankOne (hD : S.IsClosable D) (c : ℝ) :
    S.IsClosable (addRankOne D z η c) := by
  have h : S.IsTestOperator (SobolevData.addRankOne D z η c) :=
    { map_add_smul := fun φ hφ ψ hψ a => by
        simp only [SobolevData.addRankOne, hD.map_add_smul φ hφ ψ hψ,
          integralAgainst_test hN hη hφ hψ]
        module
      measurable := fun φ hφ => by
        rw [SobolevData.addRankOne, valueAt_add, valueAt_smul]
        exact (hD.measurable φ hφ).add ((aestronglyMeasurable_of_test hz).const_smul _)
      supported := fun φ hφ p hp => by
        rw [SobolevData.addRankOne, valueAt_add, valueAt_smul, Pi.add_apply, Pi.smul_apply,
          hD.supported φ hφ p hp, valueAt_eq_zero_of_test hz hp, smul_zero, add_zero] }
  refine { h with eq_zero_of_isImage := fun ε w hw => ?_ }
  have h1 := isImage_addRankOne hN hV hz hη h (-c) hw
  have h2 : SobolevData.addRankOne (SobolevData.addRankOne D z η c) z η (-c) = D := by
    funext φ
    simp only [SobolevData.addRankOne]
    module
  have h3 : integralAgainst η (ofClass 0) = 0 := by
    have h4 := integralAgainst_add_smul hN hη (hN.zero_mem 0).2 (hN.zero_mem 0).2 1
    rw [one_smul ℝ (0 : SectionClass), add_zero, one_mul] at h4
    exact left_eq_add.1 h4
  rw [h2, h3, mul_zero, zero_smul ℝ (toClass z), add_zero] at h1
  exact hD.eq_zero_of_isImage ε w h1

/-- The domain of the sum is that of the operator. -/
theorem domain_addRankOne (hD : S.IsClosable D) (c ε : ℝ) :
    S.domain (addRankOne D z η c) ε = S.domain D ε := by
  refine Set.Subset.antisymm (fun v ⟨w, h⟩ => ?_) fun v ⟨w, h⟩ =>
    ⟨_, isImage_addRankOne hN hV hz hη hD.toIsTestOperator c h⟩
  have h1 := isImage_addRankOne hN hV hz hη (hD.addRankOne hN hV hz hη c).toIsTestOperator (-c) h
  have h2 : addRankOne (addRankOne D z η c) z η (-c) = D := by
    funext φ
    simp only [addRankOne]
    module
  exact ⟨_, h2 ▸ h1⟩

/-- The closure of the sum on the domain. -/
theorem extend_addRankOne (hD : S.IsClosable D) (c : ℝ) {v : SectionClass}
    (hv : v ∈ S.domain D ε) : S.extend (addRankOne D z η c) ε v =
      S.extend D ε v + (c * integralAgainst η (ofClass v)) • toClass z := by
  obtain ⟨w, h⟩ := hv
  have h1 := hD.addRankOne hN hV hz hη c
  rw [extend_eq hN hV hD.toIsTestOperator (hD.eq_zero_of_isImage ε) h,
    extend_eq hN hV h1.toIsTestOperator (h1.eq_zero_of_isImage ε)
      (isImage_addRankOne hN hV hz hη hD.toIsTestOperator c h)]

omit hz in
/-- The integral against a section is linear on the domain of an operator. -/
theorem isLinearMap_integralAgainst (hD : S.IsClosable D) (ε : ℝ) :
    IsLinearMap ℝ fun v : domainSubmodule hN hV hD.toIsTestOperator ε =>
      integralAgainst η (ofClass v.1) := by
  have h1 (v w : domainSubmodule hN hV hD.toIsTestOperator ε) (c : ℝ) :
      integralAgainst η (ofClass (v.1 + c • w.1)) =
        integralAgainst η (ofClass v.1) + c * integralAgainst η (ofClass w.1) :=
    integralAgainst_add_smul hN hη v.2.choose_spec.1.2 w.2.choose_spec.1.2 c
  have h2 (v w : domainSubmodule hN hV hD.toIsTestOperator ε) :
      integralAgainst η (ofClass (v.1 + w.1)) =
        integralAgainst η (ofClass v.1) + integralAgainst η (ofClass w.1) := by
    simpa only [one_smul ℝ w.1, one_mul] using h1 v w 1
  refine ⟨h2, fun c v => ?_⟩
  have h3 := h1 0 v c
  have h4 := h2 0 0
  rw [Submodule.coe_zero, add_zero] at h4
  rwa [Submodule.coe_zero, zero_add, left_eq_add.1 h4, zero_add] at h3

section Invertible

omit hz

variable (hD : S.IsClosable D) (hm : ∀ φ ∈ S.testSections, D φ ∈ S.testSections) {u : PairPath}
  (hu : u ∈ S.testSections) (h1 : integralAgainst η u = 1)
include hD hm hu h1

/-- The sum with the multiple `c` of the operator of rank one is invertible unless `c = -1`. -/
theorem bijOn_addRankOne (hb : Set.BijOn (S.extend D ε) (S.domain D ε) (S.values ε)) {c : ℝ}
    (hc : 1 + c ≠ 0) : Set.BijOn (S.extend (addRankOne D (D u) η c) ε)
      (S.domain (addRankOne D (D u) η c) ε) (S.values ε) := by
  have h2 := extend_toClass hN hV hD hm ε hu
  rw [domain_addRankOne hN hV (hm u hu) hη hD]
  exact bijOn_add_rankOne (U0 := domainSubmodule hN hV hD.toIsTestOperator ε)
    (T0 := hV.squareSubmodule ε) (q := fun v => integralAgainst η (ofClass v)) (u := toClass u)
    (isLinearMap_extend hN hV hD.toIsTestOperator (hD.eq_zero_of_isImage ε)) hb
    (isLinearMap_integralAgainst hN hV hη hD ε) h2.1
    ((integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test hu))).trans h1)
    hc fun v hv => by rw [extend_addRankOne hN hV (hm u hu) hη hD _ hv, h2.2]

/-- **Transport through an operator with a kernel** reverses the orientation. -/
theorem isTransportSign_addRankOne
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.BijOn (S.extend D ε) (S.domain D ε) (S.values ε))
    {e : Border PairPath PairPath} (he : e.m = 0 ∧ e.n = 0) :
    S.IsTransportSign (fun _ r => addRankOne D (D u) η (-2 * r)) (fun _ => e) (fun _ => e)
      (-1) := by
  filter_upwards [hb] with ε hb
  refine ⟨0, fun _ _ => ?_⟩
  have h2 := extend_toClass hN hV hD hm ε hu
  simp only [domain_addRankOne hN hV (hm u hu) hη hD, Set.biInter_const (Set.nonempty_Icc.2
    (zero_le_one' ℝ))]
  exact transportSign_add_rankOne (U0 := domainSubmodule hN hV hD.toIsTestOperator ε)
    (T0 := hV.squareSubmodule ε) (Q0 := S.forms) (q := fun v => integralAgainst η (ofClass v))
    (u := toClass u)
    (isLinearMap_extend hN hV hD.toIsTestOperator (hD.eq_zero_of_isImage ε)) hb
    (isLinearMap_integralAgainst hN hV hη hD ε) h2.1
    ((integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test hu))).trans h1)
    ⟨_, ⟨η, hη, rfl⟩, rfl⟩ (fun r v hv => by
      rw [extend_addRankOne hN hV (hm u hu) hη hD _ hv, h2.2]) he

end Invertible

omit hz hη in
/-- A border without unknowns and equations frames an operator that is invertible for all small
positive weights. -/
theorem isFraming_of_eventually_bijOn (hD : S.IsClosable D)
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.BijOn (S.extend D ε) (S.domain D ε) (S.values ε))
    {e : Border PairPath PairPath} (he : e.m = 0 ∧ e.n = 0) : S.IsFraming D e := by
  obtain ⟨m, n, ψ, Q, M⟩ := e
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := he
  exact ⟨⟨fun j => j.elim0, fun i => i.elim0⟩, hb.mono fun ε hb => isFraming_of_bijOn
    (U0 := domainSubmodule hN hV hD.toIsTestOperator ε) (T0 := hV.squareSubmodule ε)
    (isLinearMap_extend hN hV hD.toIsTestOperator (hD.eq_zero_of_isImage ε)) hb ⟨rfl, rfl⟩⟩

end SingularInstanton.SobolevData
