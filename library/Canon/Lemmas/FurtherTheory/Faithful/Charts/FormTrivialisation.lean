/-
Trivialisations of smooth families of cocompact groups with unitary representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeFamily
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation

/-!
# Trivialisations of families of groups and representations

A smooth family of cocompact groups of Moebius transformations with unitary representations has a
trivialisation near every parameter, by averages over the group.

## Main results

* `FurtherTheory.Faithful.exists_isFormTrivialisation`
-/

open Complex Set Filter Topology Function LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

universe u

variable {Γ : Type*} [Group Γ] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A group acting on linear maps, on the left through one representation and on the right through
the inverse of another. -/
def transferMap (R R' : Γ →* (V ≃ₗᵢ[ℂ] V)) : Γ →* Module.End ℝ (V →L[ℂ] V) where
  toFun γ :=
    { toFun := fun X => (R γ : V →L[ℂ] V) ∘L X ∘L (R' γ⁻¹ : V →L[ℂ] V)
      map_add' := fun X Y => by ext; simp
      map_smul' := fun c X => by ext; simp }
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp [LinearIsometryEquiv.mul_def]

/-- The average of the transfers from one representation to another. -/
def frameAverage (ι : Γ →* SL(2, ℝ)) (R R' : Γ →* (V ≃ₗᵢ[ℂ] V)) (χ : ℂ → ℝ) (z : ℂ) : V →L[ℂ] V :=
  orbitSum ι (transferMap R R') (fun w => χ w • 1) z

variable {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The average is equivariant. -/
theorem IsCutoff.frameAverage_moebius (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (R R' : Γ →* (V ≃ₗᵢ[ℂ] V)) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    frameAverage ι R R' χ (moebius (ι γ) z) =
      (R γ : V →L[ℂ] V) ∘L frameAverage ι R R' χ z ∘L (R' γ⁻¹ : V →L[ℂ] V) :=
  orbitSum_moebius h hχ.hasCompactSupport hχ.tsupport_subset
    (support_smul_subset_tsupport χ _) _ _ hz

/-- Near a point the average is a finite sum, for all representations. -/
theorem IsCutoff.exists_frameAverage (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ∃ S : Finset Γ, ∀ᶠ w in 𝓝 z, ∑ γ ∈ S, χ (moebius (ι γ) w) = 1 ∧
      ∀ R R' : Γ →* (V ≃ₗᵢ[ℂ] V), frameAverage ι R R' χ w =
        ∑ γ ∈ S, χ (moebius (ι γ) w) • ((R γ⁻¹ : V →L[ℂ] V) ∘L (R' γ : V →L[ℂ] V)) := by
  obtain ⟨S, hS⟩ := hχ.exists_sum h hz
  refine ⟨S, hS.mono fun w hw => ⟨hw.2, fun R R' => ?_⟩⟩
  rw [frameAverage, orbitSum, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hw.1 γ
    (subset_tsupport χ fun h0 => hγ (by simp only [h0, zero_smul, map_zero]))]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ext
  simp [transferMap]

/-- The average from a representation to itself is the identity. -/
theorem IsCutoff.frameAverage_self (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (R : Γ →* (V ≃ₗᵢ[ℂ] V)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : frameAverage ι R R χ z = 1 := by
  obtain ⟨S, hS⟩ := hχ.exists_frameAverage (V := V) h hz
  obtain ⟨h1, h2⟩ := hS.self_of_nhds
  have e : ∀ γ, (R γ⁻¹ : V →L[ℂ] V) ∘L (R γ : V →L[ℂ] V) = 1 := fun γ => by
    rw [map_inv]
    exact ContinuousLinearMap.ext (R γ).symm_apply_apply
  simp only [h2, e, ← Finset.sum_smul, h1, one_smul]

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The average depends smoothly on the point and the representation. -/
theorem IsCutoff.contDiffAt_frameAverage (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} (R' : Γ →* (V ≃ₗᵢ[ℂ] V)) {q : P}
    (hR : ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : P × ℂ => frameAverage ι (R p.1) R' χ p.2) (q, z) := by
  obtain ⟨S, hS⟩ := hχ.exists_frameAverage (V := V) h hz
  have hS' : ∀ᶠ p : P × ℂ in 𝓝 (q, z), frameAverage ι (R p.1) R' χ p.2 = ∑ γ ∈ S,
      χ (moebius (ι γ) p.2) • ((R p.1 γ⁻¹ : V →L[ℂ] V) ∘L (R' γ : V →L[ℂ] V)) :=
    (continuousAt_snd.eventually hS).mono fun p hp => hp.2 _ _
  refine ContDiffAt.congr_of_eventuallyEq ?_ hS'
  refine ContDiffAt.sum fun γ _ => ContDiffAt.fun_smul ?_ ?_
  · have h1 : ContDiffAt ℝ ∞ (fun y => χ (moebius (ι γ) y)) z :=
      hχ.contDiff.contDiffAt.comp z ((contDiffOn_moebius (ι γ)).contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz))
    exact h1.comp (q, z) (f := Prod.snd) contDiffAt_snd
  · exact ((((ContinuousLinearMap.compL ℂ V V V).flip (R' γ : V →L[ℂ] V)).restrictScalars
      ℝ).contDiff.contDiffAt.comp q (hR γ⁻¹)).comp (q, z) contDiffAt_fst

/-- **Trivialisations.**  A smooth family of cocompact groups with unitary representations has a
trivialisation near every parameter. -/
theorem exists_isFormTrivialisation [CompleteSpace V] {ι : P → Γ →* SL(2, ℝ)}
    {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} {U₀ : Set P} (hU₀ : IsOpen U₀) {q₀ : P} (hq₀ : q₀ ∈ U₀)
    (h : IsProperCocompact (ι q₀))
    (hι : ∀ q ∈ U₀, ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι p γ).1 i j) q)
    (hR : ∀ q ∈ U₀, ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q) :
    ∃ U ⊆ U₀, ∃ w A, IsFormTrivialisation ι R q₀ U w A := by
  have hH := isOpen_upperHalfPlaneSet
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  have hw : ∀ q ∈ U₀, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞
      (fun p : P × ℂ => averagePoint (ι q₀) (ι p.1) χ p.2) (q, z) := fun q hq z hz => by
    have h1 := hχ.contMDiffAt_averagePoint (J := 𝓘(ℝ, P)) h (ι' := ι) (q := q)
      (fun γ i j => (hι q hq γ i j).contMDiffAt) hz
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact h1.contDiffAt
  have hA : ∀ q ∈ U₀, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞
      (fun p : P × ℂ => frameAverage (ι q₀) (R p.1) (R q₀) χ p.2) (q, z) := fun q hq z hz =>
    hχ.contDiffAt_frameAverage h _ (hR q hq) hz
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  have hself : ∀ z ∈ upperHalfPlaneSet, averagePoint (ι q₀) (ι q₀) χ z = z := fun z hz =>
    hχ.averagePoint_self h hz
  have hpos : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ K, planeJacobian (averagePoint (ι q₀) (ι q) χ) z ≠ 0 ∧
      IsUnit (frameAverage (ι q₀) (R q) (R q₀) χ z) := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hz' := hKU hz
    refine Filter.Eventually.and ?_ ?_
    · obtain ⟨c1, c2⟩ := contDiffAt_dz_param (f := fun q => averagePoint (ι q₀) (ι q) χ)
        (hw q₀ hq₀ z hz')
      refine ContinuousAt.eventually_ne ((c1.continuousAt.norm.pow 2).sub
        (c2.continuousAt.norm.pow 2)) ?_
      simp [planeJacobian, (dz_of_eq_self hself hz').1, (dz_of_eq_self hself hz').2]
    · refine (hA q₀ hq₀ z hz').continuousAt.eventually (Units.isOpen.mem_nhds ?_)
      exact (congrArg IsUnit (hχ.frameAverage_self h (R q₀) hz')).mpr isUnit_one
  obtain ⟨U, hU, hUo, hqU⟩ := mem_nhds_iff.1 (hpos.and (hU₀.mem_nhds hq₀))
  have hm : ∀ q, MapsTo (averagePoint (ι q₀) (ι q) χ) upperHalfPlaneSet upperHalfPlaneSet :=
    fun q z hz => (hχ.averagePoint_spec h (ι q) hz).1
  refine ⟨U, fun q hq => (hU hq).2, fun q => averagePoint (ι q₀) (ι q) χ,
    fun q => frameAverage (ι q₀) (R q) (R q₀) χ, hUo, hqU,
    fun p hp => (hw p.1 (hU hp.1).2 p.2 hp.2).contDiffWithinAt,
    fun p hp => (hA p.1 (hU hp.1).2 p.2 hp.2).contDiffWithinAt, fun q _ => hm q,
    fun q hq z hz => ?_, fun q hq z hz => ?_, fun q _ γ z hz => hχ.averagePoint_moebius h _ γ hz,
    fun q _ γ z hz v => ?_, hself, fun z hz => hχ.frameAverage_self h _ hz⟩
  · obtain ⟨γ, hγ⟩ := hcov z hz
    have hwq : ContDiffOn ℝ 1 (averagePoint (ι q₀) (ι q) χ) upperHalfPlaneSet := fun y hy =>
      (((hw q (hU hq).2 y hy).comp (f := fun y : ℂ => (q, y)) y (by fun_prop)).of_le
        (by simp)).contDiffWithinAt
    obtain ⟨e1, e2⟩ := dz_mul_deriv_moebius hwq (hm q)
      (fun γ z hz => hχ.averagePoint_moebius h (ι q) γ hz) γ hz
    have hd : deriv (moebius (ι q₀ γ)) z ≠ 0 := by
      rw [(hasDerivAt_moebius _ hz).deriv]
      exact inv_ne_zero (pow_ne_zero 2 (denom_moebius_ne_zero _ hz))
    refine fun h0 => ((hU hq).1 _ hγ).1 ?_
    rw [planeJacobian, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h0 ⊢
    refine mul_right_cancel₀ (norm_ne_zero_iff.2 hd) ?_
    rw [← norm_mul, e1, norm_mul, h0, ← norm_mul, ← e2, norm_mul, RCLike.norm_conj]
  · obtain ⟨γ, hγ⟩ := hcov z hz
    have h1 := ((hU hq).1 _ hγ).2
    rw [hχ.frameAverage_moebius h _ _ γ hz] at h1
    exact (Units.isUnit_mul_units _ (R q₀ γ⁻¹).toContinuousLinearEquiv.toUnit).1
      ((Units.isUnit_units_mul (R q γ).toContinuousLinearEquiv.toUnit _).1 h1)
  · rw [hχ.frameAverage_moebius h _ _ γ hz, map_inv]
    exact congrArg (fun x => R q γ (frameAverage (ι q₀) (R q) (R q₀) χ z x))
      ((R q₀ γ).symm_apply_apply v)

end FurtherTheory.Faithful
