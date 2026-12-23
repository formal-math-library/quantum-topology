/-
Holomorphic forms that represent the values at a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Sobolev
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Reproducing

/-!
# Holomorphic forms that represent the values at a point

On a closed surface with a unitary representation the value of a holomorphic one-form at a point,
paired with a vector, is the inner product with one holomorphic one-form.  It is the holomorphic
part of a form with support near the point.

## Main definitions

* `FurtherTheory.Faithful.IsPointForm`: the form represents the value at the point.

## Main results

* `FurtherTheory.Faithful.IsPointForm.eqOn`: uniqueness.
* `FurtherTheory.Faithful.IsCutoff.isPointForm`: the holomorphic part of a form with support near
  the point.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {x : ℂ} {Y : V}

/-- A smooth function with support near `x` whose integral against the conjugate of a holomorphic
function is the conjugate of the value at `x`. -/
def pointBump (x z : ℂ) : ℂ :=
  -conj (cutPoleBar z x)

/-- The integral of the function against the conjugate of a holomorphic function. -/
theorem integral_pointBump_mul (hx : x ∈ upperHalfPlaneSet) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    ∫ z, pointBump x z * conj (f z) = conj (f x) := by
  have h := congrArg conj (integral_cutPoleBar_mul hx hf)
  rw [← integral_conj, map_neg, neg_eq_iff_eq_neg.symm, ← integral_neg] at h
  simpa [pointBump] using h

/-- The function is smooth. -/
theorem contDiff_pointBump (hx : x ∈ upperHalfPlaneSet) : ContDiff ℝ ∞ (pointBump x) :=
  contDiff_iff_contDiffAt.2 fun z => (conjCLE.contDiff.contDiffAt.comp z
    ((contDiffAt_cutPoleBar hx).comp z (f := fun z : ℂ => (z, x)) (by fun_prop))).neg

/-- The function vanishes outside a compact part of the half-plane. -/
theorem exists_isCompact_pointBump (hx : x ∈ upperHalfPlaneSet) :
    ∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧ Function.support (pointBump x) ⊆ L := by
  obtain ⟨L, hL, hLU, hev⟩ := exists_isCompact_diagCutoff hx
  refine ⟨L, hL, hLU, fun z hz => hev.self_of_nhds z fun h0 => hz ?_⟩
  rw [pointBump, (cutPole_eq_zero hx h0).2, map_zero, neg_zero]

/-- The integral of a holomorphic form against the function is its value at `x`. -/
theorem integral_inner_pointBump (hx : x ∈ upperHalfPlaneSet) {ψ : ℂ → V}
    (hψ : DifferentiableOn ℂ ψ upperHalfPlaneSet) {c : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c upperHalfPlaneSet) (Y : V) :
    ∫ z, inner ℂ (ψ z) ((pointBump x z * conj (c z)) • Y) = inner ℂ (ψ x) (conj (c x) • Y) := by
  have h := integral_pointBump_mul hx (f := fun z => c z * inner ℂ Y (ψ z))
    (hc.mul ((innerSL ℂ Y).differentiable.comp_differentiableOn hψ))
  simpa only [map_mul, inner_conj_symm, inner_smul_right, mul_assoc] using h

/-- The inner product over the cut-off of an equivariant form with a sum of translates. -/
theorem IsCutoff.integral_inner_formSum (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) {G F : ℂ → V} (hG : IsEquivariantForm ι R G)
    (hGc : ContinuousOn G upperHalfPlaneSet) (hF : Integrable F) (hFL : Function.support F ⊆ L) :
    ∫ z, inner ℂ (G z) (χ z • formSum ι R F z) = ∫ z, inner ℂ (G z) (F z) := by
  have hts : tsupport (fun z => χ z • G z) ⊆ tsupport χ := tsupport_smul_subset_left χ _
  have e := Faithful.integral_inner_formSum (R := R) h hL hLU hF hFL (ψ := fun z => χ z • G z)
    (ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.smul hGc)
      isOpen_upperHalfPlaneSet (hts.trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right
    (hts.trans hχ.tsupport_subset)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (e.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  · simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, conj_ofReal]
  · by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [hχ.formSum_smul h hG hz]
    · have h0 : F z = 0 := by_contra fun hn => hz (hLU (hFL hn))
      simp [h0]

/-- The inner product of continuous forms over the cut-off exists. -/
theorem IsCutoff.integrable_inner (hχ : IsCutoff ι χ) {G F : ℂ → V}
    (hG : ContinuousOn G upperHalfPlaneSet) (hF : ContinuousOn F upperHalfPlaneSet) :
    Integrable fun z => inner ℂ (G z) (χ z • F z) := by
  have hs : tsupport (fun z => inner ℂ (G z) (χ z • F z)) ⊆ tsupport χ :=
    closure_mono fun z hz h0 => hz (by simp [h0])
  exact Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
    (hG.inner (hχ.contDiff.continuous.continuousOn.smul hF)) isOpen_upperHalfPlaneSet
    (hs.trans hχ.tsupport_subset))
    (hχ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)

/-- A holomorphic form orthogonal to itself vanishes. -/
theorem IsCutoff.eq_zero_of_integral_inner (hχ : IsCutoff ι χ) {φ : ℂ → V}
    (hφ : φ ∈ holomorphicForms ι R) (h0 : ∫ z, inner ℂ (φ z) (χ z • φ z) = 0) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : φ z = 0 := by
  have e1 : ∫ z, χ z * ‖φ z‖ ^ 2 = 0 := by
    refine ofReal_injective ((integral_ofReal (f := fun z => χ z * ‖φ z‖ ^ 2)).symm.trans
      (Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h0))
    simp only [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have e2 := hχ.eq_zero_of_integral (η := fun z => ‖φ z‖ ^ 2) (hφ.2.continuousOn.norm.pow 2)
    (fun z _ => sq_nonneg _) (fun γ z hz h0 => ?_) e1 hz
  · simpa using e2
  · have e3 := hφ.1 γ z hz
    have e4 : φ (moebius (ι γ) z) = 0 := by simpa using h0
    rw [e4, smul_zero] at e3
    simpa using e3.symm

/-- The holomorphic form `φ` represents the value at `x`, paired with the vector `Y`. -/
structure IsPointForm (χ : ℂ → ℝ) (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (x : ℂ) (Y : V)
    (φ : ℂ → V) : Prop where
  mem : φ ∈ holomorphicForms ι R
  integral_inner : ∀ ψ ∈ holomorphicForms ι R, ∫ z, inner ℂ (ψ z) (χ z • φ z) = inner ℂ (ψ x) Y

/-- The form is unique on the half-plane. -/
theorem IsPointForm.eqOn (hχ : IsCutoff ι χ) {φ φ' : ℂ → V} (hφ : IsPointForm χ ι R x Y φ)
    (hφ' : IsPointForm χ ι R x Y φ') : EqOn φ φ' upperHalfPlaneSet := fun z hz => by
  have h1 := sub_mem hφ.mem hφ'.mem
  refine sub_eq_zero.1 (hχ.eq_zero_of_integral_inner h1 ?_ hz)
  have h2 := fun ψ hψ => (hφ.integral_inner ψ hψ).trans (hφ'.integral_inner ψ hψ).symm
  have hi : ∀ ψ ∈ holomorphicForms ι R, Integrable fun z => inner ℂ ((φ - φ') z) (χ z • ψ z) :=
    fun ψ hψ => hχ.integrable_inner h1.2.continuousOn hψ.2.continuousOn
  rw [← sub_eq_zero.2 (h2 _ h1), ← integral_sub (hi φ hφ.mem) (hi φ' hφ'.mem)]
  simp only [← inner_sub_right, ← smul_sub]
  rfl

/-- **The holomorphic part of a form with support near a point** represents the value at the
point. -/
theorem IsCutoff.isPointForm [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {b φ e : ℂ → V} (hb : ∀ ψ ∈ holomorphicForms ι R,
      ∫ z, inner ℂ (ψ z) (χ z • b z) = inner ℂ (ψ x) Y)
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) (he : e ∈ equivariantMaps ι R)
    (hbe : IsEquivariantForm ι R b) (hbφ : ∀ z ∈ upperHalfPlaneSet, b z = dz e z + φ z) :
    IsPointForm χ ι R x Y φ := by
  have hed := (contDiffOn_dz he.2).1.continuousOn
  have hm : φ ∈ holomorphicForms ι R := ⟨fun γ z hz => by
    have e1 := hbe γ z hz
    have e2 := (he.1.dz_moebius (he.2.of_le (by norm_num)) γ hz).1
    rwa [hbφ _ (moebius_mem _ hz), hbφ z hz, smul_add, e2, map_add, add_right_inj] at e1, hφ⟩
  refine ⟨hm, fun ψ hψ => ?_⟩
  rw [← hb ψ hψ, ← zero_add (∫ z, inner ℂ (ψ z) (χ z • φ z)),
    ← hχ.integral_inner_smul_dz_eq_zero h hψ.1 hψ.2 he.1 he.2,
    ← integral_add (hχ.integrable_inner hψ.2.continuousOn hed)
      (hχ.integrable_inner hψ.2.continuousOn hφ.continuousOn)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · simp only [hbφ z hz, smul_add, inner_add_right]
  · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
    simp [h0]

end FurtherTheory.Faithful
