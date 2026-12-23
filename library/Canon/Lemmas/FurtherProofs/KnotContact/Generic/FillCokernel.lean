/-
Families of almost complex structures whose variations fill the cokernel of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Surjective

/-!
# Variations of the structure and the cokernel

The linearised equation of a holomorphic map is Fredholm, so it is onto together with the changes of
the equation with the structure, if only the zero functional vanishes on both.  A functional on the
right-hand sides gives functionals on the fields along parts of the map, for which there is unique
continuation.

## Main results

* `KnotContact.complexFrame_linearised`: the linearised equation in the complex frame.
* `KnotContact.IsVariedFamily.exists_eq_operator_add`: the variations fill the cokernel if
  functionals on fields along the map vanish.
-/

open MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily punctured)
open FloerAnalysis (GLUA.IsBoundedField continuousTests continuous_apply_of_tsupport_subset)
open HolomorphicCurve (IsHolomorphicOn)
open ScaledHalfPlane (IsMarking IsWeight area operator scale sections symbol)

/-- The functional `l` on the fields along the map `u` over `Ω` is bounded, and it is zero on the
linearised equation for the structure `J'` and on the changes of the equation with the structure
`vary J (W + ∑ t i μ i)`. -/
structure IsAnnihilator (J' J W : Phase → Phase →L[ℝ] Phase) (μ : ℕ → Phase → Phase →L[ℝ] Phase)
    (u : ℂ → Phase) {Ω : Set ℂ} (l : continuousTests Phase Ω →ₗ[ℝ] ℝ) : Prop where
  bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ f, |l f| ≤ c * (eLpNorm (f : ℂ → Phase) (4 : ℝ≥0) volume).toReal
  linearised : ∀ ξ : ℂ → Phase, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
    ∀ f : continuousTests Phase Ω, (∀ z, (f : ℂ → Phase) z =
      fderiv ℝ ξ z 1 + J' (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J' (u z) (ξ z) (fderiv ℝ u z Complex.I)) → l f = 0
  change : ∀ (t : Parameters) (f : continuousTests Phase Ω), (∀ z : ℂ, 0 < z.im →
    (f : ℂ → Phase) z = (ContinuousLinearMap.id ℝ Phase - W (u z)).inverse (combine μ t (u z)
      (fderiv ℝ u z 1 - J (u z) (fderiv ℝ u z Complex.I)))) → l f = 0

variable {L : Set Phase} {N : Phase → Phase} {J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {𝒯 : Set Target} {T : Target} {X : Finset ℂ} {w : ℂ → ℝ}
  {C : ℝ} {F : ℝ → Submodule ℝ Vec} {u : ℂ → Phase} {t₀ : Parameters}

/-- The linearised equation of a field along a holomorphic map, in the complex frame. -/
theorem complexFrame_linearised (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {z : ℂ} (hz : 0 < z.im) (hu : DifferentiableAt ℝ u z)
    (h0 : (u z).2 ≠ 0) (hJ2 : ∀ v, J (u z) (J (u z) v) = -v)
    (hi : (complexFrame J (u z)).IsInvertible)
    (hol : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0) {v : ℂ → Vec}
    (hv : DifferentiableAt ℝ v z) {ξ : ℂ → Phase}
    (hξ : ξ =ᶠ[𝓝 z] fun y => complexFrame J (u y) (v y)) :
    complexFrame J (u z) (fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I +
        linearTerm N J u z (v z)) =
      fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I) := by
  have hH : upperHalf ∈ 𝓝 z := Filter.mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) fun y (hy : 0 < y.im) => hy.le
  have hE : DifferentiableAt ℝ (fun y => complexFrame J (u y)) z :=
    ((contDiffAt_complexFrame hJ h0).differentiableAt (by simp)).comp z hu
  have h1 := hE.hasFDerivAt.clm_apply hv.hasFDerivAt
  rw [hξ.fderiv_eq, h1.fderiv, hξ.eq_of_nhds, linearTerm_eq hN hJ (mem_of_mem_nhds hH)
    hu.differentiableWithinAt h0 hi, fderivWithin_of_mem_nhds hH, hol, map_zero, map_zero, sub_zero,
    linearPotential, fderivWithin_of_mem_nhds hH, fderivWithin_of_mem_nhds hH, map_add, map_add,
    ContinuousLinearMap.comp_apply, hi.self_apply_inverse, complexFrame_smul hJ2]
  simp [turn]
  abel

/-- The inverse of the complex frame along a map is smooth. -/
private theorem contDiffOn_inverse_complexFrame (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {H : Set ℂ}
    (hH : IsOpen H) (hu : ContDiffOn ℝ ∞ u H) (h0 : ∀ z ∈ H, (u z).2 ≠ 0)
    (hi : ∀ z ∈ H, (complexFrame J (u z)).IsInvertible) :
    ContDiffOn ℝ ∞ (fun z => (complexFrame J (u z)).inverse) H := fun z hz => by
  have h1 := (contDiffAt_complexFrame hJ (h0 z hz)).comp z (hu.contDiffAt (hH.mem_nhds hz))
  exact ((hi z hz).contDiffAt_map_inverse.comp z h1).contDiffWithinAt

/-- The linearised equation of a smooth field with compact support is taken by the operator. -/
private theorem exists_operator_eq_linearised (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hJ2 : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (J x v) = -v)
    (hX : IsMarking X) (hw : IsWeight X C w)
    (hB : GLUA.IsBoundedField (area X w) (symbol X (linearTerm N J u)))
    (hu : IsHolomorphicOn J u {z | 0 < z.im}) (h0 : ∀ z ∈ {z : ℂ | 0 < z.im}, (u z).2 ≠ 0)
    (hi : ∀ z ∈ {z : ℂ | 0 < z.im}, (complexFrame J (u z)).IsInvertible) {ξ : ℂ → Phase}
    (hξ : ContDiff ℝ ∞ ξ) (hc : HasCompactSupport ξ) (hs : tsupport ξ ⊆ {z | 0 < z.im}) :
    ∃ η : sections X w F, operator X w F (linearTerm N J u) η =ᵐ[area X w] fun z => scale X z •
      (complexFrame J (u z)).inverse (fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I)) := by
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hP := contDiffOn_inverse_complexFrame hJ hH hu.1 h0 hi
  have h1 (z : ℂ) (hz : z ∉ tsupport ξ) :
      (fun z => (complexFrame J (u z)).inverse (ξ z)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
  have h2 : ContDiff ℝ ∞ fun z => (complexFrame J (u z)).inverse (ξ z) :=
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ tsupport ξ
      · exact (hP.contDiffAt (hH.mem_nhds (hs hz))).clm_apply hξ.contDiffAt
      · exact contDiffAt_const.congr_of_eventuallyEq (h1 z hz)
  have h3 : tsupport (fun z => (complexFrame J (u z)).inverse (ξ z)) ⊆ tsupport ξ := fun z hz => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (h1 z h) hz
  obtain ⟨η, hη⟩ := ScaledHalfPlane.exists_operator_eq (F := F) hX hw hB h2
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) h3) (h3.trans hs)
  refine ⟨η, ?_⟩
  filter_upwards [hη, ScaledHalfPlane.ae_pos_area X w] with z h4 hz
  have h5 := complexFrame_linearised hN hJ hz
    ((hu.1.contDiffAt (hH.mem_nhds hz)).differentiableAt (by simp)) (h0 z hz) (hJ2 _ (h0 z hz))
    (hi z hz) (hu.2 z hz) (h2.differentiable (by simp) z) (ξ := ξ) (by
      filter_upwards [hH.mem_nhds hz] with y hy using ((hi y hy).self_apply_inverse _).symm)
  rw [h4, ← h5, (hi z hz).inverse_apply_self]

/-- A compact part of the open half plane lies in a convex open set with compact closure there. -/
private theorem exists_convex_nhds {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ {z | 0 < z.im}) :
    ∃ Ω K' : Set ℂ, IsOpen Ω ∧ Convex ℝ Ω ∧ K ⊆ Ω ∧ Ω ⊆ K' ∧ IsCompact K' ∧
      K' ⊆ {z | 0 < z.im} := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_forall_le' Complex.continuous_im.continuousOn h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  exact ⟨{z | δ / 2 < z.im} ∩ ball 0 R, {z | δ / 2 ≤ z.im} ∩ closedBall 0 R,
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball,
    (convex_halfSpace_im_gt _).inter (convex_ball _ _),
    fun z hz => ⟨(half_lt_self hδ).trans_le (hKδ z hz), hR hz⟩,
    inter_subset_inter (fun z (hz : δ / 2 < z.im) => hz.le) ball_subset_closedBall,
    (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const Complex.continuous_im),
    fun z hz => (half_pos hδ).trans_le hz.1⟩

/-- A functional on the right-hand sides as one on fields, in a frame with the inverse `P`. -/
private theorem exists_functional (hX : IsMarking X) (hw : IsWeight X C w)
    (Λ : Lp Vec 4 (area X w) →L[ℝ] ℝ) {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im}) {P : ℂ → Phase →L[ℝ] Vec}
    (hP : ContinuousOn P K) :
    ∃ (l : continuousTests Phase Ω →ₗ[ℝ] ℝ) (c : ℝ), 0 ≤ c ∧
      (∀ f, |l f| ≤ c * (eLpNorm (f : ℂ → Phase) (4 : ℝ≥0) volume).toReal) ∧
      ∀ f : continuousTests Phase Ω, ∃ g : Lp Vec 4 (area X w),
        g =ᵐ[area X w] (fun z => scale X z • P z (f.1 z)) ∧ l f = Λ g := by
  obtain ⟨c, hc, hcg⟩ := ScaledHalfPlane.exists_eLpNorm_scale_smul_le (d := 3) hX hw hK hKi
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hP
  have hPc (f : continuousTests Phase Ω) : Continuous fun z => P z (f.1 z) :=
    continuous_apply_of_tsupport_subset hΩ (hP.mono hΩK) f.2.1 f.2.2.2
  have hPs (f : continuousTests Phase Ω) : tsupport (fun z => P z (f.1 z)) ⊆ K :=
    (closure_minimal (Function.support_subset_iff'.2 fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, map_zero]) (isClosed_tsupport f.1)).trans
        (f.2.2.2.trans hΩK)
  have hmem (f : continuousTests Phase Ω) := hcg _ (hPc f) (hPs f)
  refine ⟨{ toFun := fun f => Λ ((hmem f).1.toLp _)
            map_add' := fun f g => ?_
            map_smul' := fun a f => ?_ }, ‖Λ‖ * (c * |M|), by positivity, fun f => ?_,
    fun f => ⟨_, (hmem f).1.coeFn_toLp, rfl⟩⟩
  · rw [← map_add, ← MemLp.toLp_add]
    congr 2
    exact funext fun z => (congrArg _ (map_add (P z) _ _)).trans (smul_add _ _ _)
  · rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
    congr 2
    exact funext fun z => (congrArg _ (map_smul (P z) _ _)).trans (smul_comm _ _ _)
  · refine (Λ.le_opNorm _).trans ?_
    rw [Lp.norm_toLp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hmem f).2.trans ?_) (norm_nonneg Λ)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [← ENNReal.toReal_ofReal (abs_nonneg M), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (f.2.1.memLp_of_hasCompactSupport f.2.2.1).2.ne) ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) 4
    by_cases hz : z ∈ K
    · exact (P z).le_of_opNorm_le ((hM z hz).trans (le_abs_self M)) _
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hΩK (f.2.2.2 h))]
      simp

/-- A functional that annihilates the linearised equation of a holomorphic map and the changes of
its equation with the structure vanishes, if functionals on fields along the map do. -/
private theorem eq_zero_of_annihilators (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯) (hN : IsRetraction L N)
    (hX : IsMarking X) (hw : IsWeight X C w) (hu : IsBoundedMap L X C u)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hl : ∀ Ω : Set ℂ, IsOpen Ω → IsPreconnected Ω → z₀ ∈ Ω → Ω ⊆ {z | 0 < z.im} →
      ∀ l : continuousTests Phase Ω →ₗ[ℝ] ℝ, IsAnnihilator T.acs J W μ u l → l = 0)
    {Λ : Lp Vec 4 (area X w) →L[ℝ] ℝ}
    (hΛ : ∀ ξ, Λ (operator X w F (linearTerm N T.acs u) ξ) = 0)
    (hv : ∀ s : Parameters, ∀ g : Lp Vec 4 (area X w), g =ᵐ[area X w] (fun z => scale X z •
      variationVector T.acs J W (combine μ s) u z) → Λ g = 0) : Λ = 0 := by
  have hJ := h𝒯.contDiffOn_acs T hT
  have hJ2 : ∀ x : Phase, x.2 ≠ 0 → ∀ v, T.acs x (T.acs x v) = -v := h𝒯.apply_apply T hT
  obtain ⟨M, hM⟩ := hN.exists_norm_linearTerm_le h𝒯 C
  obtain ⟨hB, hBM⟩ := hM T hT X u hX hu
  have hBb := ScaledHalfPlane.isBoundedField_symbol (w := w) hX hB hBM
  -- the open half plane
  set H : Set ℂ := {z | 0 < z.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHX : H ⊆ upperHalf \ X := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl
  have hHn {z : ℂ} (hz : z ∈ H) : upperHalf ∈ 𝓝 z :=
    Filter.mem_of_superset (hHo.mem_nhds hz) fun y hy => (hHX hy).1
  have h0 : ∀ z ∈ H, (u z).2 ≠ 0 := fun z hz => hu.fibre_ne_zero z (hHX hz)
  have hus : ContDiffOn ℝ ∞ u H := hu.contDiffOn.mono hHX
  have hhol : IsHolomorphicOn T.acs u H := ⟨hus, fun z hz => by
    rw [← fderivWithin_of_mem_nhds (hHn hz)]
    exact hol z (hHX hz)⟩
  have hi : ∀ z ∈ H, (complexFrame T.acs (u z)).IsInvertible := fun z hz =>
    isInvertible_complexFrame h𝒯 hT (h0 z hz)
  have hP := contDiffOn_inverse_complexFrame hJ hHo hus h0 hi
  -- a functional on fields along the map near the support of a right-hand side
  refine ScaledHalfPlane.eq_zero_of_openTests hX hw fun f hf hfc hfs hfm => ?_
  obtain ⟨Ω, K, hΩ, hΩc, hfΩ, hΩK, hK, hKi⟩ := exists_convex_nhds (hfc.isCompact.insert z₀)
    (insert_subset hz₀ hfs)
  have hΩH : Ω ⊆ H := hΩK.trans hKi
  obtain ⟨l, c, hc, hlc, hlΛ⟩ := exists_functional hX hw Λ hΩ hΩK hK hKi (hP.continuousOn.mono hKi)
  have hl0 : l = 0 := by
    refine hl Ω hΩ hΩc.isPreconnected (hfΩ (mem_insert _ _)) hΩH l ⟨⟨c, hc, hlc⟩,
      fun ξ hξ hξc hξs f hf => ?_, fun t f hf => ?_⟩
    · let A (z : ℂ) : (ℂ →L[ℝ] Phase) × Phase →L[ℝ] Phase :=
        (ContinuousLinearMap.apply ℝ Phase (1 : ℂ) +
          (T.acs (u z)).comp (ContinuousLinearMap.apply ℝ Phase Complex.I)).coprod
            ((fderiv ℝ T.acs (u z)).flip (fderiv ℝ u z Complex.I))
      have hA : ContinuousOn A H := continuousOn_clm_apply.2 fun a => by
        have h1 := hJ.continuousOn.comp hus.continuousOn h0
        have h2 := (hJ.continuousOn_fderiv_of_isOpen isOpen_fibre_ne_zero
          (by simp)).comp hus.continuousOn h0
        have h3 := (hus.continuousOn_fderiv_of_isOpen hHo (by simp)).clm_apply
          (continuousOn_const (c := Complex.I))
        exact (continuousOn_const.add (h1.clm_apply continuousOn_const)).add
          ((h2.clm_apply continuousOn_const).clm_apply h3)
      refine ScaledHalfPlane.apply_eq_zero_of_smooth hΩ (hA.mono hΩH) (p := 4) (by norm_num) hlc
        (fun ξ hξ hξc hξs f hf => ?_) hξ hξc hξs (funext hf)
      obtain ⟨η, hη⟩ := exists_operator_eq_linearised (F := F) hN.contDiffOn hJ hJ2 hX hw hBb hhol
        h0 hi hξ hξc (hξs.trans hΩH)
      obtain ⟨g, hg, hlg⟩ := hlΛ f
      rw [hlg, ← hΛ η]
      refine congrArg Λ (Lp.ext ?_)
      filter_upwards [hg, hη] with z h1 h2
      rw [h1, h2, hf]
      rfl
    · obtain ⟨g, hg, hlg⟩ := hlΛ f
      rw [hlg]
      refine hv t g ?_
      filter_upwards [hg, ScaledHalfPlane.ae_pos_area X w] with y h1 hy
      rw [h1, hf y hy, variationVector, fderivWithin_of_mem_nhds (hHn hy)]
  -- its value at the field of the right-hand side
  have hfΩ' : tsupport f ⊆ Ω := (subset_insert _ _).trans hfΩ
  have hg₀ : (fun z => ((scale X z)⁻¹ • complexFrame T.acs (u z)) (f z)) ∈
      continuousTests Phase Ω := by
    have h1 : ContinuousOn (fun z => (scale X z)⁻¹ • complexFrame T.acs (u z)) Ω := fun z hz =>
      (((ScaledHalfPlane.contDiffAt_scale hX.1 (hHX (hΩH hz)).2).continuousAt.inv₀
        (ScaledHalfPlane.scale_pos hX.1 (hHX (hΩH hz)).2).ne').smul (ContinuousAt.comp (f := u)
          (contDiffAt_complexFrame hJ (h0 z (hΩH hz))).continuousAt
            (hus.continuousOn.continuousAt (hHo.mem_nhds (hΩH hz))))).continuousWithinAt
    have h2 : tsupport (fun z => ((scale X z)⁻¹ • complexFrame T.acs (u z)) (f z)) ⊆ tsupport f :=
      closure_minimal (Function.support_subset_iff'.2 fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport hz, map_zero]) (isClosed_tsupport f)
    exact ⟨continuous_apply_of_tsupport_subset hΩ h1 hf hfΩ', hfc.isCompact.of_isClosed_subset
      (isClosed_tsupport _) h2, h2.trans hfΩ'⟩
  obtain ⟨g, hg, hlg⟩ := hlΛ ⟨_, hg₀⟩
  rw [hl0, LinearMap.zero_apply] at hlg
  rw [hlg]
  refine congrArg Λ (Lp.ext ?_)
  filter_upwards [hfm.coeFn_toLp, hg, ScaledHalfPlane.ae_pos_area X w] with z h1 h2 hz
  rw [h1, h2, smul_apply, map_smul, smul_inv_smul₀ (ScaledHalfPlane.scale_pos hX.1 (hHX hz).2).ne',
    (hi z hz).inverse_apply_self]

/-- A subspace that contains the range of a Fredholm operator is everything, if only the zero
functional vanishes on it. -/
private theorem eq_top_of_isFredholm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {D : E →L[ℝ] G} (hD : D.IsFredholm)
    {M : Submodule ℝ G} (hM : ∀ x, D x ∈ M)
    (h : ∀ Λ : G →L[ℝ] ℝ, (∀ g ∈ M, Λ g = 0) → Λ = 0) : M = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hker⟩ := M.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
  have : IsClosed (D.range : Set G) := hD.isClosed_range
  have : FiniteDimensional ℝ (G ⧸ D.range) := hD.finite_coker
  have h1 : D.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    exact hker (hM x)
  refine hf (LinearMap.ext fun g => ?_)
  exact congrArg (fun Λ : G →L[ℝ] ℝ => Λ g) (h ((D.range.liftQ f h1).toContinuousLinearMap.comp
    D.range.mkQL) fun g hg => hker hg)

/-- **The variations fill the cokernel**: the linearised equation of a map that is holomorphic for
one of the structures of a family is onto together with the variations, if functionals on fields
along the map that annihilate both are zero. -/
theorem IsVariedFamily.exists_eq_operator_add (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hT : T ∈ 𝒯) (hN : IsRetraction L N) (hX : IsMarking X) (hw : IsWeight X C w)
    (hu : IsBoundedMap L X C u)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0)
    (hfred : (operator X w F (linearTerm N T.acs u)).IsFredholm) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hl : ∀ Ω : Set ℂ, IsOpen Ω → IsPreconnected Ω → z₀ ∈ Ω → Ω ⊆ {z | 0 < z.im} →
      ∀ l : continuousTests Phase Ω →ₗ[ℝ] ℝ,
        IsAnnihilator T.acs J (W + combine μ t₀) μ u l → l = 0) (g : Lp Vec 4 (area X w)) :
    ∃ (ξ : sections X w F) (s : Parameters),
      g =ᵐ[area X w] fun z => operator X w F (linearTerm N T.acs u) ξ z +
        scale X z • variationVector T.acs J (W + combine μ t₀) (combine μ s) u z := by
  set D := operator X w F (linearTerm N T.acs u)
  have hV0 (z : ℂ) : variationVector T.acs J (W + combine μ t₀) (combine μ 0) u z = 0 := by
    have h1 := IsVariationFamily.combine_smul (μ := μ) (x := u z) 0 0
    rw [zero_smul, zero_smul ℝ (combine μ 0 (u z))] at h1
    rw [variationVector, h1, zero_apply, map_zero, map_zero]
  have hD0 (ξ : sections X w F) : D ξ =ᵐ[area X w] fun z =>
      D ξ z + scale X z • variationVector T.acs J (W + combine μ t₀) (combine μ 0) u z := by
    simp only [hV0, smul_zero, add_zero]
    rfl
  let M : Submodule ℝ (Lp Vec 4 (area X w)) :=
    { carrier := {g | ∃ (ξ : sections X w F) (s : Parameters), g =ᵐ[area X w] fun z => D ξ z +
        scale X z • variationVector T.acs J (W + combine μ t₀) (combine μ s) u z}
      add_mem' := by
        rintro g g' ⟨ξ, s, hg⟩ ⟨ξ', s', hg'⟩
        refine ⟨ξ + ξ', s + s', ?_⟩
        rw [map_add]
        filter_upwards [hg, hg', ScaledHalfPlane.ae_mem_area X w, Lp.coeFn_add g g',
          Lp.coeFn_add (D ξ) (D ξ')] with z h1 h2 hz h3 h4
        rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2]
        simp only [variationVector, h.combine_add s s' (hu.fibre_ne_zero z hz), add_apply, map_add,
          smul_add]
        abel
      zero_mem' := ⟨0, 0, by simpa only [map_zero] using hD0 0⟩
      smul_mem' := by
        rintro c g ⟨ξ, s, hg⟩
        refine ⟨c • ξ, c • s, ?_⟩
        rw [map_smul]
        filter_upwards [hg, Lp.coeFn_smul c g, Lp.coeFn_smul c (D ξ)] with z h1 h2 h3
        rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1]
        simp only [variationVector, IsVariationFamily.combine_smul, smul_apply, map_smul, smul_add,
          smul_comm c] }
  have hM : M = ⊤ := eq_top_of_isFredholm hfred (fun ξ => ⟨ξ, 0, hD0 ξ⟩) fun Λ hΛ =>
    eq_zero_of_annihilators h𝒯 hT hN hX hw hu hol hz₀ hl (fun ξ => hΛ _ ⟨ξ, 0, hD0 ξ⟩)
      fun s g hg => hΛ g ⟨0, s, by
        rw [map_zero]
        filter_upwards [hg, Lp.coeFn_zero Vec 4 (area X w)] with z h1 h2
        rw [h1, h2, Pi.zero_apply, zero_add]⟩
  exact hM.ge Submodule.mem_top

end KnotContact

end
