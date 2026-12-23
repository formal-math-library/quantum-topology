/-
Banach spaces for the closed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSections
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ContinuousEvaluation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Inclusion
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Nested

/-!
# Banach spaces for the closed disc

The sections of class `W^{1,4}` that may grow slowly at infinity, and forms in `L⁴`, are spaces in
which the Cauchy-Riemann operators on the closed disc are Fredholm operators of index three.  A
solution for a smooth form is constant at infinity up to a section that decays, since the operators
on the decaying sections together with the constants have the same index; so it is smooth there.

## Main definitions

* `KnotContact.ClosedDomain`, `KnotContact.ClosedCodomain`: the spaces.
* `KnotContact.closedRealisation`: the inclusions of smooth sections and forms.
* `KnotContact.closedOperator`, `KnotContact.closedValue`: the operators and the values of sections.

## Main results

* `KnotContact.realises_closed`, `KnotContact.isFredholm_closedOperator`: the operators.
* `KnotContact.norm_closedOperator_sub_le`: they depend continuously on the term of order zero.
-/

open Bornology Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (endWeight isWeight_endWeight)
open ScaledHalfPlane (IsMarking IsWeight area jet scale realBoundary)
open FloerAnalysis.Orientation (Realisation)

/-- The marked point of the closed disc. -/
def closedMark : Finset ℂ :=
  {-Complex.I}

theorem isMarking_closedMark : IsMarking closedMark :=
  ScaledHalfPlane.isMarking_singleton (by simp)

theorem sdiff_closedMark : upperHalf \ closedMark = upperHalf := by
  refine sdiff_eq_left.2 (disjoint_left.2 fun z hz h => ?_)
  rw [closedMark, Finset.coe_singleton, mem_singleton_iff] at h
  subst h
  norm_num [upperHalf] at hz

theorem scale_closedMark (z : ℂ) : scale closedMark z = ‖z + Complex.I‖ := by
  simp [scale, ScaledHalfPlane.density, closedMark]

theorem sq_scale_closedMark {z : ℂ} (hz : z ∈ upperHalf) :
    1 + ‖z‖ ^ 2 ≤ scale closedMark z ^ 2 ∧ scale closedMark z ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
  have h : (0 : ℝ) ≤ z.im := hz
  rw [scale_closedMark, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
  constructor <;> nlinarith [sq_nonneg (z.im - 1), sq_nonneg z.re]

/-- The index of a constant end in three variables. -/
theorem endIndex_const_vec {c : ℝ} (hc : ∀ n : ℤ, c ≠ n) :
    ScaledHalfPlane.IsInvertibleEnd (fun _ => c • .id ℝ Vec) ∧
      ScaledHalfPlane.endIndex (fun _ => c • .id ℝ Vec) = 3 * (⌊c⌋ + 1) := by
  have h1 := ScaledHalfPlane.isInvertibleEnd_const hc
  have h2 := ScaledHalfPlane.endIndex_consTerm hc h1
  rw [← const_eq_consTerm 1, ScaledHalfPlane.endIndex_const hc] at h2
  have h3 := ScaledHalfPlane.endIndex_consTerm hc h2.1
  rw [← const_eq_consTerm 2, h2.2] at h3
  exact ⟨h3.1, h3.2.trans (by ring)⟩

/-- A term of order zero over the closed disc vanishes at infinity. -/
theorem hasTop_of_mem_closedPotentials {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials) :
    ScaledHalfPlane.HasTop B fun _ => 0 := by
  obtain ⟨hs, b, hb, hbB⟩ := hB
  obtain ⟨C, hC⟩ := exists_norm_le_of_form hs.continuousOn hb.continuousOn hbB
  intro ε hε
  refine ⟨max 1 (C / ε), fun z hz h => ?_⟩
  have h1 : 0 < ‖z‖ := one_pos.trans_le ((le_max_left _ _).trans h)
  have h2 := hC z hz
  have h3 := (div_le_iff₀ hε).1 ((le_max_right _ _).trans h)
  rw [sub_zero, norm_smul, RCLike.norm_conj]
  refine le_of_mul_le_mul_left ?_ h1
  nlinarith [norm_nonneg (B z)]

variable {B : ℂ → Vec →L[ℝ] Vec}

/-- **The operators on the closed disc** are Fredholm, of index three on the sections that may grow
at infinity and of index zero on those that decay there. -/
theorem isFredholm_index_closed (hB : B ∈ closedPotentials) {δ : ℝ} (hδ : ∀ n : ℤ, δ ≠ n) :
    (ScaledHalfPlane.operator closedMark (endWeight closedMark δ 0) (realBoundary 3) B).IsFredholm ∧
      (ScaledHalfPlane.operator closedMark (endWeight closedMark δ 0) (realBoundary 3)
        B).toLinearMap.index = 3 * (⌊δ⌋ + 1) := by
  have hX (a : ℂ) (ha : a ∈ closedMark) : a.im ≠ 0 := by
    rw [closedMark, Finset.mem_singleton] at ha
    simp [ha]
  have h := isFredholm_index_endWeight isMarking_closedMark (B := B) (T := fun _ _ => 0)
    (T' := fun _ => 0) (δ := δ) (δ' := 0) (by rw [sdiff_closedMark]; exact hB.1.continuousOn)
    (fun a ha h => absurd h (hX a ha)) (hasTop_of_mem_closedPotentials hB)
    (by simpa using (endIndex_const_vec hδ).1)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Finset.filter_false_of_mem hX, Finset.sum_empty, sub_zero]
  simpa using (endIndex_const_vec hδ).2

/-- The operators on the closed disc are bounded. -/
theorem isBoundedField_closed (hB : B ∈ closedPotentials) (w : ℂ → ℝ) :
    FloerAnalysis.GLUA.IsBoundedField (area closedMark w)
      (ScaledHalfPlane.symbol closedMark B) := by
  obtain ⟨hs, b, hb, hbB⟩ := hB
  obtain ⟨C, hC⟩ := exists_norm_le_of_form hs.continuousOn hb.continuousOn hbB
  refine ScaledHalfPlane.isBoundedField_symbol isMarking_closedMark
    (by rw [sdiff_closedMark]; exact hs.continuousOn) (C := 2 * C) fun z hz => ?_
  rw [sdiff_closedMark] at hz
  obtain ⟨h1, h2⟩ := sq_scale_closedMark hz
  have h3 : 0 ≤ scale closedMark z := by
    rw [scale_closedMark]
    exact norm_nonneg _
  have h4 : scale closedMark z ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖]
  nlinarith [hC z hz, norm_nonneg (B z)]

/-- The derivative of a section over the closed disc decays at infinity with the square of the
distance. -/
theorem exists_norm_fderivWithin_le {ξ : ℂ → Vec} (hξ : ξ ∈ closedSections) :
    ∃ C : ℝ, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖fderivWithin ℝ ξ upperHalf z‖ ≤ C := by
  obtain ⟨-, hs, -, g, hg, -, hgξ⟩ := hξ
  have h1 {f : ℂ → Vec} (hf : ContDiffOn ℝ ∞ f upperHalf) :
      ContinuousOn (fun z => (1 + ‖z‖ ^ 2) * ‖fderivWithin ℝ f upperHalf z‖) upperHalf :=
    (by fun_prop : Continuous fun z : ℂ => 1 + ‖z‖ ^ 2).continuousOn.mul
      (hf.continuousOn_fderivWithin ScaledHalfPlane.uniqueDiffOn_upperHalf (by simp)).norm
  obtain ⟨C, hC⟩ := exists_norm_le_of_closed (h1 hs) (h1 hg) fun z hz h0 => by
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 h0
    have h3 : ‖fderivWithin ℝ ξ upperHalf (invert z)‖ ≤
        ‖fderivWithin ℝ g upperHalf z‖ * ‖z‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h4 := fderivWithin_comp_invert hz h0
        ((hs _ (invert_mem_upperHalf hz)).differentiableWithinAt (by simp)) (z ^ 2 * v)
      rw [inv_mul_cancel_left₀ (pow_ne_zero 2 h0), ← fderivWithin_congr_of_ne hgξ hz h0] at h4
      rw [← h4, mul_assoc, ← norm_pow, ← norm_mul]
      exact ContinuousLinearMap.le_opNorm _ _
    rw [norm_invert, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (1 + ‖z‖⁻¹ ^ 2) * (‖fderivWithin ℝ g upperHalf z‖ * ‖z‖ ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  exact ⟨C, fun z hz => (le_abs_self _).trans (hC z hz)⟩

/-- Continuous maps of the half plane that decay at infinity faster than the weight grows. -/
theorem memLp_closed {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} (hg : ContinuousOn g upperHalf)
    {δ ε C : ℝ} (hε : -δ < ε) (hC : ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖ ^ (-ε)) :
    MemLp g 4 (area closedMark (endWeight closedMark δ 0)) := by
  refine Gluing.memLp_endWeight isMarking_closedMark (by rwa [sdiff_closedMark]) (fun a ha => ?_)
    ⟨ε, by linarith, .of_bound C ?_⟩
  · rw [closedMark, Finset.mem_singleton] at ha
    simpa using congrArg Complex.im ha
  · filter_upwards [mem_inf_of_left ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1),
      mem_inf_of_right (mem_principal_self _)] with z h1 h2
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC z h2 h1

/-- The scaled jet of a section over the closed disc is bounded. -/
theorem exists_norm_jet_le {ξ : ℂ → Vec} (hξ : ξ ∈ closedSections) :
    ∃ C : ℝ, ∀ z ∈ upperHalf, ‖jet closedMark ξ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_fderivWithin_le hξ
  obtain ⟨-, hs, -, g, hg, -, hgξ⟩ := hξ
  obtain ⟨C', hC'⟩ := exists_norm_le_of_closed hs.continuousOn hg.continuousOn fun z hz h0 =>
    (congrArg norm (hgξ z hz h0)).ge
  refine ⟨max C' (2 * C), fun z hz => ?_⟩
  have h1 (b : ℂ) (hb : ‖b‖ = 1) :
      ‖scale closedMark z • fderivWithin ℝ ξ upperHalf z b‖ ≤ 2 * C := by
    obtain ⟨h2, h3⟩ := sq_scale_closedMark hz
    have h4 : 0 ≤ scale closedMark z := by
      rw [scale_closedMark]
      exact norm_nonneg _
    have h5 : ‖fderivWithin ℝ ξ upperHalf z b‖ ≤ ‖fderivWithin ℝ ξ upperHalf z‖ :=
      ContinuousLinearMap.unit_le_opNorm _ _ hb.le
    have h6 : scale closedMark z ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖]
    rw [norm_smul, Real.norm_of_nonneg h4]
    calc _ ≤ 2 * (1 + ‖z‖ ^ 2) * ‖fderivWithin ℝ ξ upperHalf z‖ := by gcongr
      _ ≤ _ := by linarith [hC z hz]
  exact max_le ((hC' z hz).trans (le_max_left _ _)) ((max_le (h1 1 (by simp))
    (h1 Complex.I (by simp))).trans (le_max_right _ _))

/-- The sections of class `W^{1,4}` that may grow slowly at infinity. -/
abbrev ClosedDomain : Type :=
  ScaledHalfPlane.sections closedMark (endWeight closedMark (1 / 4) 0) (realBoundary 3)

/-- The right-hand sides. -/
abbrev ClosedCodomain : Type :=
  Lp Vec 4 (area closedMark (endWeight closedMark (1 / 4) 0))

/-- Sections over the closed disc. -/
theorem exists_closedDomain (ξ : closedSectionSpace) : ∃ ζ : ClosedDomain,
    ζ.1 =ᵐ[area closedMark (endWeight closedMark (1 / 4) 0)] jet closedMark ξ := by
  obtain ⟨C, hC⟩ := exists_norm_jet_le ξ.2
  have hs : ContDiffOn ℝ ∞ ξ.1 (upperHalf \ closedMark) := by
    rw [sdiff_closedMark]
    exact ξ.2.2.1
  refine ScaledHalfPlane.exists_section isMarking_closedMark hs (fun s _ i => ξ.2.2.2.1 s i)
    (memLp_closed (ε := 0) (C := C) ?_ (by norm_num) fun z hz _ => by simpa using hC z hz)
  rw [← sdiff_closedMark]
  exact ScaledHalfPlane.continuousOn_jet isMarking_closedMark hs

/-- Forms over the closed disc decay at infinity. -/
theorem memLp_form {f : ℂ → Vec} (hf : f ∈ closedTargets) {δ : ℝ} (hδ : -1 < δ) :
    MemLp (fun z => scale closedMark z • f z) 4 (area closedMark (endWeight closedMark δ 0)) := by
  obtain ⟨-, hs, g, hg, hgf⟩ := hf
  obtain ⟨C, hC⟩ := exists_norm_le_of_form hs.continuousOn hg.continuousOn hgf
  refine memLp_closed (ε := 1) (C := 2 * C) ?_ (by linarith) fun z hz h => ?_
  · have h1 := ScaledHalfPlane.continuousOn_scale isMarking_closedMark
    rw [sdiff_closedMark] at h1
    exact h1.smul hs.continuousOn
  · have h1 : scale closedMark z ≤ 2 * ‖z‖ := by
      rw [scale_closedMark]
      exact (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
    have h2 : 0 ≤ scale closedMark z := by
      rw [scale_closedMark]
      exact norm_nonneg _
    rw [norm_smul, Real.norm_of_nonneg h2, Real.rpow_neg_one, ← div_eq_mul_inv,
      le_div_iff₀ (one_pos.trans_le h)]
    calc _ ≤ 2 * ‖z‖ * ‖f z‖ * ‖z‖ := by gcongr
      _ ≤ _ := by nlinarith [hC z hz, norm_nonneg (f z)]

/-- The inclusion of the sections over the closed disc. -/
def closedEmb : closedSectionSpace →ₗ[ℝ] ClosedDomain where
  toFun ξ := (exists_closedDomain ξ).choose
  map_add' ξ η := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [(exists_closedDomain (ξ + η)).choose_spec, (exists_closedDomain ξ).choose_spec,
      (exists_closedDomain η).choose_spec, ScaledHalfPlane.ae_mem_area _ _,
      Lp.coeFn_add (exists_closedDomain ξ).choose.1 (exists_closedDomain η).choose.1]
      with z h1 h2 h3 h4 h5
    exact (h1.trans (ScaledHalfPlane.jet_add ξ.2.2.1 η.2.2.1 h4.1)).trans
      ((congrArg₂ (· + ·) h2 h3).symm.trans h5.symm)
  map_smul' c ξ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [(exists_closedDomain (c • ξ)).choose_spec, (exists_closedDomain ξ).choose_spec,
      ScaledHalfPlane.ae_mem_area _ _, Lp.coeFn_smul c (exists_closedDomain ξ).choose.1]
      with z h1 h2 h3 h4
    exact (h1.trans (ScaledHalfPlane.jet_smul ξ.2.2.1 c h3.1)).trans
      ((congrArg (c • ·) h2).symm.trans h4.symm)

theorem closedEmb_ae_eq (ξ : closedSectionSpace) :
    (closedEmb ξ).1 =ᵐ[area closedMark (endWeight closedMark (1 / 4) 0)] jet closedMark ξ :=
  (exists_closedDomain ξ).choose_spec

/-- The inclusion of the forms over the closed disc. -/
def closedTgt {δ : ℝ} (hδ : -1 < δ) :
    closedTargetSpace →ₗ[ℝ] Lp Vec 4 (area closedMark (endWeight closedMark δ 0)) where
  toFun f := (memLp_form f.2 hδ).toLp
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun z => smul_add _ _ _)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun z => smul_comm (scale closedMark z) c (f.1 z))

theorem closedTgt_ae_eq {δ : ℝ} (hδ : -1 < δ) (f : closedTargetSpace) :
    closedTgt hδ f =ᵐ[area closedMark (endWeight closedMark δ 0)]
      fun z => scale closedMark z • f.1 z :=
  MemLp.coeFn_toLp (memLp_form f.2 hδ)

/-- Almost everywhere for the weights and for the area of the plane. -/
theorem ae_closed_iff {δ : ℝ} {p : ℂ → Prop} :
    (∀ᵐ z ∂area closedMark (endWeight closedMark δ 0), p z) ↔
      ∀ᵐ z ∂volume.restrict upperHalf, p z := by
  obtain ⟨C, hC⟩ := isWeight_endWeight isMarking_closedMark δ 0
  exact ScaledHalfPlane.ae_area_iff isMarking_closedMark hC

/-- The operators of the spaces are the Cauchy-Riemann operators. -/
theorem operator_ae_eq (hB : B ∈ closedPotentials) {δ : ℝ}
    {ζ : ScaledHalfPlane.sections closedMark (endWeight closedMark δ 0) (realBoundary 3)}
    {ξ : ℂ → Vec}
    (h : ζ.1 =ᵐ[volume.restrict upperHalf] jet closedMark ξ) :
    ScaledHalfPlane.operator closedMark (endWeight closedMark δ 0) (realBoundary 3) B ζ
      =ᵐ[volume.restrict upperHalf]
        fun z => scale closedMark z • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z := by
  filter_upwards [h,
    ae_closed_iff.1 (ScaledHalfPlane.coeFn_operator (isBoundedField_closed hB _) ζ),
    ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf] with z h1 h2 h3
  rw [h2, h1, ScaledHalfPlane.symbol_apply, dbarOperator_apply _ _ h3, add_comm, smul_add, smul_add,
    smul_comm _ Complex.I]
  rfl

/-- The constant real sections. -/
def constSection : (Fin 3 → ℝ) →ₗ[ℝ] closedSectionSpace where
  toFun a := ⟨upperHalf.indicator fun _ i => (a i : ℂ), fun z hz => indicator_of_notMem hz _,
    contDiffOn_const.congr fun z hz => indicator_of_mem hz _, fun s i => by
      have hs : (s : ℂ) ∈ upperHalf := le_of_eq (Complex.ofReal_im s).symm
      rw [indicator_of_mem hs]
      exact Complex.ofReal_im _, fun _ i => a i, contDiffOn_const, fun i => Complex.ofReal_im _,
    fun z hz _ => by rw [indicator_of_mem (invert_mem_upperHalf hz)]⟩
  map_add' a b := Subtype.ext (funext fun z => by
    by_cases hz : z ∈ upperHalf
    · ext i
      simp [hz]
    · simp [hz])
  map_smul' c a := Subtype.ext (funext fun z => by
    by_cases hz : z ∈ upperHalf
    · ext i
      simp [hz]
    · simp [hz])

/-- Sections for the larger weight tend to zero at infinity. -/
theorem exists_tendsto_zero
    (ζ : ScaledHalfPlane.sections closedMark (endWeight closedMark (-1 / 4) 0) (realBoundary 3)) :
    ∃ u : ℂ → Vec, ContinuousOn u upperHalf ∧
      (fun z => (ζ.1 z).1) =ᵐ[volume.restrict upperHalf] u ∧
      Tendsto u (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  obtain ⟨C, hC⟩ := isWeight_endWeight isMarking_closedMark (-1 / 4) 0
  obtain ⟨K, -, hK⟩ := ScaledHalfPlane.exists_representative 3 closedMark.card C
  obtain ⟨u, hu, -, hζ, hKu, -⟩ := hK closedMark _ isMarking_closedMark le_rfl hC _ ζ
  rw [sdiff_closedMark] at hu hKu
  refine ⟨u, hu, ae_closed_iff.1 hζ, ?_⟩
  have h1 : Tendsto (fun z : ℂ => K * ‖ζ‖ * ‖z‖ ^ (-(1 / 4) : ℝ)) (cobounded ℂ ⊓ 𝓟 upperHalf)
      (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul (K * ‖ζ‖)
    rw [mul_zero] at h2
    exact h2.mono_left inf_le_left
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [mem_inf_of_left ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1),
    mem_inf_of_right (mem_principal_self _)] with z h2 h3
  have h4 : 0 < ‖z‖ := one_pos.trans_le h2
  have h5 : ‖z‖ ≤ scale closedMark z := by
    refine le_of_sq_le_sq ((le_add_of_nonneg_left zero_le_one).trans (sq_scale_closedMark h3).1) ?_
    rw [scale_closedMark]
    exact norm_nonneg _
  have h6 := hKu z h3
  have h7 : ‖z‖ ^ (1 / 4 : ℝ) ≤ endWeight closedMark (-1 / 4) 0 z := by
    rw [endWeight, Real.rpow_zero, mul_one, show (-(-1 / 4) : ℝ) = 1 / 4 by norm_num]
    exact Real.rpow_le_rpow h4.le h5 (by norm_num)
  rw [Real.rpow_neg h4.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h4 _), mul_comm]
  exact (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)).trans h6

/-- **Limits at infinity.**  A section that may grow at infinity has a limit there, if it solves the
equation for a form over the closed disc. -/
theorem exists_limit (hB : B ∈ closedPotentials) (f : closedTargetSpace) {ζ : ClosedDomain}
    (h : ScaledHalfPlane.operator closedMark (endWeight closedMark (1 / 4) 0) (realBoundary 3) B ζ =
      closedTgt (by norm_num) f) {v : ℂ → Vec} (hv : ContinuousOn v upperHalf)
    (hζ : (fun z => (ζ.1 z).1) =ᵐ[volume.restrict upperHalf] v) :
    ∃ a, Tendsto v (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 a) := by
  obtain ⟨c, hw⟩ := isWeight_endWeight isMarking_closedMark (-1 / 4) 0
  obtain ⟨c', hw'⟩ := isWeight_endWeight isMarking_closedMark (1 / 4) 0
  have hs {z : ℂ} (hz : z ∈ upperHalf) : 1 ≤ scale closedMark z := by
    have h0 : 0 ≤ scale closedMark z := by
      rw [scale_closedMark]
      exact norm_nonneg _
    nlinarith [(sq_scale_closedMark hz).1, sq_nonneg ‖z‖]
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := ScaledHalfPlane.exists_inclusion isMarking_closedMark
    isMarking_closedMark hw hw' le_rfl (fun z hz => by
      rw [Finset.union_self, sdiff_closedMark] at hz
      refine ⟨?_, (one_mul _).ge, (one_mul _).ge⟩
      rw [endWeight, endWeight, one_mul]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hs hz) (by norm_num))
        (Real.rpow_nonneg (by positivity) _)) (realBoundary 3)
  have hone {x : Vec} {z : ℂ} (hz : z ∈ upperHalf) :
      (scale closedMark z / scale closedMark z) • x = x := by
    rw [div_self (one_pos.trans_le (hs hz)).ne', one_smul]
  -- the operator with the constants as unknowns
  have hδ : (-1 : ℝ) < -1 / 4 := by norm_num
  have hδ' : (-1 : ℝ) < 1 / 4 := by norm_num
  let L : (Fin 3 → ℝ) →ₗ[ℝ] closedTargetSpace :=
    { toFun := fun a => ⟨dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (constSection a),
        dbarOperator_mem_closedTargets hB (constSection a).2⟩
      map_add' := fun a b => Subtype.ext (by
        rw [map_add]
        exact dbarOperator_add (puncturedHalf_elim0 ▸ (constSection a).2.2.1)
          (puncturedHalf_elim0 ▸ (constSection b).2.2.1))
      map_smul' := fun r a => Subtype.ext (by
        rw [map_smul]
        exact dbarOperator_smul (puncturedHalf_elim0 ▸ (constSection a).2.2.1) r) }
  let κ : (Fin 3 → ℝ) →L[ℝ] ClosedDomain :=
    LinearMap.toContinuousLinearMap (closedEmb ∘ₗ constSection)
  let Ψ : (Fin 3 → ℝ) →L[ℝ] Lp Vec 4 (area closedMark (endWeight closedMark (-1 / 4) 0)) :=
    LinearMap.toContinuousLinearMap (closedTgt hδ ∘ₗ L)
  have hjt (f : closedTargetSpace) : j (closedTgt hδ f) = closedTgt hδ' f := by
    refine Lp.ext (ae_closed_iff.2 ?_)
    filter_upwards [hj' (closedTgt hδ f), ae_closed_iff.1 (closedTgt_ae_eq hδ' f),
      ae_closed_iff.1 (closedTgt_ae_eq hδ f),
      ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf] with z h1 h2 h3 h4
    rw [h1, h2, hone h4, h3]
  have hκ (a : Fin 3 → ℝ) : (fun z => ((κ a).1 z).1) =ᵐ[volume.restrict upperHalf]
      fun _ i => (a i : ℂ) := by
    filter_upwards [ae_closed_iff.1 (closedEmb_ae_eq (constSection a)),
      ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf] with z h1 h2
    exact (congrArg Prod.fst h1).trans (indicator_of_mem h2 fun _ i => (a i : ℂ))
  have hn {r : ℝ} (h : |r| = 1 / 4) (n : ℤ) : r ≠ n := by
    rintro rfl
    have h1 : |n| < 1 := by exact_mod_cast h.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    rw [Int.abs_lt_one_iff.1 h1] at h
    norm_num at h
  obtain ⟨hF, hFi⟩ := isFredholm_index_closed hB (δ := -1 / 4) (hn (by norm_num [abs_of_neg]))
  obtain ⟨hF', hFi'⟩ := isFredholm_index_closed hB (δ := 1 / 4) (hn (by norm_num [abs_of_pos]))
  let A := ScaledHalfPlane.operator closedMark (endWeight closedMark (-1 / 4) 0) (realBoundary 3) B
  obtain ⟨hG, hGi⟩ := ScaledHalfPlane.isFredholm_coprod (A := A) hF Ψ
  -- the values of a sum
  have hval (ζ₀ : _) (a : Fin 3 → ℝ) {u : ℂ → Vec} (hu : (fun z => (ζ₀.1 z).1)
      =ᵐ[volume.restrict upperHalf] u) : (fun z => (((i.coprod κ) (ζ₀, a)).1 z).1)
      =ᵐ[volume.restrict upperHalf] fun z => u z + fun i => (a i : ℂ) := by
    filter_upwards [hu, hκ a, hi' ζ₀, ae_closed_iff.1 (Lp.coeFn_add (i ζ₀).1 (κ a).1)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2]
    have h5 := congrArg Prod.fst h4
    rw [Pi.add_apply, Prod.fst_add, h3] at h5
    exact h5
  have hlim {ζ₀ : _} {u : ℂ → Vec} (hu : ContinuousOn u upperHalf)
      (hζu : (fun z => (ζ₀.1 z).1) =ᵐ[volume.restrict upperHalf] u)
      (hu0 : Tendsto u (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) {a : Fin 3 → ℝ} {v : ℂ → Vec}
      (hv : ContinuousOn v upperHalf) (hζ : (fun z => (((i.coprod κ) (ζ₀, a)).1 z).1)
        =ᵐ[volume.restrict upperHalf] v) :
      Tendsto v (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 fun i => (a i : ℂ)) := by
    have h1 : EqOn v (fun z => u z + fun i => (a i : ℂ)) (upperHalf \ closedMark) :=
      ScaledHalfPlane.eqOn_of_ae_eq isMarking_closedMark hw' (by rwa [sdiff_closedMark])
        (by rw [sdiff_closedMark]; exact hu.add continuousOn_const)
        (ae_closed_iff.2 (hζ.symm.trans (hval ζ₀ a hζu)))
    rw [sdiff_closedMark] at h1
    have h2 := hu0.add_const fun i => (a i : ℂ)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using (h1 hz).symm
  have hind : (A.coprod Ψ).toLinearMap.index = 3 * (⌊(1 / 4 : ℝ)⌋ + 1) := hGi.trans (by
    rw [hFi, show ⌊(-1 / 4 : ℝ)⌋ = -1 by norm_num [Int.floor_eq_iff],
      show ⌊(1 / 4 : ℝ)⌋ = 0 by norm_num [Int.floor_eq_iff], Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
    norm_num)
  have hinj : Function.Injective (i.coprod κ) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨ζ₀, a⟩ h0
    obtain ⟨u, hu, hζu, hu0⟩ := exists_tendsto_zero ζ₀
    have h1 := hlim hu hζu hu0 (a := a) (v := 0) continuousOn_const (by
      rw [h0]
      filter_upwards [ae_closed_iff.1 (Lp.coeFn_zero (Vec × Vec × Vec) 4
        (area closedMark (endWeight closedMark (1 / 4) 0)))] with z hz using congrArg Prod.fst hz)
    have h2 : (cobounded ℂ ⊓ 𝓟 upperHalf).NeBot := by
      refine Tendsto.neBot (f := fun t : ℝ => (t : ℂ)) (x := atTop) (tendsto_inf.2
        ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 (.of_forall fun t =>
          le_of_eq (Complex.ofReal_im t).symm)⟩)
      simpa only [Complex.norm_real] using tendsto_norm_atTop_atTop
    have h3 : a = 0 := funext fun i => Complex.ofReal_eq_zero.1
      (congrFun (tendsto_nhds_unique h1 tendsto_const_nhds) i)
    subst h3
    rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero] at h0
    exact Prod.ext (hi (h0.trans (map_zero i).symm)) rfl
  have hcomm (x : _ × (Fin 3 → ℝ)) : ScaledHalfPlane.operator closedMark
      (endWeight closedMark (1 / 4) 0) (realBoundary 3) B (i.coprod κ x) =
        j (A.coprod Ψ x) := by
    obtain ⟨ζ₀, a⟩ := x
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply, map_add, map_add,
      hij B (isBoundedField_closed hB _) (isBoundedField_closed hB _)]
    refine congrArg (_ + ·) ((Lp.ext (ae_closed_iff.2 ?_)).trans (hjt (L a)).symm)
    have h1 : closedTgt hδ' (L a) =ᵐ[volume.restrict upperHalf] _ :=
      ae_closed_iff.1 (closedTgt_ae_eq hδ' (L a))
    exact (operator_ae_eq hB (ae_closed_iff.1 (closedEmb_ae_eq (constSection a)))).trans h1.symm
  obtain ⟨⟨ζ₀, a⟩, rfl, -⟩ := ScaledHalfPlane.exists_eq_of_nested hG hF' (hind.trans hFi'.symm)
    hinj hj hcomm (x' := ζ) (y := closedTgt hδ f) (h.trans (hjt f).symm)
  obtain ⟨u, hu, hζu, hu0⟩ := exists_tendsto_zero ζ₀
  exact ⟨_, hlim hu hζu hu0 hv hζ⟩

/-- The operator on the sections that may grow slowly at infinity. -/
def closedOperator (B : ℂ → Vec →L[ℝ] Vec) : ClosedDomain →L[ℝ] ClosedCodomain :=
  ScaledHalfPlane.operator closedMark (endWeight closedMark (1 / 4) 0) (realBoundary 3) B

/-- **Regularity.**  Solutions of the equation for forms over the closed disc are sections over
it. -/
theorem exists_closedEmb_eq (hB : B ∈ closedPotentials) (f : closedTargetSpace) {ζ : ClosedDomain}
    (h : closedOperator B ζ = closedTgt (by norm_num) f) : ∃ ξ, closedEmb ξ = ζ := by
  obtain ⟨C, hC⟩ := isWeight_endWeight isMarking_closedMark (1 / 4) 0
  obtain ⟨v, hv, hr, hζ, he⟩ := ScaledHalfPlane.exists_smooth_representative isMarking_closedMark hC
    (B := B) (f := f.1) (ξ := ζ) (by rw [sdiff_closedMark]; exact hB.1) (isBoundedField_closed hB _)
    (by rw [sdiff_closedMark]; exact f.2.2.1) (by
      refine EventuallyEq.trans ?_ (closedTgt_ae_eq (δ := 1 / 4) (by norm_num) f)
      rw [← h]
      rfl)
  rw [sdiff_closedMark] at hv he
  obtain ⟨a, ha⟩ := exists_limit hB f h hv.continuousOn (by
    filter_upwards [ae_closed_iff.1 hζ] with z hz using congrArg Prod.fst hz)
  have hi : ∀ z ∈ upperHalf, upperHalf.indicator v z = v z := fun z hz => indicator_of_mem hz v
  have hd {z : ℂ} (hz : z ∈ upperHalf) :
      fderivWithin ℝ (upperHalf.indicator v) upperHalf z = fderivWithin ℝ v upperHalf z :=
    fderivWithin_congr hi (hi z hz)
  let ξ : closedSectionSpace := ⟨upperHalf.indicator v, mem_closedSections_of_tendsto hB f.2
    (fun z hz => indicator_of_notMem hz v) (hv.congr hi) (fun s i => by
      have hs : (s : ℂ) ∈ upperHalf := le_of_eq (Complex.ofReal_im s).symm
      rw [hi _ hs]
      refine hr s ?_ i
      rw [← sdiff_closedMark] at hs
      exact hs.2)
    (funext fun z => by
      by_cases hz : z ∈ upperHalf
      · rw [dbarOperator_apply _ _ hz, hd hz, hi z hz, he z hz]
      · rw [f.2.1 z hz]
        exact if_neg (by rwa [puncturedHalf_elim0])) (a := a) (ha.congr' (by
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using (hi z hz).symm))⟩
  refine ⟨ξ, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [closedEmb_ae_eq ξ, hζ, ScaledHalfPlane.ae_mem_area _ _] with z h1 h2 h3
  rw [h1, h2, jet, jet, hd h3.1, show ξ.1 z = v z from hi z h3.1]

/-- The values of sections. -/
theorem exists_closedValue : ∃ E : ℂ → ClosedDomain →L[ℝ] Vec, ContinuousOn E upperHalf ∧
    ∀ z ∈ upperHalf, ∀ ξ : closedSectionSpace, E z (closedEmb ξ) = ξ.1 z := by
  obtain ⟨C, hC⟩ := isWeight_endWeight isMarking_closedMark (1 / 4) 0
  obtain ⟨_, -, hK⟩ := ScaledHalfPlane.exists_continuous_evaluation 3 closedMark.card C
  obtain ⟨E, hE, -, h⟩ := hK closedMark _ isMarking_closedMark le_rfl hC (realBoundary 3)
  rw [sdiff_closedMark] at hE h
  refine ⟨E, hE, fun z hz ξ => (h (closedEmb ξ)).2 ξ.1 ξ.2.2.1.continuousOn ?_ z hz⟩
  filter_upwards [closedEmb_ae_eq ξ] with z hz using congrArg Prod.fst hz

/-- The value of sections at a point. -/
def closedValue : ℂ → ClosedDomain →L[ℝ] Vec :=
  exists_closedValue.choose

theorem continuousOn_closedValue : ContinuousOn closedValue upperHalf :=
  exists_closedValue.choose_spec.1

theorem closedValue_closedEmb {z : ℂ} (hz : z ∈ upperHalf) (ξ : closedSectionSpace) :
    closedValue z (closedEmb ξ) = ξ.1 z :=
  exists_closedValue.choose_spec.2 z hz ξ

/-- A section is known by its values. -/
theorem ext_closedSection {ξ η : closedSectionSpace} (h : ∀ z ∈ upperHalf, ξ.1 z = η.1 z) : ξ = η :=
  Subtype.ext (funext fun z => by
    by_cases hz : z ∈ upperHalf
    · exact h z hz
    · rw [ξ.2.1 z hz, η.2.1 z hz])

/-- Forms that vanish far out are dense. -/
theorem exists_norm_closedTgt_sub_lt {δ : ℝ} (hδ : -1 < δ)
    (y : Lp Vec 4 (area closedMark (endWeight closedMark δ 0))) {η : ℝ} (hη : 0 < η) :
    ∃ f : closedTargetSpace, (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → f.1 z = 0) ∧
      ‖closedTgt hδ f - y‖ < η := by
  obtain ⟨C, hC⟩ := isWeight_endWeight isMarking_closedMark δ 0
  obtain ⟨x, ⟨g, ⟨hg, K, hK, hKc, hKg⟩, hx⟩, hy⟩ := Metric.mem_closure_iff.1
    (ScaledHalfPlane.dense_openTests isMarking_closedMark hC (E := Vec) y) η hη
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  have hfar : ∀ z ∈ upperHalf, R + 1 ≤ ‖z‖ → g z = 0 := fun z _ hz => hKg z fun h => by
    linarith [hR z h]
  let f : closedTargetSpace := ⟨g, mem_closedTargets_of_far hg.contDiffOn
    (fun z hz => hKg z fun h => hz (show 0 < z.im from hK h).le) hfar⟩
  have hf : closedTgt hδ f = x := Lp.ext ((closedTgt_ae_eq hδ f).trans hx.symm)
  exact ⟨f, ⟨R + 1, hfar⟩, by rwa [hf, norm_sub_rev, ← dist_eq_norm]⟩

/-- **Banach spaces for the closed disc.** -/
def closedRealisation : Realisation closedSectionSpace closedTargetSpace
    (discForms (Fin.elim0 : Fin 0 → ℝ)) ClosedDomain ClosedCodomain where
  emb := closedEmb
  tgt := closedTgt (by norm_num)
  emb_injective ξ η h := ext_closedSection fun z hz => by
    rw [← closedValue_closedEmb hz, h, closedValue_closedEmb hz]
  tgt_injective f g h := by
    have hδ : (-1 : ℝ) < 1 / 4 := by norm_num
    obtain ⟨C, hC⟩ := isWeight_endWeight isMarking_closedMark (1 / 4) 0
    have hs := ScaledHalfPlane.continuousOn_scale isMarking_closedMark
    have h1 := ScaledHalfPlane.eqOn_of_ae_eq isMarking_closedMark hC
      (v := fun z => scale closedMark z • f.1 z) (v' := fun z => scale closedMark z • g.1 z)
      (hs.smul (by rw [sdiff_closedMark]; exact f.2.2.1.continuousOn))
      (hs.smul (by rw [sdiff_closedMark]; exact g.2.2.1.continuousOn))
      ((closedTgt_ae_eq hδ f).symm.trans (h ▸ closedTgt_ae_eq hδ g))
    refine Subtype.ext (funext fun z => ?_)
    by_cases hz : z ∈ upperHalf
    · rw [← sdiff_closedMark] at hz
      exact smul_right_injective _ (ScaledHalfPlane.scale_pos isMarking_closedMark.1 hz.2).ne'
        (h1 hz)
    · rw [f.2.1 z hz, g.2.1 z hz]
  denseRange_tgt := Metric.denseRange_iff.2 fun y η hη => by
    obtain ⟨f, -, hf⟩ := exists_norm_closedTgt_sub_lt _ y hη
    exact ⟨f, by rwa [dist_eq_norm, norm_sub_rev]⟩
  exists_form q hq := by
    obtain ⟨N, z, l, hz, h⟩ := mem_discForms_iff.1 hq
    refine ⟨∑ k, (l k).comp (closedValue (z k)), fun ξ => ?_⟩
    rw [h, sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (l k) (closedValue_closedEmb (hz k) ξ).symm
  forms_separate ξ h := ext_closedSection fun z hz => by
    refine funext fun i => Complex.ext ?_ ?_
    · exact h _ (Submodule.subset_span ⟨z, puncturedHalf_elim0 ▸ hz,
        Complex.reCLM.comp (ContinuousLinearMap.proj i), rfl⟩)
    · exact h _ (Submodule.subset_span ⟨z, puncturedHalf_elim0 ▸ hz,
        Complex.imCLM.comp (ContinuousLinearMap.proj i), rfl⟩)

/-- **The operators on the closed disc** are realised in these spaces. -/
theorem realises_closed (hB : B ∈ closedPotentials) :
    closedRealisation.Realises (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) (closedOperator B) where
  isLinearMap :=
    { map_add := fun ξ η => dbarOperator_add (puncturedHalf_elim0 ▸ ξ.2.2.1)
        (puncturedHalf_elim0 ▸ η.2.2.1)
      map_smul := fun c ξ => dbarOperator_smul (puncturedHalf_elim0 ▸ ξ.2.2.1) c }
  mapsTo ξ := dbarOperator_mem_closedTargets hB ξ.2
  comm ξ := by
    have hδ : (-1 : ℝ) < 1 / 4 := by norm_num
    let f : closedTargetSpace := ⟨_, dbarOperator_mem_closedTargets hB ξ.2⟩
    have h1 : closedTgt hδ f =ᵐ[volume.restrict upperHalf] _ :=
      ae_closed_iff.1 (closedTgt_ae_eq hδ f)
    exact Lp.ext (ae_closed_iff.2
      ((operator_ae_eq hB (ae_closed_iff.1 (closedEmb_ae_eq ξ))).trans h1.symm))
  regular _ f h := exists_closedEmb_eq hB f h

/-- They are Fredholm operators of index three. -/
theorem isFredholm_closedOperator (hB : B ∈ closedPotentials) :
    (closedOperator B).IsFredholm ∧ (closedOperator B).toLinearMap.index = 3 := by
  have hf : ⌊(1 / 4 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
  obtain ⟨h1, h2⟩ := isFredholm_index_closed hB (δ := 1 / 4) fun n h => by
    have h3 : ⌊(1 / 4 : ℝ)⌋ = n := by rw [h, Int.floor_intCast]
    rw [← h3, hf] at h
    norm_num at h
  exact ⟨h1, h2.trans (by rw [hf]; norm_num)⟩

/-- The scale is at most the distance from the marked point. -/
theorem scale_closedMark_le (z : ℂ) :
    0 ≤ scale closedMark z ∧ scale closedMark z ≤ 1 + ‖z‖ := by
  rw [scale_closedMark]
  refine ⟨norm_nonneg _, (norm_add_le _ _).trans_eq ?_⟩
  rw [Complex.norm_I, add_comm]

/-- The operators depend continuously on the term of order zero. -/
theorem norm_closedOperator_sub_le {B' : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials)
    (hB' : B' ∈ closedPotentials) {η : ℝ} (h : ∀ z ∈ upperHalf, (1 + ‖z‖) * ‖B z - B' z‖ ≤ η) :
    ‖closedOperator B - closedOperator B'‖ ≤ η := by
  have hη : 0 ≤ η := (by positivity : (0 : ℝ) ≤ _).trans (h 0 (by simp [upperHalf]))
  refine ContinuousLinearMap.opNorm_le_bound _ hη fun ζ => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (ae_closed_iff.2 ?_)
  filter_upwards [ae_closed_iff.1 (ScaledHalfPlane.coeFn_operator (isBoundedField_closed hB _) ζ),
    ae_closed_iff.1 (ScaledHalfPlane.coeFn_operator (isBoundedField_closed hB' _) ζ),
    ae_closed_iff.1 (Lp.coeFn_sub (closedOperator B ζ) (closedOperator B' ζ)),
    ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf] with z h1 h2 h3 hz
  have h4 : ((closedOperator B - closedOperator B') ζ : ℂ → Vec) z =
      scale closedMark z • (B z - B' z) (ζ.1 z).1 := by
    refine h3.trans ?_
    rw [Pi.sub_apply]
    refine (congrArg₂ (· - ·) h1 h2).trans ?_
    rw [ScaledHalfPlane.symbol_apply, ScaledHalfPlane.symbol_apply, add_sub_add_right_eq_sub,
      ← smul_sub]
    rfl
  obtain ⟨h5, h6⟩ := scale_closedMark_le z
  rw [h4, norm_smul, Real.norm_of_nonneg h5]
  calc _ ≤ (1 + ‖z‖) * (‖B z - B' z‖ * ‖ζ.1 z‖) := by
        gcongr
        exact ((B z - B' z).le_opNorm _).trans (by gcongr; exact le_max_left _ _)
    _ = (1 + ‖z‖) * ‖B z - B' z‖ * ‖ζ.1 z‖ := by ring
    _ ≤ η * ‖ζ.1 z‖ := by gcongr; exact h z hz

/-- The norms of forms. -/
theorem exists_norm_closedTgt_le : ∃ C : ℝ, ∀ (f : closedTargetSpace) (η : ℝ),
    (∀ z ∈ upperHalf, (1 + ‖z‖) * ‖f.1 z‖ ≤ η) → ‖closedRealisation.tgt f‖ ≤ C * η := by
  have hm : MemLp (fun _ : ℂ => (1 : ℝ)) 4 (area closedMark (endWeight closedMark (1 / 4) 0)) :=
    memLp_closed (ε := 0) (C := 1) continuousOn_const (by norm_num) fun z _ _ => by simp
  refine ⟨‖hm.toLp‖, fun f η h => ?_⟩
  rw [mul_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul (ae_closed_iff.2 ?_)
  filter_upwards [ae_closed_iff.1 (closedTgt_ae_eq (δ := 1 / 4) (by norm_num) f),
    ae_closed_iff.1 hm.coeFn_toLp, ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf]
    with z h1 h2 hz
  obtain ⟨h3, h4⟩ := scale_closedMark_le z
  refine (congrArg norm h1).trans_le ?_
  rw [h2, norm_smul, Real.norm_of_nonneg h3, norm_one, mul_one]
  exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans (h z hz)

end KnotContact

end
