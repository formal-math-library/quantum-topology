/-
Discs are bounded maps, and marked discs are framed pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescaling
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Unknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets

/-!
# Marked discs as pieces

At its ends a disc tends to cylinders, together with its derivatives, relative to the size of the
covectors.  So it is a bounded map, and the linearised equation of a marked disc has bounds for all
its data.

## Main results

* `KnotContact.IsDisc.exists_isBoundedMap`: discs are bounded maps.
* `KnotContact.IsDisc.exists_isFramed`: marked discs with invertible operators are framed pieces.
-/

open MeasureTheory Set Filter Bornology Asymptotics
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily punctured gradientSize fibreScaling)
open Gluing (MarkedDisc Piece endWeight)

variable {k n : ℕ} {L : Set Phase} {N : Phase → Phase} {𝒯 𝒯' : Set Target} {S : Target}
  {U : Option (Fin k) → ℂ → Phase} {κ : Option (Fin k) → ℝ} {E : MarkedDisc k n}

/-- At its ends a disc is bounded in the cylindrical metric, with its first derivatives. -/
private theorem IsDisc.exists_bound_of_end {J : Phase → Phase →L[ℝ] Phase} {x : Fin k → ℝ}
    {u : ℂ → Phase} (hu : IsDisc L J x u (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ e)) (e : Option (Fin k)) : ∃ C R : ℝ, ∀ w ∈ endStrip,
      R ≤ endSign e * w.re → ‖(u (endPoint x e w)).1‖ ≤ C ∧
        ‖Complex.exp w‖ * gradientSize upperHalf u (endPoint x e w) ≤ C := by
  have ha : IsAsymptoticToCylinder u (e.elim 0 x) (endSign e) (U e) := by
    cases e
    exacts [hu.asymptotic_top, hu.asymptotic _]
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x e
  have hu' : ContDiffOn ℝ ∞ (fun w => u (endPoint x e w))
      {w ∈ endStrip | R + 1 ≤ endSign e * w.re} :=
    hu.contDiffOn.comp (contDiff_endPoint x e).contDiffOn fun w hw =>
      hR ⟨hw.1, show R < _ by linarith [hw.2]⟩
  let G : Phase × (ℂ →L[ℝ] Phase) × Unit → Space × (ℂ →L[ℝ] Space) × (ℂ →L[ℝ] Space) := fun q =>
    (q.1.1, (ContinuousLinearMap.fst ℝ Space Space).comp q.2.1,
      ‖q.1.2‖⁻¹ • (ContinuousLinearMap.snd ℝ Space Space).comp q.2.1)
  have hG : ContDiffOn ℝ ∞ G {q | q.1.2 ≠ 0} := by
    have h1 : ContDiffOn ℝ ∞ (fun q : Phase × (ℂ →L[ℝ] Phase) × Unit => ‖q.1.2‖⁻¹)
        {q | q.1.2 ≠ 0} := (contDiff_fst.snd.contDiffOn.norm ℝ fun q hq => hq).inv fun q hq =>
      norm_ne_zero_iff.2 hq
    exact contDiff_fst.fst.contDiffOn.prodMk ((contDiffOn_const.clm_comp
      contDiff_snd.fst.contDiffOn).prodMk (h1.smul (contDiffOn_const.clm_comp
        contDiff_snd.fst.contDiffOn)))
  have hs (c : ℝ) (y : Phase) (A : ℂ →L[ℝ] Phase) (q : Unit) (hc : 0 < c) (_ : y.2 ≠ 0) :
      G (scaleFibre c y, (fibreScaling c).comp A, q) = G (y, A, q) := by
    refine Prod.ext rfl (Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_))
    change ‖c • y.2‖⁻¹ • c • (A v).2 = ‖y.2‖⁻¹ • (A v).2
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  obtain ⟨N, hN⟩ := (isExpDecaying_comp_fderivWithin hG hs (hU e) (endSign_eq e) hu' ha
    (e := fun _ => 0) (fun n => ⟨1, one_pos, 0, 0, fun w _ _ => by
      rw [iteratedFDerivWithin_fun_zero]
      simp⟩) contDiffOn_const).exists_norm_lt one_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    (f := fun θ : ℝ => G (U e (θ * Complex.I), fderiv ℝ (U e) (θ * Complex.I), 0)) (by
      have h2 : Continuous fun θ : ℝ => (θ * Complex.I : ℂ) := by fun_prop
      refine hG.continuousOn.comp (Continuous.continuousOn
        (((hU e).1.continuous.comp h2).prodMk
          ((((hU e).1.continuous_fderiv (by simp)).comp h2).prodMk continuous_const)))
          fun θ _ => (hU e).2.1 _)
  refine ⟨2 * (1 + C), max N (R + 2), fun w hw hwN => ?_⟩
  have h2 := (norm_le_norm_sub_add _ _).trans
    (add_le_add (hN w hw (le_of_max_le_left hwN)).le (hC w.im hw))
  set A := fderivWithin ℝ (fun w => u ((e.elim 0 x : ℝ) + Complex.exp w)) endStrip w with hA
  set D := fderivWithin ℝ u upperHalf (endPoint x e w) with hD
  have h0 : 0 < ‖Complex.exp w‖ := norm_pos_iff.2 (Complex.exp_ne_zero w)
  have h3 (B : Phase →L[ℝ] Space) : ‖Complex.exp w‖ * ‖B.comp D‖ ≤ ‖B.comp A‖ := by
    rw [← le_div_iff₀' h0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h4 : D v = A ((Complex.exp w)⁻¹ * v) := by
      rw [hA, fderivWithin_comp_exp hw ((contDiffWithinAt_of_end hu' hw
        (by linarith [le_of_max_le_right hwN])).differentiableWithinAt (by simp)),
        mul_inv_cancel_left₀ (Complex.exp_ne_zero w)]
      rfl
    rw [ContinuousLinearMap.comp_apply, h4]
    refine ((B.comp A).le_opNorm _).trans_eq ?_
    rw [norm_mul, norm_inv]
    ring
  have h4 := (norm_snd_le _).trans h2
  have h5 := (norm_fst_le _).trans h4
  have h6 := (norm_snd_le _).trans h4
  have h7 := (norm_fst_le _).trans h2
  have h8 := norm_nonneg ((u (endPoint x e w)).1)
  refine ⟨by linarith!, ?_⟩
  have h9 : ‖(u (endPoint x e w)).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp A‖ ≤
      1 + C := by
    refine le_trans (le_of_eq ?_) h6
    rw [norm_smul, norm_inv, norm_norm]
    rfl
  rw [gradientSize, mul_add, mul_left_comm]
  have h10 := (h3 (.fst ℝ Space Space)).trans h5
  have h11 := mul_le_mul_of_nonneg_left (h3 (.snd ℝ Space Space))
    (inv_nonneg.2 (norm_nonneg (u (endPoint x e w)).2))
  linarith

/-- **Discs are bounded maps.** -/
theorem IsDisc.exists_isBoundedMap {J : Phase → Phase →L[ℝ] Phase} {x : Fin k → ℝ} {u : ℂ → Phase}
    (hu : IsDisc L J x u (U none) fun i => U (some i)) (hU : ∀ e, IsCylinderMap (U e) (κ e))
    {X : Finset ℂ} (hX : ScaledHalfPlane.IsMarking X) (hx : ∀ a : ℝ, (a : ℂ) ∈ X ↔ ∃ i, a = x i) :
    ∃ C, IsBoundedMap L X C u := by
  let P : DiscProblem := ⟨k, x, 0, 0, 0, 0, Fin.elim0⟩
  have hP : P.IsMarkedBy X := ⟨hX, hx⟩
  have hs : upperHalf \ X = puncturedHalf x := hP.sdiff_eq
  have hc := hs ▸ hu.contDiffOn
  have ho : IsOpen (X : Set ℂ)ᶜ := X.finite_toSet.isClosed.isOpen_compl
  have hg : ContinuousOn (gradientSize upperHalf u) (upperHalf \ X) := by
    have h1 : upperHalf \ (X : Set ℂ) = (X : Set ℂ)ᶜ ∩ upperHalf := by rw [inter_comm]; rfl
    rw [h1] at hc hs ⊢
    exact Compactness.continuousOn_gradientSize hc ho ScaledHalfPlane.uniqueDiffOn_upperHalf
      fun z hz => hu.fibre_ne_zero z (hs ▸ hz)
  obtain ⟨C, hC⟩ := exists_norm_le_of_ends (x := x) (f := fun z => (u z).1)
    hu.contDiffOn.continuousOn.fst fun e => by
      obtain ⟨C, R, h⟩ := hu.exists_bound_of_end hU e
      exact ⟨C, R, fun w hw hR => (h w hw hR).1⟩
  obtain ⟨C', hC'⟩ := hP.exists_scale_mul_le hg fun e => by
    obtain ⟨C, R, h⟩ := hu.exists_bound_of_end hU e
    refine ⟨C, R, fun w hw hR => ?_⟩
    rw [Real.norm_of_nonneg (Compactness.gradientSize_nonneg _ _ _)]
    exact (h w hw hR).2
  refine ⟨max C C', hc, fun z hz => hu.fibre_ne_zero z (hs ▸ hz), fun z hz =>
    (hC z (hs ▸ hz)).trans (le_max_left _ _), fun z hz => ?_, fun s hsX =>
      hu.boundary s fun i hi => hsX ((hx s).2 ⟨i, hi⟩)⟩
  have h1 := hC' z hz
  rw [Real.norm_of_nonneg (Compactness.gradientSize_nonneg _ _ _)] at h1
  exact h1.trans (le_max_right _ _)

/-- A piece with a bounded map is framed as soon as its operator is invertible. -/
theorem isFramed_of_isInvertible {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {P : Piece V Q} (hN : IsRetraction L N) (h𝒯' : IsFamily 𝒯') (hS : S ∈ 𝒯') (hT : P.target ∈ 𝒯)
    (hJ : EqOn P.target.acs S.acs punctured) (hX : ScaledHalfPlane.IsMarking P.marks) {C₀ : ℝ}
    (hu : IsBoundedMap L P.marks C₀ P.map) (hm : P.motion.IsMotion P.punctures)
    (hf : ∀ j, ∀ z ∈ (P.form j).support, z ∈ upperHalf \ P.marks) (δ δ' : ℝ) {M : ℝ}
    (hM : (P.operator N (endWeight P.marks δ δ')).IsInvertible M) :
    ∃ m C, P.IsFramed 𝒯 L N m C M (endWeight P.marks δ δ') := by
  obtain ⟨K, hK, hKX, hK0⟩ := hm.support
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hm.continuous_part.continuousOn
  obtain ⟨a, ha⟩ := hX.1
  have hw := Gluing.isWeight_endWeight_of_mem hX ha δ δ'
  obtain ⟨M₁, hM₁⟩ := hN.exists_norm_linearTerm_le h𝒯' C₀
  have h1 := hM₁ S hS P.marks P.map hX hu
  have ho : IsOpen punctured := isOpen_ne_fun continuous_snd continuous_const
  have h2 : EqOn (linearTerm N P.target.acs P.map) (linearTerm N S.acs P.map)
      (upperHalf \ P.marks) := fun z hz => linearTerm_congr hN.contDiffOn (hu.fibre_ne_zero z hz)
    (hJ.eventuallyEq_of_mem (ho.mem_nhds (hu.fibre_ne_zero z hz)))
  -- maps with compact support lie in the weighted space
  have hLp {F : Type} [NormedAddCommGroup F] {g : ℂ → F}
      (hg : ContinuousOn g (upperHalf \ P.marks)) (h : ∀ z ∉ K, g z = 0) :
      MemLp g 4 (ScaledHalfPlane.area P.marks (endWeight P.marks δ δ')) := by
    refine Gluing.memLp_endWeight hX hg (fun a ha => ⟨δ + 1, by linarith, ?_⟩)
      ⟨2 * δ' - δ + 1, by linarith, ?_⟩
    · refine EventuallyEq.trans_isBigO (f₂ := fun _ => (0 : F))
        (eventually_nhdsWithin_of_eventually_nhds ?_) (isBigO_zero _ _)
      exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds
        (hKX a (Piece.mem_punctures.2 ha))) h
    · refine EventuallyEq.trans_isBigO (f₂ := fun _ => (0 : F)) (mem_inf_of_left ?_)
        (isBigO_zero _ _)
      exact mem_of_superset (isBounded_def.1 hK.isBounded) h
  have hvec (j : V) : ContinuousOn ((P.operator N (endWeight P.marks δ δ')).vector j)
      (upperHalf \ P.marks) := by
    have h3 : Continuous fun z => P.motion.part z (Pi.single j 1) :=
      hm.continuous_part.clm_apply continuous_const
    have h4 : ContinuousOn (fun z => (complexFrame P.target.acs (P.map z)).inverse)
        (upperHalf \ P.marks) := by
      refine ContinuousOn.congr (f := fun z => (complexFrame S.acs (P.map z)).inverse)
        (fun z hz => ?_) fun z hz => congrArg ContinuousLinearMap.inverse (by
          rw [complexFrame, complexFrame, hJ (hu.fibre_ne_zero z hz)])
      exact ContinuousAt.comp_continuousWithinAt (f := fun z => complexFrame S.acs (P.map z))
        ((isInvertible_complexFrame h𝒯' hS (hu.fibre_ne_zero z hz)).contDiffAt_map_inverse
          (n := 1)).continuousAt ((contDiffAt_complexFrame (h𝒯'.contDiffOn_acs S hS)
            (hu.fibre_ne_zero z hz)).continuousAt.comp_continuousWithinAt
              (hu.contDiffOn.continuousOn z hz))
    exact ((continuous_const.mul (continuous_fst.comp h3)).sub
      (continuous_snd.comp h3)).continuousOn.smul (h4.clm_apply
        ((ScaledHalfPlane.continuousOn_fderivWithin hu.contDiffOn).clm_apply continuousOn_const))
  have hv (j : V) := hLp ((ScaledHalfPlane.continuousOn_scale hX).smul (hvec j)) fun z hz => by
    rw [Pi.smul_apply', Piece.vector_eq_zero (hK0 z hz), smul_zero]
  have hp (j : V) := hLp (g := fun z => P.motion.part z (Pi.single j 1))
    (hm.continuous_part.clm_apply continuous_const).continuousOn fun z hz => by
      rw [hK0 z hz, zero_apply]
  have hle {e : ENNReal} (he : e ≠ ⊤) : ∀ᶠ C in atTop, e ≤ ENNReal.ofReal C :=
    (eventually_ge_atTop e.toReal).mono fun C hC =>
      (ENNReal.ofReal_toReal he).symm.trans_le (ENNReal.ofReal_le_ofReal hC)
  refine ⟨P.marks.card, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [eventually_ge_atTop C₀, eventually_ge_atTop M₁, eventually_ge_atTop B,
    eventually_ge_atTop 0, eventually_ge_atTop _,
    eventually_all.2 fun j => hle (hv j).eLpNorm_ne_top,
    eventually_all.2 fun j => hle (hp j).eLpNorm_ne_top,
    eventually_all.2 fun i => eventually_ge_atTop
      ((P.form i).sum fun z ℓ => ‖ℓ‖ / endWeight P.marks δ δ' z)] with C h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨hT, ⟨hX, le_rfl, hw.mono h7, h1.1.congr h2, fun z hz => (h2 hz ▸ h1.2 z hz).trans h4, hvec,
    h8, hf, h10⟩, hM, { hu with
      norm_le := fun z hz => (hu.norm_le z hz).trans h3
      gradient_le := fun z hz => (hu.gradient_le z hz).trans h3 }, hm, fun z => by
        by_cases hz : z ∈ K
        · exact (hB z hz).trans h5
        · rwa [hK0 z hz, norm_zero], h9⟩

/-- **Marked discs as pieces.**  A marked disc is a framed piece as soon as its operator is
invertible. -/
theorem IsDisc.exists_isFramed (hN : IsRetraction L N) (h𝒯' : IsFamily 𝒯') (hS : S ∈ 𝒯')
    (hT : E.target ∈ 𝒯) (hJ : EqOn E.target.acs S.acs punctured)
    (hu : IsDisc L S.acs E.point E.map (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hE : E.IsSpread) (δ δ' : ℝ) :
    let w := endWeight E.marks δ δ'
    (∀ M, (E.closedPiece.operator N w).IsInvertible M →
      ∃ m C, E.closedPiece.IsFramed 𝒯 L N m C M w) ∧
    ∀ M, (E.openPiece.operator N w).IsInvertible M →
      ∃ m C, E.openPiece.IsFramed 𝒯 L N m C M w := by
  have hx (a : ℝ) : (a : ℂ) ∈ E.marks ↔ ∃ i, a = E.point i := by
    simp [MarkedDisc.marks, Complex.ext_iff, eq_comm]
  have hX : ScaledHalfPlane.IsMarking E.marks := by
    refine ⟨⟨_, Finset.mem_insert_self _ _⟩, fun a ha => ?_⟩
    obtain rfl | ha := Finset.mem_insert.1 ha
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      simp
  obtain ⟨C, hC⟩ := hu.exists_isBoundedMap hU hX hx
  have hf (j : Fin n) : ∀ z ∈ (E.form j).support, z ∈ upperHalf \ E.marks := fun z hz =>
    ⟨(hE.form_mem j z hz).1.le, fun h => (hE.form_mem j z hz).1.not_ge (hX.2 z h)⟩
  have hp {V : Type} {P : Piece V (Fin n)} (h : P.marks = E.marks) :
      P.punctures = Finset.univ.image E.point := by
    ext a
    rw [Piece.mem_punctures, h, hx]
    simp [eq_comm]
  refine ⟨fun M hM => isFramed_of_isInvertible hN h𝒯' hS hT hJ hX hC ?_ hf δ δ' hM,
    fun M hM => isFramed_of_isInvertible hN h𝒯' hS hT hJ hX hC ?_ hf δ δ' hM⟩
  · rw [hp rfl]
    exact Gluing.isMotion_discMotion hE.radius_pos hE.apart (inv_pos.2 hE.radius_pos) hE.abs_lt
  · rw [hp rfl]
    exact Gluing.isMotion_endMotion hE.radius_pos hE.apart

end KnotContact
