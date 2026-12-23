/-
The linearised equation of a marked disc as the official one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.OtherUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RadialSections
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Border

/-!
# The linearised equation of a marked disc

A marked disc gives two operators on weighted sections, whose added unknowns are the velocities of
the disc along motions of its punctures.  They are invertible exactly when the equations of the
marked disc frame the official problem, whose added unknowns are variations at the punctures.

## Main results

* `KnotContact.FramedTarget.HasEndSpeeds.isFramedBy_iff`: motions of the punctures as unknowns.
* `KnotContact.IsDisc.exists_isInvertible_iff`: marked discs with invertible operators.
-/

open Set Filter Topology
open scoped ContDiff
open ScaledHalfPlane (BorderedOperator IsWeight scale)

noncomputable section

namespace KnotContact

open Compactness (Target punctured)
open Gluing (MarkedDisc Motion endWeight endField bump)

variable {k n : ℕ} {x : Fin k → ℝ} {F : FramedTarget} {L : Set Phase} {u : ℂ → Phase} {r : Vec}
  {top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {κ : Option (Fin k) → ℝ} {ρ : ℝ}

/-- The two variations at a puncture in the order of the motions. -/
private def endIndexEquiv (k : ℕ) : Fin (k * 2) ≃ Fin k × Fin 2 :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (.swap 0 1))

namespace FramedTarget.HasEndSpeeds

/-- **Motions of the punctures as unknowns.**  Equations that read values away from the punctures
frame the official problem exactly when they frame that with the motions of the punctures as
unknowns. -/
theorem isFramedBy_iff (h : F.HasEndSpeeds x u r κ) (hu : IsDisc L F.acs x u top ends)
    (hF : F.IsComplex) (hP : ∀ j, (F.problem x u r).image j ∈ discTargets x) (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ j, ∀ z ∈ (f j).support, ∀ i, 2 * ρ ≤ ‖z - x i‖ ∧ 2 * cutoffRadius x ≤ ‖z - x i‖) :
    (F.problem x u r).IsFramedBy (fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z)) ↔
      ({ F.problem x u r with
          image := fun j => -dbarOperator x (F.potential u) (F.field x u fun w =>
            fderivWithin ℝ u upperHalf w (endField x ρ (endIndexEquiv k j) w)) } :
        DiscProblem).IsFramedBy fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z) := by
  let η (j : Fin (k * 2)) : ℂ → Vec := F.field x u fun w =>
    fderivWithin ℝ u upperHalf w (endField x ρ (endIndexEquiv k j) w)
  have hη (j) : ContDiffOn ℝ ∞ (η j) (puncturedHalf x) :=
    hu.contDiffOn_field_fderivWithin hF (Gluing.contDiff_endField hρ _)
  have hv (j) := hu.contDiffOn_endVariation hF j
  have hmem (j : Fin (k * 2)) :
      ∃ a ≠ (0 : ℝ), a • F.endVariation x u j - η j ∈ (F.problem x u r).sections := by
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h1 : endIndexEquiv k (finProdFinEquiv (i, l)) = (i, Equiv.swap 0 1 l) := by
      rw [endIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    have h2 {ξ ζ : ℂ → Vec} (hξ : ξ - ζ ∈ (F.problem x u r).sections) :
        ζ - ξ ∈ (F.problem x u r).sections := by
      rw [← neg_sub]
      exact (discSectionSpace x (F.boundaryFrame u) r).neg_mem hξ
    simp only [η, h1]
    fin_cases l
    · exact ⟨κ (some i), h.ne_zero _, h2 (h.dilation_mem hu hF hρ hx i)⟩
    · exact ⟨ρ, hρ.ne', h2 (h.shift_mem hu hF hρ hx i)⟩
  choose a ha hmem using hmem
  have h0 (i : Fin n) (j : Fin (k * 2)) {z : ℂ} (hz : z ∈ (f i).support) :
      (a j • F.endVariation x u j - η j) z = 0 := by
    obtain ⟨⟨i', l⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h1 : F.endVariation x u (finProdFinEquiv (i', l)) z = 0 := by
      rw [endVariation_eq]
      simp [field, Gluing.bump_eq_zero (cutoffRadius_pos hu.strictMono.injective) (hf i z hz i').2]
    have h2 : η (finProdFinEquiv (i', l)) z = 0 := by
      simp [η, field, Gluing.endField_eq_zero hρ fun i' => (hf i z hz i').1]
    simp [h1, h2]
  have hop (j : Fin (k * 2)) : (F.problem x u r).operator (a j • F.endVariation x u j - η j) =
      a j • (F.problem x u r).image j - dbarOperator x (F.potential u) (η j) :=
    (dbarOperator_sub ((hv j).const_smul (a j)) (hη j)).trans
      (congrArg (· - _) (dbarOperator_smul (hv j) (a j)))
  have hop' (j : Fin (k * 2)) : -dbarOperator x (F.potential u) (η j) =
      -a j • (F.problem x u r).image j +
        (F.problem x u r).operator (a j • F.endVariation x u j - η j) := by
    rw [hop]
    module
  constructor
  · intro h1
    exact h1.of_image (c := fun j => -a j) (fun j => neg_ne_zero.2 (ha j)) hmem
      (fun i j => Finset.sum_eq_zero fun z hz => (congrArg _ (h0 i j hz)).trans (map_zero _)) hop'
      fun j => (discTargetSpace x).neg_mem (hu.dbarOperator_ofFields_mem hF
        (Gluing.isMotion_endMotion hρ hx) (Gluing.contDiff_endField hρ) _)
  · have h1 (i : Fin n) (j : Fin (k * 2)) :
        ((f i).sum fun z ℓ => ℓ (((a j)⁻¹ • (a j • F.endVariation x u j - η j)) z)) = 0 :=
      Finset.sum_eq_zero fun z hz => by
        beta_reduce
        rw [Pi.smul_apply, h0 i j hz, smul_zero, map_zero]
    have h2 (j : Fin (k * 2)) : (F.problem x u r).image j =
        -(a j)⁻¹ • -dbarOperator x (F.potential u) (η j) +
          (F.problem x u r).operator ((a j)⁻¹ • (a j • F.endVariation x u j - η j)) := by
      refine Eq.trans ?_ (congrArg (_ + ·) (dbarOperator_smul (((hv j).const_smul (a j)).sub (hη j))
        (a j)⁻¹).symm)
      refine Eq.trans ?_ (congrArg (fun y => -(a j)⁻¹ • _ + (a j)⁻¹ • y) (hop j).symm)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (ha j)]
      module
    exact fun h3 => h3.of_image (c := fun j => -(a j)⁻¹)
      (fun j => neg_ne_zero.2 (inv_ne_zero (ha j)))
      (fun j => (discSectionSpace x (F.boundaryFrame u) r).smul_mem _ (hmem j)) h1 h2 hP

end FramedTarget.HasEndSpeeds

/-- Equations that read values through a change of frame. -/
theorem exists_forms_comp {Q : Type*} (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)) (A : ℂ → Vec →L[ℝ] Vec) :
    ∃ f' : Q → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ i z, f' i z = (f i z).comp (A z)) ∧
      (∀ i, ∀ z ∈ (f' i).support, z ∈ (f i).support) ∧ ∀ i (ξ : ℂ → Vec),
        ((f' i).sum fun z ℓ => ℓ (ξ z)) = (f i).sum fun z ℓ => ℓ (A z (ξ z)) := by
  have h0 (i : Q) (z : ℂ) (h : (f i z).comp (A z) ≠ 0) : z ∈ (f i).support :=
    Finsupp.mem_support_iff.2 fun h1 => h (by rw [h1, ContinuousLinearMap.zero_comp])
  refine ⟨fun i => .onFinset _ (fun z => (f i z).comp (A z)) (h0 i), fun i z => rfl,
    fun i z hz => h0 i z (Finsupp.mem_support_iff.1 hz), fun i ξ => ?_⟩
  exact Finsupp.onFinset_sum _ fun z => rfl

namespace IsDisc

variable {U : Option (Fin k) → ℂ → Phase} {κ' : Option (Fin k) → ℝ} {N : Phase → Phase}
  {E : MarkedDisc k n} {d : ℤ}

/-- **Marked discs with invertible operators.**  Both operators of a marked disc are invertible
exactly when its equations frame the official problem. -/
theorem exists_isInvertible_iff (hu : IsDisc L F.acs E.point E.map (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ' e)) (hκ : ∀ e, κ' e ≠ 0) (hF : F.IsTame L)
    (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (F.acs y)) (hN : IsRetraction L N)
    (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (F.boundary y).range)
    (hT : EqOn E.target.acs F.acs punctured) (hs : F.HasEndSpeeds E.point E.map r κ)
    (hP : (F.problem E.point E.map r).HasIndex d) (hE : E.IsSpread)
    (hf : ∀ j, ∀ z ∈ (E.form j).support, ∀ i,
      2 * FramedTarget.cutoffRadius E.point < ‖z - E.point i‖) :
    let Q (j : Fin n) (ξ : ℂ → Vec) := (E.form j).sum fun z ℓ =>
      ℓ ((complexFrame F.acs (E.map z)).inverse (F.frame (E.map z) (ξ z)))
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ((F.problem E.point E.map r).IsFramedBy Q ↔
        ∃ M, (E.openPiece.operator N (endWeight E.marks δ 0)).IsInvertible M) ∧
      ((F.problem E.point E.map r).IsFramedBy Q ↔
        ∃ M, (E.closedPiece.operator N (endWeight E.marks δ δ)).IsInvertible M) := by
  intro Q
  obtain ⟨f', hf₁, hf₂, hf₃⟩ := exists_forms_comp E.form (FramedTarget.change F.standard F E.map)
  have hQ : Q = fun j ξ => (f' j).sum fun z ℓ => ℓ (ξ z) :=
    funext fun j => funext fun ξ => (hf₃ j ξ).symm
  obtain ⟨hr, himg, Φ, S, m, hΦ, hS, hm⟩ := hP
  have hX : (F.problem E.point E.map r).IsMarkedBy E.marks :=
    ⟨E.isMarking, fun a => E.ofReal_mem_marks.trans (exists_congr fun i => eq_comm)⟩
  have hFc := hF.toIsComplex
  have hR := inv_pos.2 hE.radius_pos
  let P := F.problem E.point E.map r
  let η (X : ℂ → ℂ) : ℂ → Vec := F.field E.point E.map fun w =>
    fderivWithin ℝ E.map upperHalf w (X w)
  let ψ (j : Fin k × Fin 2) : ℂ → Vec :=
    -dbarOperator E.point (F.potential E.map) (η (endField E.point E.radius j))
  let ζ : ℂ → Vec := -η fun z => (1 - bump 0 E.radius⁻¹ z) • z
  have hends := Gluing.isMotion_endMotion hE.radius_pos hE.apart
  have hψ (j) : ψ j ∈ discTargets E.point := (discTargetSpace E.point).neg_mem
    (hu.dbarOperator_ofFields_mem hFc hends (Gluing.contDiff_endField hE.radius_pos) j)
  obtain ⟨h1, h2⟩ := hs.top_mem hu hFc hR fun i => by linarith [hE.abs_lt i, hE.radius_pos]
  have hζ : ζ ∈ P.sections := (discSectionSpace E.point (F.boundaryFrame E.map) r).neg_mem h1
  have hζr : IsExpDecaying 1 fun w => ζ (Complex.exp w) - -(κ none • r) := fun m => by
    obtain ⟨δ, hδ, C, M, h3⟩ := h2 m
    refine ⟨δ, hδ, C, M, fun w hw hM => ?_⟩
    have h4 : (fun w => ζ (Complex.exp w) - -(κ none • r)) = -fun w =>
        η (fun z => (1 - bump 0 E.radius⁻¹ z) • z) (Complex.exp w) - κ none • r := by
      ext1 w
      simp only [ζ, Pi.neg_apply]
      abel
    rw [h4, iteratedFDerivWithin_neg_apply uniqueDiffOn_endStrip hw, norm_neg]
    exact h3 w hw hM
  have hdisc := Gluing.isMotion_discMotion hE.radius_pos hE.apart hR hE.abs_lt
  have hfields (j) : ContDiff ℝ ∞ (Sum.elim (endField E.point E.radius)
      (fun (_ : Unit) z => (1 - bump 0 E.radius⁻¹ z) • z) j) := by
    cases j
    exacts [Gluing.contDiff_endField hE.radius_pos _,
      (contDiff_const.sub (Gluing.contDiff_bump hR)).smul contDiff_id]
  have hLζ : P.operator ζ = -dbarOperator E.point (F.potential E.map)
      (η fun z => (1 - bump 0 E.radius⁻¹ z) • z) := by
    have h3 := dbarOperator_smul (B := F.potential E.map)
      (hu.contDiffOn_field_fderivWithin hFc (hfields (.inr ()))) (-1)
    rwa [neg_one_smul, neg_one_smul] at h3
  have hζL : P.operator ζ ∈ discTargets E.point := by
    rw [hLζ]
    exact (discTargetSpace E.point).neg_mem
      (hu.dbarOperator_ofFields_mem hFc hdisc hfields (.inr ()))
  have hfX (i) (z) (hz : z ∈ (E.form i).support) : z ∈ upperHalf \ E.marks :=
    ⟨(hE.form_mem i z hz).1.le, fun h3 => (hE.form_mem i z hz).1.not_ge (E.isMarking.2 z h3)⟩
  obtain ⟨δ₁, hδ₁, h3⟩ := hΦ.exists_isInvertible_iff hX hS hζ
    (neg_ne_zero.2 (smul_ne_zero (hs.ne_zero none) hr.1)) hζr hζL hψ
    (fun i z hz => hfX i z (hf₂ i z hz)) fun i =>
      Finset.sum_eq_zero fun z hz => by
        have h3 : bump 0 E.radius⁻¹ z = 1 := Gluing.bump_eq_one hR (by
          simpa using (hE.form_mem i z (hf₂ i z hz)).2.1.le)
        simp [ζ, η, FramedTarget.field, h3]
  let P' : DiscProblem := { P with image := fun j => ψ (endIndexEquiv k j) }
  have hP' : P'.HasIndex d :=
    ⟨hr, fun j => hψ (endIndexEquiv k j), Φ, S, m, { hΦ with }, hS, hm⟩
  obtain ⟨δ₂, hδ₂, h4⟩ := hP'.isFramedBy_iff (X := E.marks) hX
  obtain ⟨C, hC⟩ := hΦ.exists_norm_potential_le hX
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ
  have h5 := h3 δ ⟨hδ.1, hδ.2.1⟩ δ ⟨hδ.1, hδ.2.1⟩ δ ⟨hδ.1, hδ.2.1⟩
  rw [add_self_div_two, sub_self, zero_div] at h5
  have h6 : P.IsFramedBy Q ↔ P'.IsFramedBy fun j ξ => (f' j).sum fun z ℓ => ℓ (ξ z) := by
    rw [hQ]
    exact hs.isFramedBy_iff hu hFc himg hE.radius_pos hE.apart fun j z hz i =>
      ⟨((hE.form_mem j z (hf₂ j z hz)).2.2 i).le, (hf j z (hf₂ j z hz) i).le⟩
  have h7 := h4 δ ⟨hδ.1, hδ.2.2⟩ n f' fun i z hz => hX.sdiff_eq ▸ hfX i z (hf₂ i z hz)
  have h8 : (∃ M, (P'.bordered E.marks (endWeight E.marks δ 0) f').IsInvertible M) ↔
      ∃ M, (⟨E.marks, endWeight E.marks δ 0, fun s => (P.frame s).range, P.potential, ψ, f'⟩ :
        BorderedOperator 3 (Fin k × Fin 2) (Fin n)).IsInvertible M := by
    refine exists_congr fun M => ⟨fun hM => ?_, fun hM => hM.reindex (endIndexEquiv k) (.refl _)⟩
    have h8 := hM.reindex (endIndexEquiv k).symm (.refl _)
    have h9 : (fun j => ψ (endIndexEquiv k ((endIndexEquiv k).symm j))) = ψ :=
      funext fun j => congrArg ψ ((endIndexEquiv k).apply_symm_apply j)
    rw [← h9]
    exact h8
  obtain ⟨c, hw⟩ := Gluing.isWeight_endWeight E.isMarking δ 0
  obtain ⟨c', hw'⟩ := Gluing.isWeight_endWeight E.isMarking δ δ
  have h9 := hu.isInvertible_linearised_iff hU hκ hF hJ hN hL hT hX ⟨C, hC⟩ hw
    E.openPiece.motion (ψ := ψ) (fun j z hz => ?_) hfX hf₁
  · have h10 := hu.isInvertible_linearised_iff hU hκ hF hJ hN hL hT hX ⟨C, hC⟩ hw'
      E.closedPiece.motion (ψ := Sum.elim ψ fun _ => P.operator ζ) (fun j z hz => ?_) hfX hf₁
    · have h11 := h6.trans (h7.trans h8)
      exact ⟨h11.trans h9, h11.trans (h5.symm.trans h10)⟩
    · have h11 := fun j => neg_eq_iff_eq_neg.2 (hu.dbarOperator_ofFields hFc hdisc
        (fun j => (hfields j).differentiable (by simp)) j (hX.sdiff_eq ▸ hz))
      obtain j | j := j
      · exact h11 (.inl j)
      · exact (congrFun hLζ z).trans (h11 (.inr j))
  · exact neg_eq_iff_eq_neg.2 (hu.dbarOperator_ofFields hFc hends
      (fun j => (Gluing.contDiff_endField hE.radius_pos j).differentiable (by simp)) j
        (hX.sdiff_eq ▸ hz))

end IsDisc

end KnotContact

end
