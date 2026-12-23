/-
Problems near an operator with one end at all scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearStars
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarFraming

/-!
# Problems near an operator with one end

A problem that is near an operator with one end, at the scale of every point, and has its
equations, is framed with bounds that depend on the operator alone, and its sign is one.

## Main results

* `KnotContact.EndOperator.IsCap.hasEnds`: the operator as a problem without punctures.
* `KnotContact.EndOperator.IsCap.exists_hasSign_of_isClose`: near problems.
* `KnotContact.EndOperator.IsCap.exists_hasSign_cut`: coefficients that are cut off.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.EndOperator

open ScaledHalfPlane (scale)

variable {C : EndOperator} {v : Vec}

/-- An operator tends to its end. -/
theorem IsStatic.hasEnd {R : ℝ} (h : C.IsStatic R) : (C.toProblem.problem v).HasEnd 0 1 C := by
  have h0 := h.1
  have hlt {w : ℂ} (hw : Real.log R < 1 * w.re) : R ≤ Real.exp w.re := by
    rw [one_mul] at hw
    exact ((Real.log_lt_iff_lt_exp h0).1 hw).le
  refine ⟨R, h, (isExpDecaying_zero 1).congr_of_lt (R := Real.log R) fun w _ hw => ?_,
    (isExpDecaying_zero 1).congr_of_lt (R := Real.log R) fun w _ hw => ?_,
    (isExpDecaying_zero 1).congr_of_lt (R := Real.log R) fun w hw' hw => ?_⟩
  · change C.frame (0 + Real.exp w.re) - C.frame R = 0
    rw [zero_add, h.2.1 _ (hlt hw), sub_self]
  · change C.frame (0 - Real.exp w.re) - C.frame (-R) = 0
    rw [zero_sub, h.2.2.1 _ (neg_le_neg (hlt hw)), sub_self]
  · have hu : 0 ≤ (Complex.exp (w.im * Complex.I)).im := by
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hw'.1 hw'.2
    have h1 := h.smul_potential_eq (h.mono (hlt hw)) hu (Complex.norm_exp_ofReal_mul_I _)
    have h2 : Complex.exp w = Real.exp w.re * Complex.exp (w.im * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    change (starRingEnd ℂ) (Complex.exp w) • C.potential ((0 : ℝ) + Complex.exp w) - _ = 0
    rw [Complex.ofReal_zero, zero_add, h2]
    refine ContinuousLinearMap.ext fun x => ?_
    have h3 := DFunLike.congr_fun h1 x
    simp only [smul_apply, sub_apply, zero_apply] at h3 ⊢
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm, mul_smul,
      Complex.coe_smul, h3, mul_smul, Complex.coe_smul, smul_comm, sub_self]

/-- An operator, as a problem without punctures, tends to itself. -/
theorem IsCap.hasEnds (h : C.IsCap v) :
    (C.toProblem.problem v).HasEnds C (Fin.elim0 : Fin 0 → EndOperator) := by
  obtain ⟨R, hR⟩ := h.exists_isStatic
  exact ⟨h.isFramed.1.contDiffOn, fun s _ => h.isFramed.2.1 s, hR.hasEnd, fun i => i.elim0,
    1, one_pos, fun j => j.elim0⟩

/-- An operator, as a problem without punctures, has the sign one against itself. -/
theorem IsCap.hasSign_self (h : C.IsCap v) :
    (C.toProblem.problem v).HasSign C (Fin.elim0 : Fin 0 → EndOperator) C.forms 1 := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := h.exists_realisation
  refine (DiscProblem.hasSign_iff _ _ _ _ _).2 ⟨1, one_pos, fun ε _ => ?_⟩
  have h1 : (C.toProblem.problem v).cappedFrame C (Fin.elim0 : Fin 0 → EndOperator) ε =
      C.frame := funext fun s => by
    change C.frame s + ∑ i : Fin 0, _ + _ • (C.frame s - C.frame s) = _
    simp
  have h2 : (C.toProblem.problem v).cappedPotential C (Fin.elim0 : Fin 0 → EndOperator) ε =
      C.potential := funext fun z => by
    change C.potential z + ∑ i : Fin 0, _ + _ • (C.potential z - C.potential z) = _
    simp
  have h3 : (C.toProblem.problem v).cappedForms (Fin.elim0 : Fin 0 → EndOperator) C.forms ε =
      List.ofFn C.forms := by
    change List.ofFn C.forms ++ (List.ofFn fun i : Fin 0 => _).flatten = _
    simp
  have h4 : (C.toProblem.problem v).capped C (Fin.elim0 : Fin 0 → EndOperator) C.forms ε =
      C.toProblem := by
    have h5 := Prod.mk.injEq .. |>.mpr ⟨h1, h2⟩
    have h6 := List.ofFn_inj'.1 ((List.ofFn_get _).trans h3)
    exact congrArg₂ (fun T (q : Σ n, Fin n → (ℂ → Vec) → ℝ) =>
      (⟨T.1, T.2, 0, Fin.elim0, q.1, q.2⟩ : EndProblem)) h5 h6
  rw [h4]
  exact EndProblem.hasSign_self R h.isFramed

private theorem isMarkedBy : (C.toProblem.problem v).IsMarkedBy {-Complex.I} := by
  refine ⟨isMarking_neg_I, fun a => ⟨fun ha => ?_, fun ⟨i, _⟩ => i.elim0⟩⟩
  have h1 := congrArg Complex.im (Finset.mem_singleton.1 ha)
  simp at h1

/-- Coefficients near an operator at all scales are a star without pieces. -/
private theorem exists_isStar {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {η Λ : ℝ}
    (h : IsClose {-Complex.I} univ η C.frame F C.potential B) :
    ∃ eU eQ, (C.toProblem.problem v).IsStar {-Complex.I} C.forms (Fin.elim0 : Fin 0 → EndProblem)
      Fin.elim0 Fin.elim0 Fin.elim0 Λ η { C.toProblem with frame := F, potential := B } eU eQ := by
  have hemp (u : Fin 0 → ℕ) : IsEmpty (Σₗ i, Fin (u i)) := ⟨fun x => (ofLex x).1.elim0⟩
  let eU : Fin 0 ⊕ₗ (Σₗ i : Fin 0, Fin (Fin.elim0 i : EndProblem).unknowns) ≃o Fin 0 :=
    .sumLexEmpty
  let eQ : Fin C.index ⊕ₗ (Σₗ i : Fin 0, Fin (Fin.elim0 i : EndProblem).equations) ≃o
    Fin C.index := .sumLexEmpty
  exact ⟨eU, eQ, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    h.mono (subset_univ _) le_rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun _ _ => rfl, fun i => i.elim0⟩

/-- **Problems near an operator at all scales** are framed, with bounds that depend on the operator
alone, and have the sign one. -/
theorem IsCap.exists_hasSign_of_isClose (h : C.IsCap v) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M η : ℝ), 0 < η ∧
      ∀ (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec),
        let Z : EndProblem := { C.toProblem with frame := F, potential := B }
        Z.IsOver C → IsClose {-Complex.I} univ η C.frame F C.potential B →
          Z.IsComparable C v ∧ Z.HasSign C v 1 ∧ Z.IsPiece N A M δ := by
  have hQ : (C.toProblem.problem v).IsFramedBy C.forms := h.isFramed.2.2.2
  obtain ⟨δ₁, hδ₁, h1⟩ := DiscProblem.exists_isPiece_of_isStar h.hasIndex h.hasEnds hQ isMarkedBy
  obtain ⟨δ₂, hδ₂, h2⟩ := h.hasSign_self.of_isStar (r := (Fin.elim0 : Fin 0 → Vec)) h.hasIndex h
    (fun i => i.elim0) h.hasEnds hQ isMarkedBy
  obtain ⟨δ₃, hδ₃, h3⟩ := h.exists_isFramed_iff
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδ⟩ := hδ
  rw [lt_min_iff, lt_min_iff] at hδ
  obtain ⟨Λ₁, η₁, N, A, M, hη₁, h1⟩ := h1 δ ⟨hδ0, hδ.1⟩ 0 0 0
  obtain ⟨Λ₂, η₂, hη₂, h2⟩ := h2 δ ⟨hδ0, hδ.2.1⟩ 0 0 0
  refine ⟨N, A, M, min η₁ η₂, lt_min hη₁ hη₂, fun F B => ?_⟩
  intro Z hZ hB
  have himage (j : Fin Z.unknowns) : Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := j.elim0
  obtain ⟨eU, eQ, hs⟩ := exists_isStar (v := v) (Λ := Λ₁) (hB.mono subset_rfl (min_le_left _ _))
  have hpiece := h1 _ _ _ _ Z eU eQ (fun i => i.elim0) hZ himage hs
  obtain ⟨eU, eQ, hs⟩ := exists_isStar (v := v) (Λ := Λ₂) (hB.mono subset_rfl (min_le_right _ _))
  have hsign := h2 _ Fin.elim0 _ _ _ Z eU eQ (fun i => i.elim0) hZ himage hs
  have hfr := (h3 δ ⟨hδ0, hδ.2.2⟩ Z hZ himage ⟨0, fun j => j.elim0⟩ h.isFramed.2.2.2.2.1).2
    ⟨N, A, M, hpiece⟩
  exact ⟨⟨hZ, hfr, hsign.1, 0, fun j => j.elim0⟩, hsign, hpiece⟩

/-- **Coefficients near an operator, cut off far out**, are those of a framed problem, with bounds
that depend on the operator alone, and with the sign one. -/
theorem IsCap.exists_hasSign_cut (h : C.IsCap v) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M η : ℝ), 0 < η ∧
      ∀ (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)), ∀ κ ≥ 1,
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf →
        IsNearBy (scale {-Complex.I}) {z | ‖z‖ ≤ 2 * κ} η (C.frame, C.potential) T →
          let T' := Coefficients.cut κ T (C.frame, C.potential)
          let Z : EndProblem := { C.toProblem with frame := T'.1, potential := T'.2 }
          Z.IsComparable C v ∧ Z.HasSign C v 1 ∧ Z.IsPiece N A M δ := by
  obtain ⟨K, hK, hcut⟩ := exists_isNearBy_cut
  obtain ⟨δ₀, hδ₀, h1⟩ := h.exists_hasSign_of_isClose
  obtain ⟨B, hB⟩ := h.hasEnds.exists_isTameFrame (isMarkedBy (v := v))
    ⟨C.toProblem, h.isFramed.1, h.isFramed.2.1, h.isFramed.2.2.1, 0, fun _ _ => rfl,
      fun _ _ _ => rfl⟩ fun i => i.elim0
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨N, A, M, η, hη, h1⟩ := h1 δ hδ
  have hK0 : 0 < K := one_pos.trans_le hK
  have hη' : 0 < min η (4 * |B| + 1)⁻¹ := by positivity
  refine ⟨N, A, M, min η (4 * |B| + 1)⁻¹ / K, div_pos hη' hK0, fun T κ hκ hT hT' hnear => ?_⟩
  intro T' Z
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have h2 : IsClose {-Complex.I} univ (min η (4 * |B| + 1)⁻¹) C.frame T'.1 C.potential T'.2 := by
    rw [isClose_iff, ← mul_div_cancel₀ (min η (4 * |B| + 1)⁻¹) hK0.ne']
    refine hcut hκ0 (div_pos hη' hK0).le
      (fun z hz => ⟨inv_nonneg.2 (Real.sqrt_nonneg _), fun h3 => ?_⟩)
      (fun s _ _ _ => ⟨(hT.differentiable (by simp)).differentiableAt,
        (h.isFramed.1.differentiable (by simp)).differentiableAt⟩)
      (hnear.mono (fun z hz => hz.2) le_rfl (div_pos hη' hK0).le (one_mul _).le
        fun z _ => (one_mul _).ge) (.refl (div_pos hη' hK0).le)
    rw [scale_singleton]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, Complex.norm_I]
    linarith
  have h3 : 4 * B * min η (4 * |B| + 1)⁻¹ < 1 := by
    have h4 : (4 * |B| + 1) * min η (4 * |B| + 1)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))
    nlinarith [le_abs_self B]
  obtain ⟨eU, eQ, hs⟩ := exists_isStar (v := v) (Λ := 0) h2
  refine h1 T'.1 T'.2 ⟨Coefficients.contDiff_cut hT h.isFramed.1, ?_,
    Coefficients.contDiffOn_cut hT' h.isFramed.2.2.1, 2 * κ,
    fun s hs => Coefficients.cut_fst_of_ge hκ0 hs, fun z _ hz => Coefficients.cut_snd_of_ge hκ0 hz⟩
    (h2.mono subset_rfl (min_le_left _ _))
  exact hs.totallyReal isMarkedBy hB h3 le_rfl fun i => i.elim0

end KnotContact.EndOperator

end
