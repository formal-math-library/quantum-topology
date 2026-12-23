/-
Problems with operators put in at their punctures, cut off far out.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OneLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PieceValues

/-!
# The lower levels of a building

Coefficients that are near a problem up to a large radius, with pieces about its punctures, are
continued by the end of the problem.  So they are a piece of the level above, with bounds that
depend on the problem and on those of its pieces alone, and with the product of the signs.

## Main results

* `KnotContact.DiscProblem.exists_hasSign_cut_assembled`: problems with pieces.
* `KnotContact.DiscProblem.exists_hasSign_cut`: problems with operators at their punctures.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale scale_le exists_norm_sub_le)

/-- Far out the norm is comparable to the scale. -/
theorem exists_norm_le_scale {X : Finset ℂ} (hX : X.Nonempty) :
    ∃ b > 0, ∀ z : ℂ, b ≤ ‖z‖ → z ∉ X ∧ ‖z‖ ≤ 2 * √X.card * scale X z := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun x : X => ‖(x : ℂ)‖
  refine ⟨2 * |b| + 1, by positivity, fun z hz => ?_⟩
  have hzX : z ∉ X := fun h => by linarith [hb ⟨z, h⟩, le_abs_self b, abs_nonneg b]
  obtain ⟨x, hx, h⟩ := exists_norm_sub_le hX hzX
  refine ⟨hzX, ?_⟩
  linarith [hb ⟨x, hx⟩, le_abs_self b, norm_sub_norm_le z x]

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {X : Finset ℂ}

/-- **Coefficients near a problem and its pieces, cut off far out**, are a piece of the level above,
with the product of the signs. -/
theorem exists_hasSign_cut_assembled {σ : ℤˣ} (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (h : P.HasSign top C Q σ) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (N' : ℕ) (A' M' η : ℝ), 0 < η ∧
      ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0, ∀ (Z : Fin P.arity → EndProblem) (τ : Fin P.arity → ℤˣ)
        (y lam : Fin P.arity → ℝ) (κ' : ℝ) (φ : Fin P.unknowns → ℂ → Vec)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf → 1 ≤ t * κ' →
        (∀ i, 0 < lam i ∧ lam i ≤ t ∧ |y i - P.puncture i| ≤ t) →
        IsNearBy (scale X) {z | z ∉ X ∧ ‖z‖ ≤ 2 * κ' ∧ ∀ i, t ≤ ‖z - P.puncture i‖} η
          (P.frame, P.potential) T →
        (∀ i, IsNearBy (‖·‖) {ζ | t ≤ lam i * ‖ζ‖ ∧ lam i * ‖ζ‖ ≤ 2 * κ} η
          ((C i).frame, (C i).potential) (T.zoom (y i) (lam i))) →
        (∀ i, ((Z i).frame, (Z i).potential) = Coefficients.cut (κ / lam i)
          (T.zoom (y i) (lam i)) ((C i).frame, (C i).potential)) →
        (∀ i, (Z i).IsComparable (C i) (r i) ∧ Even (Z i).unknowns ∧
          (Z i).HasSign (C i) (r i) (τ i) ∧ (Z i).IsPiece N A M δ) →
        (∀ i k, (Z i).image k ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        (∀ j, φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        let D := EndProblem.assembled φ Q Z y lam
          (Coefficients.cut κ' T (top.frame, top.potential))
        D.IsComparable top P.radial ∧ D.HasSign top P.radial (σ * ∏ i, τ i) ∧
          D.IsPiece N' A' M' δ := by
  obtain ⟨K, hK, hcut⟩ := exists_isNearBy_cut
  obtain ⟨δ₁, hδ₁, hlevel⟩ := exists_hasSign_assembled hP htop hC hends hQ h hX
  refine ⟨δ₁, hδ₁, fun δ hδ N A M => ?_⟩
  obtain ⟨N', A', M', η₁, hη₁, hlevel⟩ := hlevel δ hδ N A M
  obtain ⟨η₂, hη₂, hreal⟩ := exists_totallyReal_of_isUnfolded htop hC hends hX
  have hη : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hK0 : 0 < K := one_pos.trans_le hK
  set e := min η₁ η₂ / (2 * K) with he'
  have he0 : 0 < e := by positivity
  have he1 : 2 * K * e = min η₁ η₂ := mul_div_cancel₀ _ (by positivity)
  have he2 : e ≤ min η₁ η₂ := div_le_self hη.le (by linarith)
  refine ⟨N', A', M', e, he0, fun κ hκ => ?_⟩
  obtain ⟨t₁, ht₁, hlevel⟩ := hlevel κ hκ
  obtain ⟨t₂, ht₂, hreal⟩ := hreal κ hκ
  obtain ⟨R, hR, htopnear⟩ := hends.top.exists_isNearBy_top he0
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => |P.puncture i|
  obtain ⟨x₀, hx₀⟩ := hX.1.1
  set L := ‖x₀‖ + R + |B| + 5 with hL
  have hL0 : 0 < L := by positivity
  have ht0 : 0 < min (min t₁ t₂) (min 1 L⁻¹) := by positivity
  refine ⟨min (min t₁ t₂) (min 1 L⁻¹), ht0,
    fun Z τ y lam κ' φ T hT hT' hκ' hy hnear hann hZ hpiece hZi hφ hφ' => ?_⟩
  have ht1 : min (min t₁ t₂) (min 1 L⁻¹) ≤ min t₁ t₂ := min_le_left _ _
  have ht2 : min (min t₁ t₂) (min 1 L⁻¹) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : min (min t₁ t₂) (min 1 L⁻¹) ≤ L⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min (min t₁ t₂) (min 1 L⁻¹) = t at ht0 ht1 ht2 ht3 hκ' hy hnear hann
  have hLκ : L ≤ κ' := by
    have h1 : t * L ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht3 hL0.le).trans_eq (inv_mul_cancel₀ hL0.ne')
    exact le_of_mul_le_mul_left (h1.trans hκ') ht0
  have hκ'0 : 0 < κ' := hL0.trans_le hLκ
  intro D
  set T' := Coefficients.cut κ' T (top.frame, top.potential)
  have hy' (i) : |y i| ≤ |B| + 1 := by
    have h1 := (hy i).2.2
    have h2 := abs_sub_abs_le_abs_sub (y i) (P.puncture i)
    linarith [hB i, le_abs_self B]
  have hc1 (i) (s : ℝ) (hs : |s| < 3 / lam i) :
      (T'.zoom (y i) (lam i)).1 s = (T.zoom (y i) (lam i)).1 s := by
    refine Coefficients.cut_fst_of_le hκ'0 ((abs_add_le _ _).trans ?_)
    rw [lt_div_iff₀' (hy i).1] at hs
    rw [abs_mul, abs_of_pos (hy i).1]
    linarith [hy' i, norm_nonneg x₀]
  have hc2 (i) (z : ℂ) (hz : ‖z‖ < 3 / lam i) :
      (T'.zoom (y i) (lam i)).2 z = (T.zoom (y i) (lam i)).2 z := by
    refine congrArg (lam i • ·) (Coefficients.cut_snd_of_le hκ'0 ((norm_add_le _ _).trans ?_))
    rw [lt_div_iff₀' (hy i).1] at hz
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hy i).1.le,
      Real.norm_eq_abs]
    linarith [hy' i, norm_nonneg x₀]
  have hs : ContDiff ℝ ∞ T'.1 := Coefficients.contDiff_cut hT htop.isFramed.1
  have hs' : ContDiffOn ℝ ∞ T'.2 upperHalf := Coefficients.contDiffOn_cut hT' htop.isFramed.2.2.1
  have hscale {z : ℂ} (hz : z ∉ X) : scale X z ≤ ‖z‖ + ‖x₀‖ :=
    (scale_le hx₀ (ne_of_mem_of_not_mem hx₀ hz).symm).trans (norm_sub_le _ _)
  have hunf : P.IsUnfolded X C Z y lam κ (min t₁ t₂) (min η₁ η₂) T' := by
    refine ⟨fun i => (hy i).1, fun i => (hy i).2.1.trans ht1, fun i => (hy i).2.2.trans ht1, ?_,
      fun i => ?_, fun i => (hZ i).trans ?_⟩
    · refine (hcut (d := scale X) (η := 2 * e) hκ'0 (by positivity)
        (fun z hz => ⟨inv_nonneg.2 (Real.sqrt_nonneg _), fun h1 => (hscale hz.1).trans (by
          linarith [abs_nonneg B])⟩)
        (fun s _ _ _ => ⟨(hT.differentiable (by simp)).differentiableAt,
          (htop.isFramed.1.differentiable (by simp)).differentiableAt⟩)
        (hnear.mono (fun z hz => ⟨hz.1.1, hz.2, fun i => ht1.trans (hz.1.2 i)⟩) one_le_two he0.le
          le_rfl fun z hz => ?_)
        (htopnear.symm.mono (fun z hz => ?_) one_le_two he0.le le_rfl fun z hz => ?_)).mono
          subset_rfl le_rfl (by positivity) ?_ fun z _ => (one_mul _).ge
      · have h1 : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
        linarith
      · have h1 : κ' ≤ ‖z‖ := hz.2
        show R ≤ ‖z‖
        linarith [norm_nonneg x₀, abs_nonneg B]
      · have h1 : κ' ≤ ‖z‖ := hz.2
        linarith [hscale hz.1.1, abs_nonneg B]
      · rw [one_mul, ← mul_assoc, mul_comm K, he1]
    · exact ((hann i).congr_ball (fun z hz => by
        rw [lt_div_iff₀' (hy i).1]
        linarith [hz.2, hκ.2]) (hc1 i) fun z _ => hc2 i z).mono
          (fun z hz => ⟨ht1.trans hz.1, hz.2⟩) le_rfl he0.le ((one_mul e).trans_le he2)
            fun z _ => (one_mul _).ge
    · have h3 : 0 < κ / lam i := div_pos hκ.1 (hy i).1
      have h4 : 2 * (κ / lam i) < 3 / lam i := by
        rw [← mul_div_assoc]
        exact div_lt_div_of_pos_right (by linarith [hκ.2]) (hy i).1
      refine Prod.ext (funext fun s => ?_) (funext fun z => ?_)
      · rcases lt_or_ge |s| (3 / lam i) with h5 | h5
        · simp only [Coefficients.cut, hc1 i s h5]
        · rw [Coefficients.cut_fst_of_ge h3 (h4.le.trans h5),
            Coefficients.cut_fst_of_ge h3 (h4.le.trans h5)]
      · rcases lt_or_ge ‖z‖ (3 / lam i) with h5 | h5
        · simp only [Coefficients.cut, hc2 i z h5]
        · rw [Coefficients.cut_snd_of_ge h3 (h4.le.trans h5),
            Coefficients.cut_snd_of_ge h3 (h4.le.trans h5)]
  have hover : D.IsOver top := ⟨hs, hreal Z y lam T' hs (hunf.mono (min_le_right _ _) hη.le
      (min_le_right _ _)) fun i => (hpiece i).1.isOver.totallyReal, hs',
    2 * κ', fun s hs => Coefficients.cut_fst_of_ge hκ'0 hs,
    fun z _ hz => Coefficients.cut_snd_of_ge hκ'0 hz⟩
  exact hlevel Z τ y lam φ T' hpiece (hunf.mono (min_le_left _ _) hη.le (min_le_left _ _))
    (fun j z => ⟨(hφ j z).1.trans (he2.trans (min_le_left _ _)), (hφ j z).2⟩) hover
    (EndProblem.assembled_image_mem hφ' hZi fun i => (hy i).1)

/-- **Coefficients near a problem and its ends, cut off far out**, are a piece of the level above,
with the sign of the problem. -/
theorem exists_hasSign_cut {σ : ℤˣ} (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (h : P.HasSign top C Q σ) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M η : ℝ), 0 < η ∧ ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∃ t > 0, ∀ (y : Fin P.arity → ℝ) (μ κ' : ℝ) (φ : Fin P.unknowns → ℂ → Vec)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf → 0 < μ → μ ≤ t → 1 ≤ t * κ' →
        (∀ i, |y i - P.puncture i| ≤ t) →
        IsNearBy (scale X) {z | z ∉ X ∧ ‖z‖ ≤ 2 * κ' ∧ ∀ i, t ≤ ‖z - P.puncture i‖} η
          (P.frame, P.potential) T →
        (∀ i, IsNearBy (scale {-Complex.I}) {z | μ * ‖z‖ ≤ 2 * κ} η ((C i).frame, (C i).potential)
          (T.zoom (y i) μ)) →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        (∀ j, φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        let D := EndProblem.assembled φ Q (fun i => (C i).toProblem) y (fun _ => μ)
          (Coefficients.cut κ' T (top.frame, top.potential))
        D.IsComparable top P.radial ∧ D.HasSign top P.radial σ ∧ D.IsPiece N A M δ := by
  choose δc hδc hcap using fun i => (hC i).exists_hasSign_cut
  obtain ⟨⟨δ₀, hδ₀⟩, hδ₀'⟩ := Finite.exists_ge fun i => (⟨δc i, hδc i⟩ : Ioi (0 : ℝ))
  obtain ⟨δ₁, hδ₁, hlevel⟩ := exists_hasSign_cut_assembled hP htop hC hends hQ h hX
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ => ?_⟩
  choose Nc Ac Mc ηc hηc hcap using fun i =>
    hcap i δ ⟨hδ.1, (hδ.2.trans_le (min_le_left _ _)).trans_le (hδ₀' i)⟩
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le Nc
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le Ac
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le Mc
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun i => (⟨ηc i, hηc i⟩ : Ioi (0 : ℝ))
  replace hη₀ : 0 < η₀ := hη₀
  obtain ⟨N, A, M, η₁, hη₁, hlevel⟩ := hlevel δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N₀ A₀ M₀
  refine ⟨N, A, M, min η₀ (η₁ / 2), by positivity, fun κ hκ => ?_⟩
  have he0 : 0 < min η₀ (η₁ / 2) := by positivity
  have he1 : min η₀ (η₁ / 2) ≤ η₀ := min_le_left _ _
  have he2 : 2 * min η₀ (η₁ / 2) ≤ η₁ := by linarith [min_le_right η₀ (η₁ / 2)]
  generalize min η₀ (η₁ / 2) = e at he0 he1 he2
  obtain ⟨t₁, ht₁, hlevel⟩ := hlevel κ hκ
  have hκ0 := hκ.1
  have ht0 : 0 < min (t₁ / 2) κ := by positivity
  refine ⟨min (t₁ / 2) κ, ht0,
    fun y μ κ' φ T hT hT' hμ hμt hκ' hy hnear hcaps hφ hφ' => ?_⟩
  have ht1 : min (t₁ / 2) κ ≤ t₁ / 2 := min_le_left _ _
  have ht2 : min (t₁ / 2) κ ≤ κ := min_le_right _ _
  generalize min (t₁ / 2) κ = t at ht0 ht1 ht2 hμt hκ' hy hnear
  have hpiece i := hcap i (T.zoom (y i) μ) (κ / μ) ((one_le_div hμ).2 (hμt.trans ht2))
    (Coefficients.contDiff_zoom hT _ _) (Coefficients.contDiffOn_zoom hT' _ hμ.le)
    ((hcaps i).mono (fun z hz => by
      have h1 : ‖z‖ ≤ 2 * (κ / μ) := hz
      rwa [← mul_div_assoc, le_div_iff₀' hμ] at h1) le_rfl he0.le
      ((one_mul e).trans_le (he1.trans (hη₀' i))) fun z _ => (one_mul _).ge)
  let Z (i : Fin P.arity) : EndProblem :=
    let T' := Coefficients.cut (κ / μ) (T.zoom (y i) μ) ((C i).frame, (C i).potential)
    { (C i).toProblem with frame := T'.1, potential := T'.2 }
  have key := hlevel Z (fun _ => 1) y (fun _ => μ) κ' φ T hT hT'
    (hκ'.trans (mul_le_mul_of_nonneg_right (by linarith) (pos_of_mul_pos_right
      (one_pos.trans_le hκ') ht0.le).le))
    (fun i => ⟨hμ, by linarith, (hy i).trans (by linarith)⟩)
    (hnear.mono (fun z hz => ⟨hz.1, hz.2.1, fun i => by linarith [hz.2.2 i]⟩) le_rfl he0.le
      (by linarith) fun z _ => (one_mul _).ge)
    (fun i => (hcaps i).mono_inter (fun z hz => hz.1.2) one_le_two he0.le he2 fun z hz => ?_)
    (fun i => rfl) (fun i => ⟨(hpiece i).1, Even.zero,
      (hpiece i).2.1, (hpiece i).2.2.mono (hN₀ i) (hA₀ i) (hM₀ i)⟩) (fun i k => k.elim0)
    (fun j z => ⟨(hφ j z).1.trans (by linarith), (hφ j z).2⟩) hφ'
  · rw [Finset.prod_const_one, mul_one] at key
    exact key
  · have h1 : t₁ ≤ μ * ‖z‖ := hz.1.1
    have h2 : 2 ≤ ‖z‖ := le_of_mul_le_mul_left (by linarith) hμ
    have h3 := norm_sub_norm_le z (-Complex.I)
    rw [scale_singleton]
    rw [norm_neg, Complex.norm_I] at h3
    linarith

end KnotContact.DiscProblem

end
