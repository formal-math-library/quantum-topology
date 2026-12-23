/-
Stars of framed linear problems are framed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Admissible
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarPatches

/-!
# Stars are framed

Linear problems with one end are put in at the punctures of a framed problem, at small scales.  If
they are invertible with their equations, so is the star, and the bounds do not see the scales.

## Main results

* `KnotContact.DiscProblem.exists_isPiece_of_contDiff`,
  `KnotContact.DiscProblem.exists_isPiece_of_isStar`
-/

open Set
open scoped ENNReal ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open Gluing (endWeight)
open ScaledHalfPlane (BorderedOperator scale weightRatio)

section

variable {P : DiscProblem} {X : Finset ℂ} {n N : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
  {Z : Fin P.arity → EndProblem} {y lam ρ : Fin P.arity → ℝ} {Λ η δ A M : ℝ} {R : EndProblem}
  {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
  {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations}
  {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)} {Y : Fin P.arity → Finset ℂ}
  {g : ∀ i, Fin (Z i).equations → ℂ →₀ (Vec →L[ℝ] ℝ)}

/-- The number of elements of a finite sum of finite orders. -/
private theorem card_le_of_orderIso {k m r : ℕ} {u : Fin k → ℕ}
    (e : Fin m ⊕ₗ (Σₗ i, Fin (u i)) ≃o Fin r) (hu : ∀ i, u i ≤ N) : r ≤ m + k * N := by
  have h := Fintype.card_congr (((Equiv.sumCongr (.refl _) toLex).trans toLex).trans e.toEquiv)
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  refine Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ N fun i _ => ?_).trans_eq (by simp)) m
  rw [Fintype.card_fin]
  exact hu i

/-- A star is a piece if its operator is invertible. -/
private theorem IsStar.isPiece (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ)
    (hf : ∀ i, Q i = fun ξ => (f i).sum fun z ℓ => ℓ (ξ z))
    (hg : ∀ i j ξ, (Z i).form j ξ = (g i j).sum fun z ℓ => ℓ (ξ z))
    {a : ∀ i, Fin (Z i).unknowns → ℝ} {b : ∀ i, Fin (Z i).equations → ℝ} (ha : ∀ i j, 0 < a i j)
    (hb : ∀ i j, 0 < b i j)
    {T : BorderedOperator 3 (Fin P.unknowns ⊕ Σ i, Fin (Z i).unknowns)
      (Fin n ⊕ Σ i, Fin (Z i).equations)}
    (hT : T = starOperator X δ f (starPieces Y δ (fun i j => a i j • (Z i).image j)
      (fun i j => b i j • g i j) y lam) R eU)
    (hX' : ∀ x ∈ T.marks, x.im < 0 ∧ ‖x‖ ≤ A) (hF : IsTameFrame T.marks A R.frame)
    (hb' : T.HasBorderIn (Metric.ball 0 A)) (hu : R.unknowns ≤ N) (hq : R.equations ≤ N)
    (hA : T.IsAdmissible N A) (hM : T.IsInvertible M) : R.IsPiece N A M δ := by
  let eU' : Fin R.unknowns ≃ Fin P.unknowns ⊕ (Σ i, Fin (Z i).unknowns) :=
    (((Equiv.sumCongr (.refl _) toLex).trans toLex).trans eU.toEquiv).symm
  let eQ' : Fin R.equations ≃ Fin n ⊕ (Σ i, Fin (Z i).equations) :=
    (((Equiv.sumCongr (.refl _) toLex).trans toLex).trans eQ.toEquiv).symm
  let a' : Fin P.unknowns ⊕ (Σ i, Fin (Z i).unknowns) → ℝ :=
    Sum.elim 1 fun k => lam k.1 ^ δ * a k.1 k.2
  let b' : Fin n ⊕ (Σ i, Fin (Z i).equations) → ℝ :=
    Sum.elim 1 fun k => (lam k.1 ^ δ)⁻¹ * b k.1 k.2
  let g' : Fin n ⊕ (Σ i, Fin (Z i).equations) → ℂ →₀ (Vec →L[ℝ] ℝ) :=
    Sum.elim f fun k => (g k.1 k.2).mapDomain fun z : ℂ => lam k.1 * z + y k.1
  have ha' : ∀ j, 0 < a' j := by
    rintro (j | j)
    exacts [one_pos, mul_pos (Real.rpow_pos_of_pos (h.lam_pos _) _) (ha _ _)]
  have hb₁ : ∀ j, 0 < b' j := by
    rintro (j | j)
    exacts [one_pos, mul_pos (inv_pos.2 (Real.rpow_pos_of_pos (h.lam_pos _) _)) (hb _ _)]
  have hva : ∀ j, T.vector j = a' j • R.image (eU'.symm j) := by
    subst hT
    rintro (j | j)
    · exact (one_smul ℝ _).symm
    · ext1 z
      refine Eq.trans ?_ (congrArg (a' (.inr j) • ·) (h.image_eq j.1 j.2 z).symm)
      change (lam j.1 ^ δ * (lam j.1)⁻¹) • a j.1 j.2 • (Z j.1).image j.2 _ =
        (lam j.1 ^ δ * a j.1 j.2) • (lam j.1)⁻¹ • (Z j.1).image j.2 _
      rw [smul_smul, smul_smul, mul_right_comm]
  have hgb : ∀ i, T.form i = b' i • g' i := by
    subst hT
    rintro (j | j)
    · exact (one_smul ℝ _).symm
    · change (lam j.1 ^ δ)⁻¹ • (b j.1 j.2 • g j.1 j.2).mapDomain _ = _ • _
      rw [Finsupp.mapDomain_smul, smul_smul]
      rfl
  have hgf : ∀ i ξ, R.form (eQ'.symm i) ξ = (g' i).sum fun z ℓ => ℓ (ξ z) := by
    rintro (i | i) ξ
    · exact (h.form_eq i ξ).trans (congrFun (hf i) ξ)
    · refine (h.form_eq_piece i.1 i.2 ξ).trans ((hg i.1 i.2 _).trans ?_)
      refine Eq.trans ?_ (Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl).symm
      simp only [add_comm]
  refine ⟨hu, hq, T.marks, fun i => g' (eQ' i), fun j => a' (eU' j), fun i => b' (eQ' i), hX', hF,
    fun j => ha' _, fun i => hb₁ _, fun j z hz hzA => ?_, fun i z hz => ?_, fun i ξ => ?_, ?_⟩
  · have h₁ := hb'.1 (eU' j) z hz fun h' => hzA.not_gt (mem_ball_zero_iff.1 h')
    rw [hva, eU'.symm_apply_apply, Pi.smul_apply] at h₁
    exact (smul_eq_zero.1 h₁).resolve_left (ha' _).ne'
  · have h₁ : z ∈ (T.form (eQ' i)).support := by
      rwa [hgb, Finsupp.support_smul_eq (hb₁ _).ne']
    exact ⟨(hA.form_mem _ z h₁).1, (mem_ball_zero_iff.1 (hb'.2 _ h₁)).le⟩
  · exact (congrArg (R.form · ξ) (eQ'.symm_apply_apply i).symm).trans (hgf _ ξ)
  · have h₁ : (⟨T.marks, endWeight T.marks δ 0, fun s => (R.frame s).range, R.potential,
        fun j => a' (eU' j) • R.image j, fun i => b' (eQ' i) • g' (eQ' i)⟩ :
          BorderedOperator 3 (Fin R.unknowns) (Fin R.equations)) = T.reindex eU' eQ' := by
      have h₂ : T.vector ∘ eU' = fun j => a' (eU' j) • R.image j := funext fun j =>
        (hva _).trans (by rw [eU'.symm_apply_apply])
      have h₃ : T.form ∘ eQ' = fun i => b' (eQ' i) • g' (eQ' i) := funext fun i => hgb _
      rw [BorderedOperator.reindex, h₂, h₃, hT]
      rfl
    exact h₁ ▸ ⟨hA.reindex eU' eQ', hM.reindex eU' eQ'⟩

end

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}

/-- **Stars are framed** when their parts are, and smooth.  The bounds do not depend on the
scales. -/
theorem exists_isPiece_of_contDiff (hP : P.HasIndex k) (hends : P.HasEnds top C)
    {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : P.IsFramedBy Q) {X : Finset ℂ} (hX : P.IsMarkedBy X)
    (htop : ∃ R : EndProblem, R.IsOver top) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (Λ η : ℝ) (N' : ℕ) (A' M' : ℝ), 0 < η ∧
      ∀ (Z : Fin P.arity → EndProblem) (y lam ρ : Fin P.arity → ℝ) (R : EndProblem)
        (eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns)
        (eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations),
        (∀ i, (Z i).IsOver (C i) ∧ (Z i).IsPiece N A M δ) → ContDiff ℝ ∞ R.frame →
        ContDiffOn ℝ ∞ R.potential upperHalf →
        (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        P.IsStar X Q Z y lam ρ Λ η R eU eQ → R.IsPiece N' A' M' δ := by
  have hQ' : ∀ i, Q i ∈ discForms P.puncture := hQ.2.1
  choose f hf hQf using fun i => exists_finsupp_of_mem_discForms (hQ' i)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hP.isFramedBy_iff hX
  obtain ⟨δ₂, hδ₂, h₂⟩ := hP.exists_isAdmissible hX
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun δ hδ N A M => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ
  obtain ⟨hδ, hδ', hδ₁', hδ₂'⟩ := hδ
  obtain ⟨M₀, hM₀⟩ := (h₁ δ ⟨hδ, hδ₁'⟩ n f hf).1 (by rwa [show Q = _ from funext hQf] at hQ)
  obtain ⟨C₀, hC₀⟩ := h₂ δ ⟨hδ, hδ₂'⟩ f hf
  by_cases hc : ∀ i, ∃ Z : EndProblem, Z.IsOver (C i)
  swap
  · exact ⟨0, 1, 0, 0, 0, one_pos, fun Z _ _ _ _ _ _ hZ _ _ _ _ =>
      (hc fun i => ⟨Z i, (hZ i).1⟩).elim⟩
  obtain ⟨A₀, hA₀⟩ := hends.exists_isTameFrame hX htop hc
  obtain ⟨K, d, hd, B, hB, hK⟩ := hends.exists_isCentre hX δ hf
  have hinj : Function.Injective P.puncture := by
    obtain ⟨-, -, Φ, T, m, hΦ, -⟩ := hP
    exact hΦ.injective_puncture
  set N₁ := X.card + P.unknowns + n + P.arity * N
  have hN : X.card + P.arity * N ≤ N₁ := by lia
  have hκ : 1 ≤ weightRatio N₁ δ :=
    ScaledHalfPlane.one_le_weightRatio (hX.1.1.card_pos.trans_le (by lia)) hδ.le
  replace hC₀ := hC₀.mono (show X.card ≤ N₁ by lia) le_rfl
  obtain ⟨c, hc₁, hp⟩ := exists_isPatched hX hinj hA₀ hK hd hB hδ.le hC₀ hN A
  obtain ⟨L, hL, η₁, hη₁, C', M', hF⟩ := BorderedOperator.exists_isInvertible_of_isPatched
    (Fin P.arity) (Fin P.unknowns) (Fin n) 3 N₁ N (max C₀ A) (max M₀ M) hκ
  have hD : 0 < c + 4 * |A₀| := by positivity
  set η := min η₁ 1 / (c + 4 * |A₀|)
  have hη : 0 < η := div_pos (lt_min hη₁ one_pos) hD
  have hη' {t : ℝ} (ht : t ≤ c + 4 * |A₀|) : t * η ≤ min η₁ 1 :=
    (mul_le_mul_of_nonneg_right ht hη.le).trans_eq (mul_div_cancel₀ _ hD.ne')
  set A' := d⁻¹ + 2 + weightRatio N₁ δ * (2 * |A₀| + |A| + 1) + |C'|
  refine ⟨L + (2 * max A 1 + 4 * d⁻¹), η, N₁, A', M', hη,
    fun Z y lam ρ R eU eQ hZ hRF hRB hRi h => ?_⟩
  have hZ' := fun i => (hZ i).2
  simp only [EndProblem.IsPiece] at hZ'
  choose hu hq Y g a b hY hF' ha hb hi hg hgf hA hM using hZ'
  have hd' : 0 < d⁻¹ := inv_pos.2 hd
  have hA₁ : 0 ≤ max A 1 := zero_le_one.trans (le_max_right _ _)
  have hE := (lt_add_one _).le.trans (Real.add_one_le_exp (2 * max A 1 + 4 * d⁻¹))
  have hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp (L + (2 * max A 1 + 4 * d⁻¹)) := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos L).le
  have hΛd : 4 * Real.exp L ≤ d * Real.exp (L + (2 * max A 1 + 4 * d⁻¹)) := by
    rw [Real.exp_add, mul_left_comm, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos L).le
    rw [← div_le_iff₀' hd, div_eq_mul_inv]
    linarith
  have hY' (i : Fin P.arity) : (Y i).Nonempty ∧ (Y i).card ≤ N ∧ ∀ x ∈ Y i, x.im < 0 ∧ ‖x‖ ≤ A :=
    ⟨(hA i).isMarking.1, (hA i).card_le, hY i⟩
  have hRc (j : Fin R.unknowns) : ContinuousOn (R.image j) upperHalf :=
    puncturedHalf_elim0 ▸ (hRi j).2.1.continuousOn
  have hbd (i : Fin P.arity) : ((Z i).bordered (Y i) δ (fun j => a i j • (Z i).image j)
      fun j => b i j • g i j).HasBorderIn (Metric.closedBall 0 A) :=
    ⟨fun j z hz hzA => (congrArg (a i j • ·) (hi i j z hz (not_le.1 fun h' =>
      hzA (mem_closedBall_zero_iff.2 h')).le)).trans (smul_zero _), fun j z hz =>
        mem_closedBall_zero_iff.2 (hg i j z (Finsupp.support_smul hz)).2⟩
  have hpat := (hp h hη.le hL hΛ hΛd hRF hRc hY' hbd).mono le_rfl
    ((hη' (by linarith [abs_nonneg A₀])).trans (min_le_left _ _))
  set S := starPieces Y δ (fun i j => a i j • (Z i).image j) (fun i j => b i j • g i j) y lam
  set T := starOperator X δ f S R eU
  have hm : ∀ x ∈ T.marks, x.im < 0 ∧ ‖x‖ ≤ d⁻¹ + 1 := h.im_neg_and_norm_le hX hK hL hΛ hY
  have hT : ScaledHalfPlane.IsMarking T.marks :=
    ⟨ScaledHalfPlane.replacedPoints_nonempty hX.1.1 fun i => (hY' i).1.image _,
      fun x hx => (hm x hx).1.le⟩
  have hw : ScaledHalfPlane.IsWeight T.marks 1 T.weight := by
    have h₃ : T.weight = fun z => scale T.marks z ^ (-δ) := funext fun z => by
      change endWeight T.marks δ 0 z = _
      rw [endWeight, Real.rpow_zero, mul_one]
    rw [h₃]
    exact ((ScaledHalfPlane.isWeight_scale hT).rpow (-δ)).mono (by
      rw [abs_neg, abs_of_pos hδ, mul_one]
      exact hδ'.le)
  have hS (i : Fin P.arity) : (S i).IsAdmissible N₁ (max C₀ A) :=
    ((hA i).placed (y i) (h.lam_pos i) (Real.rpow_pos_of_pos (h.lam_pos i) δ)).mono
      (by nlinarith [i.pos]) (le_max_right _ _)
  have hSM (i : Fin P.arity) : (S i).IsInvertible (max M₀ M) :=
    ((hM i).placed (hA i) (y i) (h.lam_pos i) (Real.rpow_pos_of_pos (h.lam_pos i) δ)).mono
      (le_max_right _ _)
  have hTv : ∀ j, ContinuousOn (T.vector j) upperHalf := by
    rintro (j | ⟨i, j⟩)
    · exact hRc _
    · exact ((hS i).continuousOn_vector j).mono fun z hz => ⟨hz, fun h' =>
        (hm z (ScaledHalfPlane.mem_replacedPoints.2 (.inr ⟨i, h'⟩))).1.not_ge hz⟩
  obtain ⟨hadm, hinv⟩ := hF (fun i => ⟨hu i, hq i⟩) hpat (hC₀.mono le_rfl (le_max_left _ _))
    (hM₀.mono (le_max_left _ _)) (fun i => ⟨hS i, hSM i⟩) hT
    (fun z hz hz' => (hm z hz).1.not_ge hz') (card_marks_starOperator_le (fun i => (hY' i).2.1) hN)
    hw hRB.continuousOn hTv
  have hB' : 0 ≤ weightRatio N₁ δ * (2 * |A₀| + |A| + 1) := by positivity
  have hC' := le_abs_self C'
  have hC'' := abs_nonneg C'
  have hη₂ : 4 * A₀ * η ≤ 1 := (hη' (by linarith [le_abs_self A₀])).trans (min_le_right _ _)
  have hη₃ : η ≤ 1 := (one_mul η).symm.trans_le
    ((hη' (by linarith [abs_nonneg A₀])).trans (min_le_right _ _))
  have hF₁ := h.isTameFrame_starOperator (f := f) (v := fun i j => a i j • (Z i).image j)
    (g := fun i j => b i j • g i j) hX hinj hA₀ hK hd hδ.le hN hη.le hη₃ hη₂ hL hΛ hΛd
      hRF hF' hY'
  refine h.isPiece hQf hgf ha hb rfl (fun x hx => ⟨(hm x hx).1, (hm x hx).2.trans ?_⟩)
    (hF₁.mono ?_) ((h.hasBorderIn_starOperator hX hK hL.le (by linarith)
      hpat.hasBorderIn_piece).mono (Metric.ball_subset_ball ?_)) ?_ ?_ (hadm.mono le_rfl ?_) hinv
  · linarith
  · linarith
  · linarith
  · exact (card_le_of_orderIso eU hu).trans (by lia)
  · exact (card_le_of_orderIso eQ hq).trans (by lia)
  · linarith

/-- **Stars are framed** when their parts are.  The bounds do not depend on the scales. -/
theorem exists_isPiece_of_isStar (hP : P.HasIndex k) (hends : P.HasEnds top C)
    {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : P.IsFramedBy Q) {X : Finset ℂ} (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (Λ η : ℝ) (N' : ℕ) (A' M' : ℝ), 0 < η ∧
      ∀ (Z : Fin P.arity → EndProblem) (y lam ρ : Fin P.arity → ℝ) (R : EndProblem)
        (eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns)
        (eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations),
        (∀ i, (Z i).IsOver (C i) ∧ (Z i).IsPiece N A M δ) → R.IsOver top →
        (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        P.IsStar X Q Z y lam ρ Λ η R eU eQ → R.IsPiece N' A' M' δ := by
  by_cases htop : ∃ R : EndProblem, R.IsOver top
  · obtain ⟨δ₀, hδ₀, h⟩ := exists_isPiece_of_contDiff hP hends hQ hX htop
    refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
    obtain ⟨Λ, η, N', A', M', hη, h⟩ := h δ hδ N A M
    exact ⟨Λ, η, N', A', M', hη, fun Z y lam ρ R eU eQ hZ hR =>
      h Z y lam ρ R eU eQ hZ hR.contDiff_frame hR.contDiffOn_potential⟩
  · exact ⟨1, one_pos, fun _ _ _ _ _ => ⟨0, 1, 0, 0, 0, one_pos, fun _ _ _ _ R _ _ _ hR =>
      (htop ⟨R, hR⟩).elim⟩⟩

end KnotContact.DiscProblem

end
