/-
Glued problems with inserted operators are near the two levels of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledNear
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TwoLevels

/-!
# Glued problems and their levels

A problem that is glued from others is near these at their places.  When operators are put in at its
punctures at a small scale, the result is near the problems and the operators.

## Main results

* `KnotContact.DiscProblem.Gluing.exists_isUnfolded`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale scale_le)

variable {P : DiscProblem} {m : ℕ} {top : EndOperator} {E : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {X : Finset ℂ}

/-- **Glued problems with inserted operators** are near the two levels. -/
theorem Gluing.exists_isUnfolded (G : Gluing P m) (htop : top.IsFramed P.radial)
    (hE : ∀ j, (E j).IsFramed (r j)) (hinj : Function.Injective P.puncture)
    (hends : P.HasEnds top E) (hX : P.IsMarkedBy X) {C : Fin G.arity → EndOperator}
    (hC : ∀ l, ∃ v, (C l).IsFramed v)
    (hCE : ∀ l, G.source l ∉ range G.place → C l = E (G.source l)) {Y : Fin m → Finset ℂ}
    (hinj' : ∀ i, Function.Injective (G.lower i).puncture)
    (hlower : ∀ i, (G.lower i).HasEnds (E (G.place i)) fun l => C (G.index i l))
    (hY : ∀ i, (G.lower i).IsMarkedBy (Y i)) {e : ℝ} (he : 0 < e) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ η > 0, ∀ (q : Fin P.arity → ℝ)
      (lam ρ : Fin m → ℝ) (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
      (B : ℂ → Vec →L[ℝ] Vec) (φ : Fin P.unknowns → ℂ → Vec)
      (ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec), G.IsGlued X Y t η q lam ρ a F B φ ψ →
      let R := G.problem a F B φ ψ
      (∃ k', R.HasIndex k') → R.HasEnds top C → ∀ {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ),
        ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, let D := R.filled top Q (fun l => (C l).toProblem) ε
          D.IsOver top ∧ (∀ j, D.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
            G.IsUnfolded X Y C q lam a (ε ^ 2) κ t₁ e (D.frame, D.potential) := by
  choose v hv using hC
  have he8 : 0 < e / 8 := by positivity
  obtain ⟨κP, hκP, hsepP, RP, hRP, hcapP⟩ :=
    hends.exists_isNearBy_cap (fun j => (hE j).2.2.1.continuousOn) hX he8
  choose κl hκl hsepl Rl hRl hcapl using fun i =>
    (hlower i).exists_isNearBy_cap (fun l => (hv _).2.2.1.continuousOn) (hY i) he8
  choose Rt hRt htopnear using fun i => (hlower i).top.exists_isNearBy_top he8
  choose y₀ hy₀ using fun i => (hY i).1.1
  obtain ⟨x₀, hx₀⟩ := hX.1.1
  choose Bl hBl using fun i => Finite.exists_le fun l => |(G.lower i).puncture l|
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => |Bl i| + 2 * ‖y₀ i‖ + Rt i + RP + 4
  obtain ⟨⟨κ₀, hκ₀⟩, hκ₀'⟩ := Finite.exists_ge fun i => (⟨κl i, hκl i⟩ : Ioi (0 : ℝ))
  replace hκ₀ : 0 < κ₀ := hκ₀
  refine ⟨min κP (min κ₀ 1), ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩,
    fun t₁ ht₁ t ht => ?_⟩
  have hκ0 : 0 < min κP (min κ₀ 1) := by positivity
  have hκ1 : min κP (min κ₀ 1) ≤ κP := min_le_left _ _
  have hκ2 i : min κP (min κ₀ 1) ≤ κl i :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (hκ₀' i)
  have hκ3 : min κP (min κ₀ 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  generalize min κP (min κ₀ 1) = κ at hκ0 hκ1 hκ2 hκ3
  obtain ⟨ηP, hηP, hcapP⟩ := hcapP t ht.1
  choose ηl hηl hcapl using fun i => hcapl i t ht.1
  obtain ⟨⟨ηl₀, hηl₀⟩, hηl'⟩ := Finite.exists_ge fun i => (⟨ηl i, hηl i⟩ : Ioi (0 : ℝ))
  replace hηl₀ : 0 < ηl₀ := hηl₀
  have hη0 : 0 < min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) := by positivity
  refine ⟨_, hη0, fun q lam ρ a F B φ ψ h => ?_⟩
  have hη1 : min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) ≤ ηP :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hη2 i : min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) ≤ ηl i :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (hηl' i)
  have hη3 : min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) ≤ e / 8 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) ≤ min κ (t₁ / 4) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη5 : min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) ≤ (|L| + 1)⁻¹ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  generalize min (min ηP ηl₀) (min (e / 8) (min (min κ (t₁ / 4)) (|L| + 1)⁻¹)) = η at *
  rw [le_min_iff] at hη4
  have hηL : η * (|L| + 1) ≤ 1 := by
    rwa [← le_div_iff₀ (by positivity), one_div]
  intro R hR hRends n Q
  have hlam := h.pos
  have hη : 0 < η := hη0
  have hρ i : 0 < ρ i := pos_of_mul_pos_right ((hlam i).trans_le (h.lam_le i)) hη.le
  have hLρ i : (|L| + 1) * lam i ≤ ρ i := by
    refine (mul_le_mul_of_nonneg_left (h.lam_le i) (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm _ η]
    exact mul_le_of_le_one_left (hρ i).le hηL
  have hL' i : |Bl i| + 2 * ‖y₀ i‖ + Rt i + RP + 4 ≤ |L| := (hL i).trans (le_abs_self L)
  have hsep {j j'} (hj : j ≠ j') : 8 * κ ≤ |P.puncture j - P.puncture j'| := by
    have h1 := hsepP j' (P.puncture j) ((hX.2 _).2 ⟨j, rfl⟩) fun h2 =>
      hj (hinj (Complex.ofReal_injective h2))
    rw [← Complex.ofReal_sub, Complex.norm_real] at h1
    exact (mul_le_mul_of_nonneg_left hκ1 (by norm_num)).trans h1
  have ha' i l : |(a (G.index i l) - q (G.place i)) / lam i| ≤ |Bl i| + 1 := by
    have h1 := (h.lower i).abs_sub_le l
    have h2 := abs_sub_abs_le_abs_sub ((a (G.index i l) - q (G.place i)) / lam i)
      ((G.lower i).puncture l)
    linarith [hBl i l, le_abs_self (Bl i), hη4.1]
  have haq' i l : |a (G.index i l) - q (G.place i)| ≤ (|Bl i| + 1) * lam i := by
    have h1 := ha' i l
    rwa [abs_div, abs_of_pos (hlam i), div_le_iff₀ (hlam i)] at h1
  have haq l : |a l - P.puncture (G.source l)| ≤ 2 * η := by
    have h1 := h.upper.abs_sub_le (G.source l)
    by_cases hl : G.source l ∈ range G.place
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨l, rfl⟩ := (G.range_index i).superset hi.symm
      rw [← hi] at h1 ⊢
      have h2 := (haq' i l).trans ((mul_le_mul_of_nonneg_right (by
        linarith [hL' i, norm_nonneg (y₀ i), hRt i]) (hlam i).le).trans (hLρ i))
      linarith [abs_sub_le (a (G.index i l)) (q (G.place i)) (P.puncture (G.place i)),
        h.radius_le i]
    · rw [h.eq_puncture l hl] at h1
      linarith
  have hqsep {j j'} (hj : j ≠ j') : 6 * κ ≤ |q j - q j'| := by
    have h1 := abs_sub_le (P.puncture j) (q j) (P.puncture j')
    have h2 := abs_sub_le (q j) (q j') (P.puncture j')
    rw [abs_sub_comm _ (q j)] at h1
    linarith [hsep hj, h.upper.abs_sub_le j, h.upper.abs_sub_le j']
  have hasep {l j} (hj : G.source l ≠ j) : 5 * κ ≤ |a l - q j| := by
    have h1 := abs_sub_le (P.puncture (G.source l)) (a l) (P.puncture j)
    have h2 := abs_sub_le (a l) (q j) (P.puncture j)
    rw [abs_sub_comm _ (a l)] at h1
    linarith [hsep hj, h.upper.abs_sub_le j, haq l]
  have hasep' {l l'} (hl : G.source l ≠ G.source l') : 4 * κ ≤ |a l - a l'| := by
    have h1 := abs_sub_le (P.puncture (G.source l)) (a l) (P.puncture (G.source l'))
    have h2 := abs_sub_le (a l) (a l') (P.puncture (G.source l'))
    rw [abs_sub_comm _ (a l)] at h1
    linarith [hsep hl, haq l, haq l']
  have hnearP := hcapP _ q F B (h.upper.mono hη1)
  have hnearl i := hcapl i _ _ _ _ ((h.lower i).mono (hη2 i))
  obtain ⟨⟨b₀, hb₀⟩, hb₀'⟩ := Finite.exists_ge fun i => (⟨lam i, hlam i⟩ : Ioi (0 : ℝ))
  replace hb₀ : 0 < b₀ := hb₀
  obtain ⟨D₁, hD₁⟩ := Finite.exists_le fun i => ‖(q (G.place i) + lam i * y₀ i : ℂ)‖
  obtain ⟨L₁, hL₁⟩ := Finite.exists_le Rl
  obtain ⟨k', hR⟩ := hR
  have hb0 : 0 < min κ (t₁ / 2) * min b₀ 1 := by positivity
  have hb1 : min κ (t₁ / 2) * min b₀ 1 ≤ min κ (t₁ / 2) :=
    mul_le_of_le_one_right (by positivity) (min_le_right _ _)
  have hb2 i : min κ (t₁ / 2) * min b₀ 1 ≤ min κ (t₁ / 2) * lam i :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hb₀' i)) (by positivity)
  generalize min κ (t₁ / 2) * min b₀ 1 = b at hb0 hb1 hb2
  obtain ⟨ε₀, hε₀, hfill⟩ := exists_isNearBy_filled hR hRends htop hv Q hb0 he8 (max ‖x₀‖ D₁)
    (max RP L₁)
  have hε1 : 0 < min 1 (t₁ * min b₀ 1) := by positivity
  refine ⟨min ε₀ (min 1 (t₁ * min b₀ 1)), lt_min hε₀ hε1, fun ε hε => ?_⟩
  obtain ⟨hε0, hε⟩ := hε
  rw [lt_min_iff, lt_min_iff] at hε
  obtain ⟨hover, himage, hfar, hcaps⟩ := hfill ε ⟨hε0, hε.1⟩
  have hsq : ε ^ 2 ≤ t₁ * min b₀ 1 := by nlinarith
  refine ⟨hover, himage, pow_pos hε0 2,
    hsq.trans (mul_le_of_le_one_right ht₁.le (min_le_right _ _)), hlam, fun i => ?_,
    fun i => hsq.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hb₀' i)) ht₁.le),
    h.eq_puncture, fun j => (h.upper.abs_sub_le j).trans (by linarith),
    fun i l => ((h.lower i).abs_sub_le l).trans (by linarith), ?_, fun i => ?_, fun l hl => ?_,
    fun i l => ?_⟩
  · have h1 := hLρ i
    have h2 := le_mul_of_one_le_left (hlam i).le (show 1 ≤ |L| + 1 by linarith [abs_nonneg L])
    linarith [h.radius_le i]
  · refine (((isClose_iff.1 h.upper.away).mono (fun z hz => ⟨⟨fun i => ?_, fun j => ?_⟩, hz.1⟩)
      le_rfl hη.le (one_mul _).le fun z _ => (one_mul _).ge).trans
        ((hfar x₀ (le_max_left _ _)).mono (fun z hz l => ?_) le_rfl he8.le (one_mul _).le
          fun z hz => ?_) fun z _ => ?_).mono subset_rfl le_rfl (by positivity) (by linarith)
      fun z _ => (one_mul _).ge
    · have h1 := norm_sub_le_norm_sub_add_norm_sub z (q (G.place i) : ℂ) (P.puncture (G.place i))
      have h2 := h.upper.abs_sub_le (G.place i)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hz.2 (G.place i), h.radius_le i]
    · exact ht.2.le.trans (hz.2 j)
    · have h1 := norm_sub_le_norm_sub_add_norm_sub z (a l : ℂ) (P.puncture (G.source l))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      show b ≤ ‖z - a l‖
      linarith [hz.2 (G.source l), haq l, hb1.trans (min_le_right _ _)]
    · rw [one_mul]
      exact scale_le hx₀ (ne_of_mem_of_not_mem hx₀ hz.1).symm
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
  · have h1 : IsNearBy (scale (Y i)) {z | z ∉ Y i ∧ lam i * ‖z‖ ≤ 2 * κ ∧
        ∀ l, t₁ ≤ ‖z - (G.lower i).puncture l‖} (e / 2)
        ((G.lower i).frame, (G.lower i).potential)
        (Coefficients.zoom (F, B) (q (G.place i)) (lam i)) := by
      have h2 : IsNearBy (scale (Y i))
          {z | ρ i ≤ lam i * ‖z‖ ∧ lam i * ‖z‖ ≤ 2 * κ ∧ z ∉ Y i} (e / 2)
          ((G.lower i).frame, (G.lower i).potential)
          (Coefficients.zoom (F, B) (q (G.place i)) (lam i)) := by
        have h3 {z : ℂ} (hz : ρ i ≤ lam i * ‖z‖) : |L| + 1 ≤ ‖z‖ :=
          le_of_mul_le_mul_left (by linarith [hLρ i]) (hlam i)
        refine (((htopnear i).symm.mono (fun z hz => ?_) le_rfl he8.le (one_mul _).le
          fun z _ => (one_mul _).ge).trans ((hnearP (G.place i) (lam i) (hlam i)).mono
            (fun z hz => ⟨?_, ?_, fun i' => ?_⟩) le_rfl he8.le (one_mul _).le
            fun z _ => (one_mul _).ge) fun z _ => norm_nonneg z).mono subset_rfl one_le_two
          (by positivity) (by linarith) fun z hz => ?_
        · show Rt i ≤ ‖z‖
          linarith [h3 hz.1, hL' i, norm_nonneg (y₀ i), abs_nonneg (Bl i)]
        · linarith [h3 hz.1, hL' i, norm_nonneg (y₀ i), abs_nonneg (Bl i), hRt i]
        · linarith [hz.2.1]
        · have h4 : ‖(lam i * z : ℂ)‖ = lam i * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam i).le]
          by_cases hi : i' = i
          · rw [hi, add_sub_cancel_left, h4]
            exact hz.1
          · have h5 := hqsep (G.place_strictMono.injective.ne hi)
            have h6 := norm_sub_le_norm_sub_add_norm_sub (q (G.place i') : ℂ)
              (q (G.place i) + lam i * z) (q (G.place i))
            rw [add_sub_cancel_left, h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              norm_sub_rev] at h6
            linarith [hz.2.1, h.radius_le i']
        · refine (scale_le (hy₀ i) (ne_of_mem_of_not_mem (hy₀ i) hz.2.2).symm).trans ?_
          linarith [norm_sub_le z (y₀ i), h3 hz.1, hL' i, norm_nonneg (y₀ i), abs_nonneg (Bl i),
            hRt i]
      refine (((isClose_iff.1 (h.lower i).away).mono (fun z hz => hz) le_rfl hη.le
        ((one_mul η).trans_le (by linarith)) fun z _ => (one_mul _).ge).union h2).mono
        (fun z hz => ?_) le_rfl (by positivity) (one_mul _).le fun z _ => (one_mul _).ge
      exact (le_total (lam i * ‖z‖) (ρ i)).imp
        (fun h4 => ⟨⟨h4, fun l => ht.2.le.trans (hz.2.2 l)⟩, hz.1⟩) fun h4 => ⟨h4, hz.2.1, hz.1⟩
    have h2 := (hfar (q (G.place i) + lam i * y₀ i) ((hD₁ i).trans (le_max_right _ _))).zoom
      (q (G.place i)) (hlam i)
    refine (h1.trans (h2.mono (fun z hz l => ?_) le_rfl he8.le (one_mul _).le fun z hz => ?_)
      fun z _ => inv_nonneg.2 (Real.sqrt_nonneg _)).mono subset_rfl le_rfl (by positivity)
      (by linarith) fun z _ => (one_mul _).ge
    · change b ≤ ‖(q (G.place i) + lam i * z : ℂ) - a l‖
      by_cases hl : G.source l = G.place i
      · obtain ⟨l, rfl⟩ := (G.range_index i).superset hl
        have h3 := (h.lower i).abs_sub_le l
        set u := (a (G.index i l) - q (G.place i)) / lam i with hu
        have h4 : a (G.index i l) = q (G.place i) + lam i * u := by
          rw [hu, mul_div_cancel₀ _ (hlam i).ne', add_sub_cancel]
        have h5 := norm_sub_le_norm_sub_add_norm_sub z (u : ℂ) ((G.lower i).puncture l)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
        rw [h4, Complex.ofReal_add, Complex.ofReal_mul, add_sub_add_left_eq_sub, ← mul_sub,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam i).le, mul_comm]
        refine (hb2 i).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) (hlam i).le)
        linarith [hz.2.2 l]
      · have h3 := hasep hl
        have h4 := norm_sub_le_norm_sub_add_norm_sub (a l : ℂ) (q (G.place i) + lam i * z)
          (q (G.place i))
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real (lam i),
          Real.norm_of_nonneg (hlam i).le, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, norm_sub_rev] at h4
        linarith [hz.2.1, hb1.trans (min_le_left _ _)]
    · rw [one_mul, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hlam i).le, inv_mul_cancel_left₀ (hlam i).ne']
      exact scale_le (hy₀ i) (ne_of_mem_of_not_mem (hy₀ i) hz.1).symm
  · refine (hcaps l κ (fun l' hl' => ?_) ?_).mono subset_rfl le_rfl (by positivity) (by linarith)
      fun z _ => (one_mul _).ge
    · have h1 : G.source l ≠ G.source l' := fun h1 =>
        hl' ((G.existsUnique _ hl).unique h1.symm rfl)
      have h2 : 4 * κ ≤ |R.puncture l - R.puncture l'| := hasep' h1
      linarith [hb1.trans (min_le_left _ _)]
    · have h1 := hnearP (G.source l) (ε ^ 2) (by positivity)
      rw [← hCE l hl, h.eq_puncture l hl] at h1
      refine h1.mono (fun z hz => ⟨?_, ?_, fun i => ?_⟩) le_rfl he8.le (one_mul _).le
        fun z _ => (one_mul _).ge
      · exact (le_max_left _ _).trans hz.1
      · exact hz.2.trans (by linarith)
      · have h2 : 5 * κ ≤ |a l - q (G.place i)| := hasep fun h2 => hl ⟨i, h2.symm⟩
        have h3 := norm_sub_le_norm_sub_add_norm_sub (a l : ℂ) (a l + (ε ^ 2 : ℝ) * z)
          (q (G.place i))
        rw [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real (ε ^ 2),
          Real.norm_of_nonneg (by positivity), ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at h3
        linarith [hz.2, h.radius_le i]
  · refine (hcaps (G.index i l) (κ * lam i) (fun l' hl' => ?_) ?_).mono (fun z hz => ?_) le_rfl
      (by positivity) (by linarith) fun z _ => (one_mul _).ge
    · change 2 * (κ * lam i) + b ≤ |a (G.index i l) - a l'|
      have h1 : lam i ≤ 1 := by
        have h1 := hLρ i
        have h2 := le_mul_of_one_le_left (hlam i).le (show 1 ≤ |L| + 1 by linarith [abs_nonneg L])
        linarith [h.radius_le i]
      by_cases hl : G.source l' = G.place i
      · obtain ⟨l', rfl⟩ := (G.range_index i).superset hl
        have h2 := hsepl i l' ((G.lower i).puncture l) (((hY i).2 _).2 ⟨l, rfl⟩) fun h2 =>
          hl' (congrArg _ (hinj' i (Complex.ofReal_injective h2)).symm)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
        have h3 := (h.lower i).abs_sub_le l
        have h4 := (h.lower i).abs_sub_le l'
        set u := (a (G.index i l) - q (G.place i)) / lam i with hu
        set u' := (a (G.index i l') - q (G.place i)) / lam i with hu'
        have h5 : a (G.index i l) - a (G.index i l') = lam i * (u - u') := by
          rw [hu, hu', mul_sub, mul_div_cancel₀ _ (hlam i).ne', mul_div_cancel₀ _ (hlam i).ne']
          ring
        have h6 : 6 * κ ≤ |u - u'| := by
          have h7 := abs_sub_le ((G.lower i).puncture l) u ((G.lower i).puncture l')
          have h8 := abs_sub_le u u' ((G.lower i).puncture l')
          rw [abs_sub_comm _ u] at h7
          linarith [hκ2 i]
        rw [h5, abs_mul, abs_of_pos (hlam i)]
        have h7 := mul_le_mul_of_nonneg_left h6 (hlam i).le
        have h8 := (hb2 i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hlam i).le)
        nlinarith [mul_pos hκ0 (hlam i)]
      · have h2 : 4 * κ ≤ |a (G.index i l) - a l'| := hasep' (by
          rw [G.source_index]
          exact Ne.symm hl)
        have h3 := mul_le_of_le_one_right hκ0.le h1
        linarith [hb1.trans (min_le_left _ _)]
    · have h1 := hnearl i l (ε ^ 2 / lam i) (div_pos (by positivity) (hlam i))
      have h2 := Coefficients.zoom_zoom (F, B) (q (G.place i)) (lam i)
        ((a (G.index i l) - q (G.place i)) / lam i) (ε ^ 2 / lam i)
      rw [mul_div_cancel₀ _ (hlam i).ne', mul_div_cancel₀ _ (hlam i).ne', add_sub_cancel] at h2
      refine (h2 ▸ h1).mono (fun z hz => ⟨?_, ?_, ?_⟩) le_rfl he8.le (one_mul _).le
        fun z _ => (one_mul _).ge
      · exact ((hL₁ i).trans (le_max_right _ _)).trans hz.1
      · have h3 := hz.2
        rw [div_mul_eq_mul_div, div_le_iff₀ (hlam i)]
        nlinarith [hκ2 i, hlam i]
      · refine le_trans ?_ (hLρ i)
        rw [mul_comm (|L| + 1)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hlam i).le
        have h3 : ε ^ 2 / lam i * ‖z‖ ≤ 2 * κ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (hlam i)]
          linarith [hz.2]
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (div_nonneg (by positivity) (hlam i).le)]
        linarith [ha' i l, hL' i, norm_nonneg (y₀ i), hRt i]
    · have h1 : ε ^ 2 * ‖z‖ ≤ 2 * κ * lam i := hz
      rwa [mul_assoc] at h1

end KnotContact.DiscProblem

end
