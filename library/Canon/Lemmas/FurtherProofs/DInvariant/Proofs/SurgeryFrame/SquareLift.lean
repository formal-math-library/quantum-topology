import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Basic

/-!
# Lifts on the unit square

A map of the torus to space without zeros has a lift to spinors on the unit square.  When the map is
never opposite to the chords of a closed curve, its sign is found along the diagonal: the spinors at
`(s, t)` and `(t, s)` have a determinant without zeros on the triangle above the diagonal, and the
two sides of the triangle have the same values up to the factors of the lift.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.exists_isSquareLift`: lifts exist.
* `FurtherProofs.DInvariant.SurgeryFrame.IsSquareLift.swap`: the opposite vectors with exchanged
  variables have the same sign.
* `FurtherProofs.DInvariant.SurgeryFrame.IsSquareLift.exists_root_diagonal`: the parity of a
  closed curve. -/

open Set Function PoleDegree FloerAnalysis.SpinClass ComplexConjugate

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

open FurtherProofs.DInvariant

/-! ### Square roots -/

/-- Functions without zeros have continuous square roots on simply connected spaces. -/
theorem exists_continuous_sqrt {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → ℂ} (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ q : A → ℂ, Continuous q ∧ ∀ a, q a ≠ 0 ∧ q a ^ 2 = f a := by
  obtain ⟨l, hl, he⟩ := CircleLog.exists_continuous_log f hf h0
  refine ⟨fun a => Complex.exp (l a / 2), by fun_prop, fun a => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  rw [← Complex.exp_nat_mul, ← he a]
  congr 1
  push_cast
  ring

/-- Two lifts of one path differ by the square of a continuous function. -/
theorem exists_factor_sq {v : ℝ → ℝ × ℂ} {s s' : ℝ → ℂ × ℂ} (hs : ContinuousOn s (Icc 0 1))
    (hs' : ContinuousOn s' (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 ∧ IsSpinor (v t) (s t) ∧ s t ≠ 0)
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, IsSpinor (v t) (s' t) ∧ s' t ≠ 0) :
    ∃ α : ℝ → ℂ, Continuous α ∧ ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 ∧ s' t = α t ^ 2 • s t := by
  have he : ∀ t ∈ Icc (0 : ℝ) 1, s' t = EulerVect.spinorFactor (s t) (s' t) • s t := fun t ht =>
    EulerVect.eq_spinorFactor (h t ht).1 (h t ht).2.1 (h t ht).2.2 (h' t ht).1
  have hP : ∀ t, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => Subtype.prop _
  obtain ⟨α, hα, hαs⟩ := exists_continuous_sqrt
    ((EulerVect.continuousOn_spinorFactor hs hs' fun t ht => (h t ht).2.2).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) hP)
    fun t e => (h' _ (hP t)).2 ((he _ (hP t)).trans ((congrArg (· • _) e).trans (zero_smul _ _)))
  refine ⟨α, hα, fun t ht => ⟨(hαs t).1, ?_⟩⟩
  rw [(hαs t).2]
  simpa [projIcc_of_mem zero_le_one ht] using he t ht

/-! ### Lifts -/

/-- Maps of the torus to space without zeros have lifts on the unit square. -/
theorem exists_isSquareLift {V : ℝ × ℝ → ℝ × ℂ} (hV : ContinuousOn V (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, V p ≠ 0)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, V (1, t) = V (0, t))
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, V (s, 1) = V (s, 0)) : ∃ S α β ν, IsSquareLift V S α β ν := by
  have hP : ∀ t, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => Subtype.prop _
  obtain ⟨s, hs, hsx⟩ := exists_spinor
    (fun x => V (x.1, projIcc (0 : ℝ) 1 zero_le_one x.2.re))
    (hV.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_projIcc.comp (Complex.continuous_re.comp continuous_snd)))).continuousOn
      fun x hx => ⟨hx.1, hP _⟩) fun x hx => h0 _ ⟨hx.1, hP _⟩
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ((p.1, (p.2 : ℂ)) : ℝ × ℂ) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 := fun p hp =>
    ⟨hp.1, by simpa [abs_of_nonneg hp.2.1] using hp.2.2⟩
  have hS : ContinuousOn (fun p : ℝ × ℝ => s (p.1, (p.2 : ℂ))) (Icc 0 1 ×ˢ Icc 0 1) :=
    hs.comp (Continuous.continuousOn (by fun_prop)) hmem
  have hSx : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      V p ≠ 0 ∧ IsSpinor (V p) (s (p.1, (p.2 : ℂ))) ∧ s (p.1, (p.2 : ℂ)) ≠ 0 := fun p hp =>
    ⟨h0 p hp, by simpa [projIcc_of_mem zero_le_one hp.2] using hsx _ (hmem p hp)⟩
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨α, hα, hαs⟩ := exists_factor_sq (v := fun t => V (0, t)) (s := fun t => s (0, (t : ℂ)))
    (s' := fun t => s (1, (t : ℂ)))
    (hS.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht => ⟨z, ht⟩)
    (hS.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨o, ht⟩)
    (fun t ht => hSx (0, t) ⟨z, ht⟩) fun t ht => hl t ht ▸ (hSx (1, t) ⟨o, ht⟩).2
  obtain ⟨β, hβ, hβs⟩ := exists_factor_sq (v := fun t => V (t, 0))
    (s := fun t => s (t, ((0 : ℝ) : ℂ))) (s' := fun t => s (t, ((1 : ℝ) : ℂ)))
    (hS.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, z⟩)
    (hS.comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop) fun t ht => ⟨ht, o⟩)
    (fun t ht => hSx (t, 0) ⟨ht, z⟩) fun t ht => hr t ht ▸ (hSx (t, 1) ⟨ht, o⟩).2
  have key : (β 1 * α 0) ^ 2 = (α 1 * β 0) ^ 2 := by
    have e := (hβs 1 o).2.symm.trans (hαs 1 o).2
    rw [(hαs 0 z).2, (hβs 0 z).2, smul_smul, smul_smul] at e
    linear_combination smul_left_injective ℂ (hSx (0, 0) ⟨z, z⟩).2.2 e
  obtain ⟨ν, hν, hc⟩ : ∃ ν : ℂ, (ν = 1 ∨ ν = -1) ∧ β 1 * α 0 = ν * (α 1 * β 0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 key with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, neg_one_mul]⟩
  exact ⟨fun p => s (p.1, (p.2 : ℂ)), α, β, ν, hS, hSx, hα, hβ, hαs, hβs, hν, hc⟩

/-- The sign is the same for the opposite vectors with the variables exchanged. -/
theorem IsSquareLift.swap {V : ℝ × ℝ → ℝ × ℂ} {S : ℝ × ℝ → ℂ × ℂ} {α β : ℝ → ℂ} {ν : ℂ}
    (h : IsSquareLift V S α β ν) :
    IsSquareLift (fun p => -V (p.2, p.1)) (fun p => (-conj (S (p.2, p.1)).2, conj (S (p.2, p.1)).1))
      (fun s => conj (β s)) (fun t => conj (α t)) ν where
  continuousOn := by
    have hS : ContinuousOn (fun p : ℝ × ℝ => S (p.2, p.1)) (Icc 0 1 ×ˢ Icc 0 1) :=
      h.continuousOn.comp (by fun_prop) fun p hp => ⟨hp.2, hp.1⟩
    exact (Complex.continuous_conj.comp_continuousOn hS.snd).neg.prodMk
      (Complex.continuous_conj.comp_continuousOn hS.fst)
  isSpinor p hp := by
    obtain ⟨h0, h1, h2⟩ := h.isSpinor (p.2, p.1) ⟨hp.2, hp.1⟩
    refine ⟨neg_ne_zero.2 h0, ?_, fun e => h2 ?_⟩
    · have e1 := congrArg conj h1.1
      have e2 := congrArg conj h1.2
      have hl : len (-V (p.2, p.1)) = len (V (p.2, p.1)) := by simp [len]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at e1 e2
      unfold IsSpinor
      rw [hl]
      simp only [Prod.fst_neg, Prod.snd_neg, map_neg]
      push_cast at e1 e2 ⊢
      exact ⟨by linear_combination -e2, by linear_combination e1⟩
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      exact Prod.ext (by simpa using e2) (by simpa using e1)
  continuous_left := Complex.continuous_conj.comp h.continuous_right
  continuous_right := Complex.continuous_conj.comp h.continuous_left
  left t ht := ⟨by simpa using (h.right t ht).1, by
    dsimp only
    rw [(h.right t ht).2]
    simp [Prod.smul_def]⟩
  right t ht := ⟨by simpa using (h.left t ht).1, by
    dsimp only
    rw [(h.left t ht).2]
    simp [Prod.smul_def]⟩
  sign := h.sign
  corner := by
    have e := congrArg conj h.corner
    rcases h.sign with rfl | rfl
    · simp only [map_mul, one_mul] at e ⊢
      exact e.symm
    · simp only [map_mul, map_neg, neg_mul, one_mul] at e ⊢
      linear_combination e

/-! ### The parity -/

/-- Vectors with a common spinor have the same direction. -/
theorem eq_smul_of_isSpinor {v w : ℝ × ℂ} {s : ℂ × ℂ} (hw : w ≠ 0) (h : IsSpinor v s)
    (h' : IsSpinor w s) (hs : s ≠ 0) : v = (len v / len w) • w := by
  have hN := sum_conj_ne_zero hs
  have hl : (len w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos hw).ne'
  obtain ⟨a1, a2⟩ := h.eq
  obtain ⟨b1, b2⟩ := h'.eq
  refine Prod.ext (Complex.ofReal_injective ?_) ?_
  · rw [Prod.smul_fst, smul_eq_mul]
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hl]
    refine mul_right_cancel₀ hN ?_
    linear_combination (len w : ℂ) * a1 - (len v : ℂ) * b1
  · rw [Prod.smul_snd, Complex.real_smul]
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hl]
    refine mul_right_cancel₀ hN ?_
    linear_combination (len w : ℂ) * a2 - (len v : ℂ) * b2

/-- The determinant of `A` and the projection of `B` to the spinors of `-g`. -/
def pairing (g : ℝ × ℂ) (A B : ℂ × ℂ) : ℂ :=
  A.1 * (project (-g) B).2 - A.2 * (project (-g) B).1

/-- The determinant written out. -/
theorem pairing_eq (g : ℝ × ℂ) (A B : ℂ × ℂ) :
    pairing g A B = A.1 * (((len g + g.1 : ℝ) : ℂ) * B.2 - g.2 * B.1) -
      A.2 * (((len g - g.1 : ℝ) : ℂ) * B.1 - conj g.2 * B.2) := by
  have hl : len (-g) = len g := by simp [len]
  simp only [pairing, project, hl, Prod.fst_neg, Prod.snd_neg, map_neg]
  push_cast
  ring

/-- The determinant is continuous. -/
theorem continuous_pairing {X : Type*} [TopologicalSpace X] {g : X → ℝ × ℂ} {A B : X → ℂ × ℂ}
    (hg : Continuous g) (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => pairing (g x) (A x) (B x) := by
  have hl : Continuous fun x => len (g x) := continuous_len.comp hg
  simp only [pairing_eq]
  fun_prop

/-- The determinant has no zeros if the vector of `A` is not opposite to `g` and the vector of `B`
does not have the direction of `g`. -/
theorem pairing_ne_zero {g v w : ℝ × ℂ} {A B : ℂ × ℂ} (hg : g ≠ 0) (hA : IsSpinor v A)
    (hA0 : A ≠ 0) (hB : IsSpinor w B) (hB0 : B ≠ 0) (hv : ∀ c : ℝ, 0 ≤ c → v ≠ -(c • g))
    (hw : ∀ c : ℝ, 0 ≤ c → w ≠ c • g) : pairing g A B ≠ 0 := by
  intro e
  rcases eq_or_ne (project (-g) B) 0 with h0 | h0
  · have hl : len (-g) = len g := by simp [len]
    have e1 := congrArg Prod.fst h0
    have e2 := congrArg Prod.snd h0
    simp only [project, hl, Prod.fst_neg, Prod.snd_neg, map_neg, Prod.fst_zero, Prod.snd_zero]
      at e1 e2
    push_cast at e1 e2
    refine hw _ (div_nonneg (Real.sqrt_nonneg _) (len_pos hg).le)
      (eq_smul_of_isSpinor hg hB ⟨?_, ?_⟩ hB0)
    · push_cast
      linear_combination -e1
    · push_cast
      linear_combination -e2
  · obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, A = (μ * (project (-g) B).1, μ * (project (-g) B).2) := by
      unfold pairing at e
      generalize project (-g) B = y at e h0
      rcases eq_or_ne y.1 0 with h1 | h1
      · have h2 : y.2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
        refine ⟨A.2 / y.2, Prod.ext ?_ ?_⟩
        · rw [h1] at e ⊢
          simpa [h2] using e
        · exact (div_mul_cancel₀ _ h2).symm
      · refine ⟨A.1 / y.1, Prod.ext (div_mul_cancel₀ _ h1).symm ?_⟩
        dsimp only
        rw [div_mul_eq_mul_div, eq_div_iff h1]
        linear_combination -e
    have hA' : IsSpinor (-g) A := hμ ▸ (isSpinor_project (-g) B).mul μ
    refine hv (len v / len (-g)) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
    rw [← smul_neg]
    exact eq_smul_of_isSpinor (neg_ne_zero.2 hg) hA hA' hA0

/-- **The parity of a closed curve.**  Let `V` be never opposite to a family `G` of chords above the
diagonal, nor to the reversed chords below it.  Then the sign of `V` is, up to the factors of the
lift, opposite to the sign that a square root of the normal coordinate of `G` takes up along the
diagonal. -/
theorem IsSquareLift.exists_root_diagonal {V : ℝ × ℝ → ℝ × ℂ} {S : ℝ × ℝ → ℂ × ℂ} {α β : ℝ → ℂ}
    {ν : ℂ} (h : IsSquareLift V S α β ν) {G : ℝ × ℝ → ℝ × ℂ} (hG : Continuous G)
    (h0 : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → G (s, t) ≠ 0)
    (hside : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 1) = -G (0, s))
    (hupper : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ c : ℝ, 0 ≤ c → V (s, t) ≠ -(c • G (s, t)))
    (hlower : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ c : ℝ, 0 ≤ c → V (t, s) ≠ c • G (s, t)) :
    ∃ m : ℝ → ℂ, Continuous m ∧
      (∀ s ∈ Icc (0 : ℝ) 1, m s ≠ 0 ∧ m s ^ 2 = normal (S (s, s)) (G (s, s))) ∧
      m 1 = -(ν * (α 0 * β 1) ^ 2 * m 0) := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set P : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hP : ∀ t, P t ∈ Icc (0 : ℝ) 1 := fun t => Subtype.prop _
  have hPe : ∀ t ∈ Icc (0 : ℝ) 1, P t = t := fun t ht => by simp [P, projIcc_of_mem zero_le_one ht]
  set T : ℝ × ℝ → ℝ × ℝ := fun p => (min (P p.1) (P p.2), P p.2)
  have hTc : Continuous T := by fun_prop
  have hT : ∀ p, 0 ≤ (T p).1 ∧ (T p).1 ≤ (T p).2 ∧ (T p).2 ≤ 1 := fun p =>
    ⟨le_min (hP _).1 (hP _).1, min_le_right _ _, (hP _).2⟩
  have hTe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → T (s, t) = (s, t) :=
    fun s hs t ht hst => by simp [T, hPe s hs, hPe t ht, hst]
  have hm : ∀ p, T p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p =>
    ⟨⟨(hT p).1, (hT p).2.1.trans (hT p).2.2⟩, ⟨(hT p).1.trans (hT p).2.1, (hT p).2.2⟩⟩
  have hA : Continuous fun p => S (T p) := h.continuousOn.comp_continuous hTc hm
  have hB : Continuous fun p => S ((T p).2, (T p).1) :=
    h.continuousOn.comp_continuous (by fun_prop) fun p => ⟨(hm p).2, (hm p).1⟩
  obtain ⟨Q, hQ, hQs⟩ := exists_continuous_sqrt (continuous_pairing (hG.comp hTc) hA hB) fun p => by
    obtain ⟨h1, h2, h3⟩ := hT p
    exact pairing_ne_zero (h0 _ _ h1 h2 h3) (h.isSpinor _ (hm p)).2.1 (h.isSpinor _ (hm p)).2.2
      (h.isSpinor ((T p).2, (T p).1) ⟨(hm p).2, (hm p).1⟩).2.1
      (h.isSpinor ((T p).2, (T p).1) ⟨(hm p).2, (hm p).1⟩).2.2 (hupper _ _ h1 h2 h3)
      (hlower _ _ h1 h2 h3)
  have hQe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      Q (s, t) ^ 2 = pairing (G (s, t)) (S (s, t)) (S (t, s)) := fun s hs t ht hst => by
    rw [(hQs _).2, comp_apply, hTe s hs t ht hst]
  have hsides : EqOn ((fun t => Q (t, 1)) ^ 2) ((fun t => Complex.I * α t * β t * Q (0, t)) ^ 2)
      (Icc (0 : ℝ) 1) := fun t ht => by
    show Q (t, 1) ^ 2 = (Complex.I * α t * β t * Q (0, t)) ^ 2
    rw [mul_pow, hQe t ht 1 o ht.2, hQe 0 z t ht ht.1, hside t ht, (h.left t ht).2,
      (h.right t ht).2]
    have hl : len (-G (0, t)) = len (G (0, t)) := by simp [len]
    simp only [pairing_eq, hl, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg,
      Prod.snd_neg, map_neg, mul_pow, Complex.I_sq]
    push_cast
    ring
  have hends : Q (1, 1) = -(α 1 * β 1 * α 0 * β 0) * Q (0, 0) := by
    have hne : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → Complex.I * α t * β t * Q (0, t) ≠ 0 := fun ht =>
      mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (h.left _ ht).1) (h.right _ ht).1)
        (hQs _).1
    have hα := h.continuous_left
    have hβ := h.continuous_right
    rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) hsides hne with e | e
    · have e0 : Q (0, 1) = Complex.I * α 0 * β 0 * Q (0, 0) := e z
      have e1 : Q (1, 1) = Complex.I * α 1 * β 1 * Q (0, 1) := e o
      rw [e1, e0]
      linear_combination α 1 * β 1 * α 0 * β 0 * Q (0, 0) * Complex.I_sq
    · have e0 : Q (0, 1) = -(Complex.I * α 0 * β 0 * Q (0, 0)) := e z
      have e1 : Q (1, 1) = -(Complex.I * α 1 * β 1 * Q (0, 1)) := e o
      rw [e1, e0]
      linear_combination α 1 * β 1 * α 0 * β 0 * Q (0, 0) * Complex.I_sq
  refine ⟨fun s => Complex.I * Q (s, s), by fun_prop, fun s hs => ⟨mul_ne_zero Complex.I_ne_zero
    (hQs _).1, ?_⟩, ?_⟩
  · rw [mul_pow, hQe s hs s hs le_rfl, pairing_eq, normal_eq, Complex.I_sq]
    push_cast
    ring
  · have hν : ν ^ 2 = 1 := by rcases h.sign with e | e <;> simp [e]
    dsimp only
    rw [hends]
    linear_combination Complex.I * Q (0, 0) * (β 1 * α 0) * (ν * h.corner + α 1 * β 0 * hν)

end FurtherProofs.DInvariant.SurgeryFrame
