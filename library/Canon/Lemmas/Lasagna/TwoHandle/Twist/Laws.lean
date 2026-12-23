/-
The twist lemma from a turn and a cut of one triple sheet.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Moves
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Powers
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Triple

/-!
# The twist lemma from two laws

A triple sheet at a strand has two forms, the switch, which is symmetric in the two strands of
the direction of the given one, and the tube, which can be cut.  The switch turns the middle lane
once when the two are exchanged; the tube with matching turns of the pair is a turned product.
The five stages join the two forms, so one turn acts as the identity.

## Main definitions and results

* `Lasagna.TwistModel.TurnLaw A T`, `Lasagna.TwistModel.CutLaw A T`: the two laws.
* `Lasagna.TwistModel.twistInvariant_of_laws`: they give the twist lemma.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The tube between the lanes `-1` and `0`, before the fold of `0` and `1`. -/
def tubeForm : Slice → ℝ := cubicSheet ramp tilt fun u => tilt u - dip u

/-- The switch of the lanes `-1` and `1`, symmetric under `(w, x) ↦ (-w, -x)`. -/
def switchForm : Slice → ℝ := cubicSheet ramp tilt fun u => -tilt u

/-- The diagram `D` is the sheet of the form `H` in the coordinates `Φ` about `a` with the turns
`p` inside and `q`, `r`, `s` outside, the other strands straight and untwisted. -/
def IsTurnedTriple (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) (Φ : ℂ → ℂ)
    (H : Slice → ℝ) (p q r s : ℤ)
    (D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1))) : Prop :=
  IsPieces T (triplePieces a Φ H (tripleField Φ H p q r s) 0) D

/-- Exchanging the lanes `-1` and `1` of the switch turns the middle one once more. -/
def TurnLaw (A : Theory.{v} R N) (T : Knot.Tube L) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k) (Φ : ℂ → ℂ), IsPairChart a Φ →
    ∃ c₁ e c₃ : ℤ, (e - c₁ - c₃ = 1 ∨ e - c₁ - c₃ = -1) ∧
      ∀ (p q r s : ℤ) (D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1))),
        IsTurnedTriple T a Φ switchForm p q r s D →
        IsTurnedTriple T a Φ switchForm p (s + c₁) (r + e) (q + c₃) D' →
        ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
          cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A D' (fun _ => d) (fun _ => v)

/-- With matching turns of the pair the tube is the product whose strand turns by the difference
of the inner and the outer turns. -/
def CutLaw (A : Theory.{v} R N) (T : Knot.Tube L) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k) (Φ : ℂ → ℂ), IsPairChart a Φ →
    ∃ κ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (p q r : ℤ) (D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)))
        (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
        IsTurnedTriple T a Φ tubeForm p q r (r - κ) D →
        IsTwisted T (Pi.single a (σ * (p - q))) E →
        ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
          cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A E (fun _ => d) (fun _ => v)

theorem tubeForm_eq_stage (l : ℝ) : tubeForm = cubicSheet ramp tilt (stage l 0 0) := by
  rw [tubeForm]
  exact congrArg _ (funext fun u => (stage_zero l u).symm)

theorem switchForm_eq_stage (l : ℝ) : switchForm = cubicSheet ramp tilt (stage l 4 1) := by
  rw [switchForm]
  exact congrArg _ (funext fun u => (stage_four_one l u).symm)

theorem isTriple_tubeForm : IsTriple tubeForm := by
  obtain ⟨l, hl, hnt⟩ := exists_noTangency_stage
  rw [tubeForm_eq_stage l]
  exact isTriple_stage hl hnt 0 ⟨le_rfl, zero_le_one⟩

theorem isTriple_switchForm : IsTriple switchForm := by
  obtain ⟨l, hl, hnt⟩ := exists_noTangency_stage
  rw [switchForm_eq_stage l]
  exact isTriple_stage hl hnt 4 ⟨zero_le_one, le_rfl⟩

/-- Fields of a given angle along a family of functions are jointly continuous. -/
theorem continuous_sheetField_family {F : ℝ × Slice → ℝ} (hF : ContDiff ℝ ∞ F) {V : ℝ → ℂ}
    (hV : Continuous V) {θ : Slice → ℝ} (hθ : Continuous θ) :
    Continuous fun y : ℝ × Slice => sheetField V (fun x => F (y.1, x)) θ y.2 := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hg : ∀ v : ℝ × Slice, Continuous fun y => fderiv ℝ F y v := fun v =>
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgrad : Continuous fun y : ℝ × Slice => LevelSheet.gradient (fun x => F (y.1, x)) y.2 := by
    simp only [LevelSheet.gradient, fderiv_stage hd]
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((hg _).prodMk (hg _))).prodMk (hg _)
  have hden : Continuous fun y : ℝ × Slice =>
      fderiv ℝ (fun x => F (y.1, x)) y.2 (LevelSheet.gradient (fun x => F (y.1, x)) y.2) := by
    simp only [fderiv_stage hd]
    exact (hF.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk hgrad)
  replace hθ : Continuous fun y : ℝ × Slice => θ y.2 := hθ.comp continuous_snd
  have hw : Continuous fun y : ℝ × Slice => edgeWeight (‖y.2.1‖ ^ 2) :=
    (contDiff_fall.add contDiff_rise).continuous.comp
      ((continuous_fst.comp continuous_snd).norm.pow 2)
  exact ((continuous_const.sub hw).smul ((lift.continuous.comp
    ((Real.continuous_sin.comp hθ).smul hgrad)).add
      (((Real.continuous_cos.comp hθ).mul hden).smul continuous_const))).add
        (hw.smul (continuous_const.prodMk
          (hV.comp (continuous_snd.comp continuous_snd))))

/-- Fields of given turns along a family of functions are jointly continuous. -/
theorem continuousOn_tripleField {F : ℝ × Slice → ℝ} (hF : ContDiff ℝ ∞ F) (Φ : ℂ → ℂ)
    (p q r s : ℤ) :
    Continuous fun y : ℝ × Slice =>
      sheetField (laneField Φ) (fun x => F (y.1, x)) (tripleAngle Φ p q r s) y.2 :=
  continuous_sheetField_family hF (contDiff_laneField Φ).continuous
    (contDiff_tripleAngle Φ p q r s).continuous

variable {T : Knot.Tube L} {A : Theory.{v} R N} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k}
  {Φ : ℂ → ℂ}

/-- A family of forms gives isotopic diagrams. -/
theorem isIsotopicRel_of_forms (hΦ : IsPairChart a Φ) {G : ℝ × Slice → ℝ} (hG : ContDiff ℝ ∞ G)
    (hH : ∀ s, IsTriple fun q => G (s, q)) (p q r t : ℤ)
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1))}
    (hD : IsTurnedTriple T a Φ (fun x => G (0, x)) p q r t D)
    (hD' : IsTurnedTriple T a Φ (fun x => G (1, x)) p q r t D') : D.IsIsotopicRel D' := by
  set F : ℝ × Slice → ℝ := fun y => G (y.1, (y.2.1, y.2.2 + shift (‖y.2.1‖ ^ 2))) with hF'
  have hF : ContDiff ℝ ∞ F :=
    hG.comp (contDiff_fst.prodMk (contDiff_shiftMap.comp contDiff_snd))
  have hFs : ∀ s, (fun x => F (s, x)) = tripleFn fun x => G (s, x) := fun s => rfl
  refine isIsotopicRel_of_levelFamily (G := F) (none : Option {c : Strand k // c ≠ a})
    (P := triplePieces a Φ (fun x => G (0, x)) (tripleField Φ (fun x => G (0, x)) p q r t) 0)
    (P' := triplePieces a Φ (fun x => G (1, x)) (tripleField Φ (fun x => G (1, x)) p q r t) 0)
    (isValid_triplePieces hΦ (hH 0) ((hH 0).contDiff_tripleField Φ p q r t)
      ((hH 0).hasAngle_tripleField hΦ.det_ne p q r t).isTransverse 0)
    ⟨rfl, rfl, rfl⟩ (fun j hj => ?_) (disjoint_triplePieces hΦ 0) (fun j hj => ?_) hD hD' hF rfl
    rfl (K := closedBall 0 (3 / 2) ×ˢ Icc (-4) 4)
    ((isCompact_closedBall _ _).prod isCompact_Icc) (fun s hs x hx => ?_)
    (fun s hs x hx => (hH s).isSheet.regular x hx.1) (fun s hs x hx => ?_)
    (N := fun s x => tripleField Φ (fun y => G (s, y)) p q r t x)
    (continuousOn_tripleField hF Φ p q r t).continuousOn
    (fun s hs => ((hH s).hasAngle_tripleField hΦ.det_ne p q r t).isTransverse)
    (fun x _ => rfl) (fun x _ => rfl)
    fun s _ x _ hx => (tripleField_edge p q r t hx).trans (tripleField_edge p q r t hx).symm
  · cases j with
    | none => exact absurd rfl hj
    | some c => rfl
  · cases j with
    | none => exact absurd rfl hj
    | some c => exact disjoint_strandPiece hΦ c.2 _
  · obtain ⟨h1, h2⟩ := windowFun_nonneg_iff.1 hx.2
    refine ⟨mem_closedBall_zero_iff.2 h2, abs_le.1 ?_⟩
    have h3 := abs_le.1 ((hH s).bounded _ hx.1)
    obtain ⟨a0, b0⟩ := rise_mem_Icc (a := 221 / 100) (w := 1 / 50) (u := ‖x.1‖ ^ 2)
    exact abs_le.2 ⟨by simp only [shift] at h3; linarith, by simp only [shift] at h3; linarith⟩
  · rcases (windowFun_nonneg_iff.2 (windowFun_nonneg_iff.1 hx.2)).lt_or_eq with h | h
    · exact Or.inl h
    have hcw := (continuous_fst.comp (continuous_snd (X := ℝ) (Y := Slice))).norm.pow 2
    have hz : ∀ᶠ y : ℝ × Slice in 𝓝 (s, x), ∀ s', F (s', y.2) = F (s, y.2) := by
      rcases norm_sq_eq_of_windowFun_eq_zero h.symm with e | e
      · filter_upwards [hcw.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show ‖x.1‖ ^ 2 < 21 / 20 by rw [e]; norm_num))] with y hy s'
        have hy' : ‖y.2.1‖ ^ 2 ≤ 21 / 20 := le_of_lt hy
        simp only [hF', shift_eq_zero (hy'.trans (by norm_num)), add_zero,
          (hH s').low_eq y.2 hy', (hH s).low_eq y.2 hy']
      · filter_upwards [hcw.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (43 / 20 : ℝ) < ‖x.1‖ ^ 2 by rw [e]; norm_num))] with y hy s'
        have hy' : 43 / 20 ≤ ‖y.2.1‖ ^ 2 := le_of_lt hy
        simp only [hF', (hH s').high_eq (y.2.1, y.2.2 + shift (‖y.2.1‖ ^ 2)) hy',
          (hH s).high_eq (y.2.1, y.2.2 + shift (‖y.2.1‖ ^ 2)) hy']
    refine Or.inr ?_
    filter_upwards [hz.eventually_nhds] with y hy
    have hd : HasDerivAt (fun u => F (u, y.2)) (fderiv ℝ F y (1, 0)) y.1 :=
      ((hF.differentiable (by simp) y).hasFDerivAt).comp_hasDerivAt_of_eq y.1
        ((hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)) rfl
    exact hd.unique ((hasDerivAt_const y.1 (F (s, y.2))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => hy.self_of_nhds u))

/-- A family of forms keeps the class of the value. -/
theorem cabledValue_eq_of_forms (hΦ : IsPairChart a Φ) {G : ℝ × Slice → ℝ}
    (hG : ContDiff ℝ ∞ G) (hH : ∀ s, IsTriple fun q => G (s, q)) {H₀ H₁ : Slice → ℝ}
    (h₀ : (fun x => G (0, x)) = H₀) (h₁ : (fun x => G (1, x)) = H₁) (p q r t : ℤ)
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1))}
    (hD : IsTurnedTriple T a Φ H₀ p q r t D) (hD' : IsTurnedTriple T a Φ H₁ p q r t D')
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A D' (fun _ => d) (fun _ => v) := by
  subst h₀ h₁
  exact (cabledValue_eq_of_isIsotopicRel (isIsotopicRel_of_forms hΦ hG hH p q r t hD hD') _ _).symm

/-- The form at the time `s` of a stage, the time clamped to `[0, 1]`. -/
def stageForm (l : ℝ) (j : Fin 5) (y : ℝ × Slice) : ℝ :=
  cubicSheet ramp tilt (stage l j (rise 0 1 y.1)) y.2

theorem contDiff_stageForm (l : ℝ) (j : Fin 5) : ContDiff ℝ ∞ (stageForm l j) :=
  contDiff_cubicSheet (p := fun _ => ramp) (qp := fun _ => tilt)
    (qm := fun u => stage l j (rise 0 1 u)) (contDiff_ramp.comp contDiff_snd)
    (contDiff_tilt.comp contDiff_snd)
    ((contDiff_stage l j).comp ((contDiff_rise.comp contDiff_fst).prodMk contDiff_snd))

theorem stageForm_zero (l : ℝ) (j : Fin 5) :
    (fun x => stageForm l j (0, x)) = cubicSheet ramp tilt (stage l j 0) := by
  funext x
  simp only [stageForm, rise_eq_zero (a := 0) (u := 0) one_pos le_rfl]

theorem stageForm_one (l : ℝ) (j : Fin 5) :
    (fun x => stageForm l j (1, x)) = cubicSheet ramp tilt (stage l j 1) := by
  funext x
  simp only [stageForm, rise_eq_one (a := 0) (u := 1) one_pos (by norm_num : (0 : ℝ) + 1 ≤ 1)]

theorem stageForm_succ (l : ℝ) (j : Fin 4) :
    (fun x => stageForm l j.succ (0, x)) = fun x => stageForm l j.castSucc (1, x) := by
  rw [stageForm_zero, stageForm_one,
    show stage l j.succ 0 = stage l j.castSucc 1 from funext fun u => stage_succ l j u]

/-- The five stages join the tube to the switch. -/
theorem cabledValue_tube_eq_switch (hΦ : IsPairChart a Φ) (p q r t : ℤ)
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1))}
    (hD : IsTurnedTriple T a Φ tubeForm p q r t D)
    (hD' : IsTurnedTriple T a Φ switchForm p q r t D') (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A D' (fun _ => d) (fun _ => v) := by
  obtain ⟨l, hl, hnt⟩ := exists_noTangency_stage
  have hT : ∀ j s, IsTriple fun x => stageForm l j (s, x) := fun j s => by
    have h := isTriple_stage hl hnt j (rise_mem_Icc (a := 0) (w := 1) (u := s))
    exact h
  have hex : ∀ j : Fin 5, ∃ E : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
      IsTurnedTriple T a Φ (cubicSheet ramp tilt (stage l j 1)) p q r t E := fun j => by
    rw [← stageForm_one]
    exact exists_triple hΦ (hT j 1) 0 ((hT j 1).contDiff_tripleField Φ p q r t)
      ((hT j 1).hasAngle_tripleField hΦ.det_ne p q r t).isTransverse
      fun x _ hx => tripleField_edge p q r t hx
  choose E hE using hex
  have key : ∀ j : Fin 4, cabledValue A (E j.succ) (fun _ => d) (fun _ => v) =
      cabledValue A (E j.castSucc) (fun _ => d) (fun _ => v) := fun j =>
    (cabledValue_eq_of_forms hΦ (contDiff_stageForm l j.succ) (hT j.succ)
      ((stageForm_succ l j).trans (stageForm_one l j.castSucc)) (stageForm_one l j.succ)
      p q r t (hE j.castSucc) (hE j.succ) d v).symm
  have h00 : (fun x => stageForm l 0 (0, x)) = tubeForm :=
    (stageForm_zero l 0).trans (tubeForm_eq_stage l).symm
  have h41 : switchForm = cubicSheet ramp tilt (stage l (Fin.last 4) 1) := switchForm_eq_stage l
  have h0 : cabledValue A D (fun _ => d) (fun _ => v) =
      cabledValue A (E 0) (fun _ => d) (fun _ => v) :=
    cabledValue_eq_of_forms hΦ (contDiff_stageForm l 0) (hT 0) h00 (stageForm_one l 0) p q r t hD
      (hE 0) d v
  have h4 : ∀ j : Fin 5, cabledValue A (E j) (fun _ => d) (fun _ => v) =
      cabledValue A (E 0) (fun _ => d) (fun _ => v) := fun j => by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [key j, ih]
  rw [h41] at hD'
  rw [h0, ← h4 (Fin.last 4)]
  exact cabledValue_eq_of_forms hΦ
    (G := fun y => cubicSheet ramp tilt (stage l (Fin.last 4) 1) y.2)
    (contDiff_cubicSheet (p := fun _ => ramp) (qp := fun _ => tilt)
      (qm := fun _ => stage l (Fin.last 4) 1) (contDiff_ramp.comp contDiff_snd)
      (contDiff_tilt.comp contDiff_snd)
      ((contDiff_stage l (Fin.last 4)).comp (contDiff_const.prodMk contDiff_snd)))
    (fun s => by rw [← stageForm_one]; exact hT _ 1) rfl rfl p q r t (hE _) hD' d v

/-- **The twist lemma from the two laws.** -/
theorem twistInvariant_of_laws (hturn : TurnLaw A T) (hcut : CutLaw A T) :
    TwistInvariant A T := by
  suffices h : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k), ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ActsTrivially A T (Pi.single a e) from
    twistInvariant_of_single (e := 1) (Or.inl rfl) fun k a => by
      obtain ⟨e, he, h'⟩ := h k a
      rcases he with rfl | rfl
      · exact h'
      · have := h'.neg
        rwa [← Pi.single_neg, neg_neg] at this
  intro k a
  obtain ⟨Φ, hΦ⟩ := exists_isPairChart a
  obtain ⟨κ, σ, hσ, hcut⟩ := hcut k a Φ hΦ
  obtain ⟨c₁, e, c₃, he, hturn⟩ := hturn k a Φ hΦ
  refine ⟨σ * (e - c₁ - c₃), by rcases hσ with rfl | rfl <;> rcases he with h | h <;> simp [h],
    fun E hE d v => ?_⟩
  set q := e - c₃ - κ with hq
  have hexists : ∀ {H : Slice → ℝ}, IsTriple H → ∀ p q r s : ℤ,
      ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
        IsTurnedTriple T a Φ H p q r s D := fun hH p q r s =>
    exists_triple hΦ hH 0 (hH.contDiff_tripleField Φ p q r s)
      (hH.hasAngle_tripleField hΦ.det_ne p q r s).isTransverse
      fun x _ hx => tripleField_edge p q r s hx
  obtain ⟨D, hD⟩ := hexists isTriple_tubeForm q q 0 (0 - κ)
  obtain ⟨S, hS⟩ := hexists isTriple_switchForm q q 0 (0 - κ)
  obtain ⟨S', hS'⟩ := hexists isTriple_switchForm q (0 - κ + c₁) (0 + e) (q + c₃)
  obtain ⟨D', hD'⟩ := hexists isTriple_tubeForm q (0 - κ + c₁) (0 + e) (0 + e - κ)
  obtain ⟨E₀, hE₀⟩ := exists_isTwisted T (0 : Strand k → ℤ)
  have h1 := hcut q q 0 D E₀ hD (by simpa using hE₀) d v
  have hκ : q + c₃ = 0 + e - κ := by rw [hq]; ring
  have h2 := hcut q (0 - κ + c₁) (0 + e) D' E hD'
    (by rwa [show q - (0 - κ + c₁) = e - c₁ - c₃ by rw [hq]; ring]) d v
  have h3 := hturn q q 0 (0 - κ) S S' hS hS' d v
  rw [hκ] at hS'
  rw [← h2, cabledValue_tube_eq_switch hΦ _ _ _ _ hD' hS', ← h3,
    ← cabledValue_tube_eq_switch hΦ _ _ _ _ hD hS, h1]
  exact actsTrivially_zero E₀ hE₀ d v
end Lasagna.TwistModel

end
