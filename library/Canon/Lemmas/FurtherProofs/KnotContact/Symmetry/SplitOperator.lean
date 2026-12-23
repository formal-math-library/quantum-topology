/-
Operators on the half plane that split into three coordinates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.LineProblem

/-!
# Operators that split

Let the boundary condition be spanned by three lines of a complex frame that turn by angles between
`0` and `π`, between `-2 π` and `-π`, and by zero.  Then the imaginary part of the third coordinate
at `0` and those of the second one at `0` and at `1` frame the operator.

## Main definitions

* `KnotContact.splitFrame`, `KnotContact.splitPotential`, `KnotContact.splitForm`: the data.

## Main result

* `KnotContact.isFraming_split`.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

open LongAxisCapping

variable (R : Vec ≃L[ℂ] Vec) (c κ : Fin 3 → ℂ)

/-- The boundary condition spanned by three turning lines of the frame `R`. -/
def splitFrame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp (.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight
      (c i * Complex.exp ((cutLog s).im * κ i)))

/-- The term of order zero that goes with it. -/
def splitPotential (z : ℂ) : Vec →L[ℝ] Vec :=
  ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp
    ((ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.mul ℝ ℂ (windingPotential (κ i).im z)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)).comp
      ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ))

/-- Imaginary parts of the third coordinate at `0` and of the second one at `0` and at `1`. -/
def splitForm (j : Fin 3) (ξ : ℂ → Vec) : ℝ :=
  (R.symm (ξ (![0, 0, 1] j)) (![2, 1, 1] j)).im

variable {R c κ}

theorem splitFrame_apply (s : ℝ) (v : Fin 3 → ℝ) :
    splitFrame R c κ s v = R fun i => v i * (c i * Complex.exp ((cutLog s).im * κ i)) := by
  simp only [splitFrame, ContinuousLinearMap.comp_apply]
  exact congrArg R (funext fun i => by simp)

theorem exp_eq_mul_lineDir (a : ℂ) (s : ℝ) : Complex.exp ((cutLog s).im * a) =
    (Real.exp ((cutLog s).im * a.re) : ℝ) * lineDir a.im s := by
  rw [lineDir, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im a]
  push_cast
  ring

theorem contDiff_splitFrame : ContDiff ℝ ∞ (splitFrame R c κ) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => cutLog (s : ℂ) := contDiffOn_univ.1
    (contDiffOn_cutLog.comp Complex.ofRealCLM.contDiff.contDiffOn fun s _ => by simp [upperHalf])
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [splitFrame_apply]
  refine ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).contDiff.comp (contDiff_pi.2 fun i => ?_)
  exact contDiff_const.mul (contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp h)).mul contDiff_const)))

theorem linearIndependent_splitFrame (hc : ∀ i, c i ≠ 0) (s : ℝ) :
    LinearIndependent ℂ fun i => splitFrame R c κ s (Pi.single i 1) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h1 := congrArg (fun v => R.symm v i) hg
  simp only [splitFrame_apply, map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single i] at h1
  · simpa [hc i] using h1
  · intro j _ hj
    simp [hj.symm]
  · simp

theorem contDiffOn_splitPotential : ContDiffOn ℝ ∞ (splitPotential R κ) upperHalf := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  refine ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun i => ?_)
  exact (contDiffOn_windingPotential _).mul contDiffOn_const

/-- The operator in the coordinates of the frame. -/
theorem symm_dbarOperator_apply {ξ : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ upperHalf) {z : ℂ}
    (hz : z ∈ upperHalf) (i : Fin 3) :
    R.symm (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (splitPotential R κ) ξ z) i =
      lineOperator (κ i).im (fun v => R.symm (ξ v) i) z := by
  let L : Vec →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
    ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ)
  have hd := ((hξ z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have e : fderivWithin ℝ (fun v => R.symm (ξ v) i) upperHalf z =
      L.comp (fderivWithin ℝ ξ upperHalf z) :=
    ((L.hasFDerivAt (x := ξ z)).comp_hasFDerivWithinAt z hd).fderivWithin
      (uniqueDiffOn_upperHalf z hz)
  rw [dbarOperator, if_pos (by rwa [puncturedHalf_none]), lineOperator, e]
  simp [splitPotential, L]

/-- The coordinates of an admitted section are admitted. -/
theorem isLineSection_of_mem {ξ : ℂ → Vec} {r : Vec}
    (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (splitFrame R c κ) (R r)) (i : Fin 3) :
    IsLineSection (κ i).im (c i) (r i) fun z => R.symm (ξ z) i := by
  let L : Vec →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
    ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ)
  obtain ⟨-, hs, hbd, -, a, ha⟩ := hξ
  rw [puncturedHalf_none] at hs
  refine ⟨L.contDiff.comp_contDiffOn hs, fun s => ?_, a, ?_⟩
  · obtain ⟨v, hv⟩ := hbd s fun j => j.elim0
    refine ⟨v i * Real.exp ((cutLog s).im * (κ i).re), ?_⟩
    rw [← hv, splitFrame_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply, exp_eq_mul_lineDir]
    push_cast
    ring
  · have hsm : ContDiffOn ℝ ∞ (fun w => ξ (Complex.exp w) - a • R r) endStrip :=
      (hs.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn mapsTo_exp_upperHalf).sub contDiffOn_const
    refine ((isExpBelow_zero_iff.2 ⟨hsm, ha⟩).clm_comp L).congr fun w _ => ?_
    simp [L, map_sub]

open Classical in
/-- Admitted coordinates give an admitted section. -/
theorem mem_of_isLineSection {u : Fin 3 → ℂ → ℂ} {r : Vec} (hr : ∀ i ≠ 2, r i = 0)
    (h : ∀ i, IsLineSection (κ i).im (c i) (r i) (u i)) :
    (fun z => if z ∈ upperHalf then R fun i => u i z else 0) ∈
      discSections (Fin.elim0 : Fin 0 → ℝ) (splitFrame R c κ) (R r) := by
  have he : EqOn (fun z => if z ∈ upperHalf then R fun i => u i z else 0)
      (fun z => R fun i => u i z) upperHalf := fun z hz => if_pos hz
  obtain ⟨a, ha⟩ := (h 2).limit
  refine ⟨fun z hz => if_neg (by rwa [puncturedHalf_none] at hz), ?_, fun s _ => ?_,
    fun i => i.elim0, a, ?_⟩
  · rw [puncturedHalf_none]
    exact (((R : Vec →L[ℂ] Vec).restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun i => (h i).contDiffOn)).congr he
  · choose t ht using fun i => (h i).boundary s
    refine ⟨fun i => t i / Real.exp ((cutLog s).im * (κ i).re), ?_⟩
    rw [he (show (s : ℂ) ∈ upperHalf by simp [upperHalf]), splitFrame_apply]
    refine congrArg R (funext fun i => ?_)
    have := (Real.exp_pos ((cutLog s).im * (κ i).re)).ne'
    rw [ht, exp_eq_mul_lineDir, Complex.ofReal_div]
    field_simp
  · have hi (i : Fin 3) :
        IsExpBelow 0 fun w => (fun i => u i (Complex.exp w) - a * r i : Vec) i := by
      rcases eq_or_ne i 2 with rfl | hi
      · exact ha
      · obtain ⟨b, hb⟩ := (h i).limit
        simpa [hr i hi] using hb
    refine (isExpBelow_zero_iff.1 (((isExpBelow_pi hi).clm_comp
      ((R : Vec →L[ℂ] Vec).restrictScalars ℝ)).congr fun w hw => ?_)).2
    simp only [if_pos (mapsTo_exp_upperHalf hw)]
    rw [← map_real_smul R R.continuous, ← map_sub]
    rfl

/-- **The framing**: the imaginary part of the third coordinate at `0` and those of the second one
at `0` and at `1` frame the operator. -/
theorem isFraming_split (h0 : IsLineFramed (κ 0).im (c 0) 0 0)
    (h1 : IsLineFramed (κ 1).im (c 1) 0 2) (h2 : IsLineFramed (κ 2).im (c 2) (c 2) 1) :
    Border.IsFraming (⟨0, 3, Fin.elim0, fun ξ i => splitForm R i ξ, 0⟩ :
        Border (ℂ → Vec) (ℂ → Vec))
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (splitPotential R κ))
      (discSections (Fin.elim0 : Fin 0 → ℝ) (splitFrame R c κ) (R ![0, 0, c 2]))
      (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ)) := by
  classical
  refine ⟨fun j => j.elim0, fun i => Submodule.subset_span ⟨![0, 0, 1] i, ?_,
    Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ)
      (![2, 1, 1] i)).comp ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ)), rfl⟩,
    fun ξ _ ξ' _ => funext fun i => ?_, fun a ξ _ => funext fun i => ?_, fun f hf y => ?_⟩
  · rw [puncturedHalf_none]
    fin_cases i <;> simp [upperHalf]
  · change splitForm R i (ξ + ξ') = splitForm R i ξ + splitForm R i ξ'
    simp [splitForm]
  · change splitForm R i (a • ξ) = a * splitForm R i ξ
    simp [splitForm, map_real_smul R.symm R.symm.continuous]
  obtain ⟨hz, hs, -, hd⟩ := hf
  rw [puncturedHalf_none] at hs hz
  have hsm : ContDiffOn ℝ ∞ (fun w => conj (Complex.exp w) • f (Complex.exp w)) endStrip :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn).smul
      (hs.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn mapsTo_exp_upperHalf)
  let L (i : Fin 3) : Vec →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
      ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ)
  have hφ (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => R.symm (f z) i) upperHalf :=
    (L i).contDiff.comp_contDiffOn hs
  have hb (i : Fin 3) : IsExpBelow 0 fun w => conj (Complex.exp w) * R.symm (f (Complex.exp w)) i :=
    ((isExpBelow_zero_iff.2 ⟨hsm, hd⟩).clm_comp (L i)).congr fun w _ => by simp [L]
  obtain ⟨u0, ⟨s0, e0, -⟩, q0⟩ := h0 _ (hφ 0) (hb 0) Fin.elim0
  obtain ⟨u1, ⟨s1, e1, f1⟩, q1⟩ := h1 _ (hφ 1) (hb 1) ![y 1, y 2]
  obtain ⟨u2, ⟨s2, e2, f2⟩, q2⟩ := h2 _ (hφ 2) (hb 2) ![y 0]
  have hu : ∀ i, IsLineSection (κ i).im (c i) ((![0, 0, c 2] : Vec) i) (![u0, u1, u2] i) :=
    Fin.forall_fin_succ.2 ⟨s0, Fin.forall_fin_succ.2 ⟨s1, Fin.forall_fin_one.2 s2⟩⟩
  have he : ∀ i, ∀ z ∈ upperHalf, lineOperator (κ i).im (![u0, u1, u2] i) z = R.symm (f z) i :=
    Fin.forall_fin_succ.2 ⟨e0, Fin.forall_fin_succ.2 ⟨e1, Fin.forall_fin_one.2 e2⟩⟩
  have hmem := mem_of_isLineSection (R := R) (fun i hi => by fin_cases i <;> simp at hi ⊢) hu
  set ξ : ℂ → Vec := fun z => if z ∈ upperHalf then R fun i => ![u0, u1, u2] i z else 0
  have hξ (i : Fin 3) {z : ℂ} (hz : z ∈ upperHalf) : R.symm (ξ z) i = ![u0, u1, u2] i z := by
    simp [ξ, hz]
  have hop : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (splitPotential R κ) ξ = f := by
    funext z
    by_cases hzU : z ∈ upperHalf
    · refine R.symm.injective (funext fun i => ?_)
      have hsm := hmem.2.1
      rw [puncturedHalf_none] at hsm
      rw [symm_dbarOperator_apply hsm hzU, ← he i z hzU, lineOperator, lineOperator,
        fderivWithin_congr (fun v hv => hξ i hv) (hξ i hzU), hξ i hzU]
    · rw [dbarOperator, if_neg (by rwa [puncturedHalf_none]), hz z hzU]
  have h0U : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h1U : (1 : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hQ (j : Fin 3) : splitForm R j ξ = y j := by
    have g0 := f1 0
    have g1 := f1 1
    have g2 := f2 0
    simp at g0 g1 g2
    fin_cases j <;> simp [splitForm, hξ, h0U, h1U, g0, g1, g2]
  refine ⟨(ξ, Fin.elim0), ⟨hmem, Prod.ext ?_ (funext fun j => ?_)⟩, ?_⟩
  · simpa [Border.extend, Border.ψ] using hop
  · simpa [Border.extend, Border.Q, Border.M, Matrix.mulVec, dotProduct] using hQ j
  · rintro ⟨ξ', p⟩ ⟨hξ', heq⟩
    have g1 := congrArg Prod.fst heq
    have g2 (j : Fin 3) : splitForm R j ξ' = y j := by
      have := congrFun (congrArg Prod.snd heq) j
      simpa [Border.extend, Border.Q, Border.M, Matrix.mulVec, dotProduct] using this
    simp only [Border.extend, Border.ψ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at g1
    have hsm := hξ'.2.1
    rw [puncturedHalf_none] at hsm
    have hop' (i : Fin 3) (z : ℂ) (hz : z ∈ upperHalf) :
        lineOperator (κ i).im (fun v => R.symm (ξ' v) i) z = R.symm (f z) i := by
      rw [← symm_dbarOperator_apply hsm hz, g1]
    have hc := isLineSection_of_mem hξ'
    have hcoord (i : Fin 3) : EqOn (fun v => R.symm (ξ' v) i) (![u0, u1, u2] i) upperHalf := by
      fin_cases i
      · exact q0 _ (hc 0) (hop' 0) fun k => k.elim0
      · refine q1 _ (hc 1) (hop' 1) fun k => ?_
        have a1 := g2 1
        have a2 := g2 2
        fin_cases k
        · simpa [splitForm] using a1
        · simpa [splitForm] using a2
      · refine q2 _ (hc 2) (hop' 2) fun k => ?_
        have a0 := g2 0
        fin_cases k
        simpa [splitForm] using a0
    refine Prod.ext (funext fun z => ?_) (funext fun j => j.elim0)
    by_cases hz : z ∈ upperHalf
    · exact R.symm.injective (funext fun i => (hcoord i hz).trans (hξ i hz).symm)
    · have hz' : z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) := by rwa [puncturedHalf_none]
      exact (hξ'.1 z hz').trans (hmem.1 z hz').symm

end KnotContact

end
