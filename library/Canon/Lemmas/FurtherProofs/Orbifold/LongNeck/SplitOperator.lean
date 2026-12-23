/-
The linearised equation on one long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitHalves
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily

/-!
# Linearised equations on one long neck

Over a long neck the linearised equation is almost the pair of those over the halves.  The error
only depends on the length of the neck, not on the halves.

## Main result

* `FurtherProofs.Orbifold.LongNeck.isSplit_operator`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open FurtherProofs.InstantonKnot (ImaginaryForm edge edge_eq_one)

open FurtherProofs.InstantonKnot (neckSlope)

open FurtherProofs.InstantonKnot (neckSlope_nonneg symbolBound symbolBound_nonneg)

/-- The linearised equation without parameters and conditions. -/
private def plain (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) (l : Λ) (A : M → FormSpace) :
    U × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × V :=
  .inl ℝ (Lp (ImaginaryForm 4) 2 T.volume) V ∘L P.operator l A ∘L .snd ℝ U F.imaginaryForms.jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] {T : MetricFrame I M 4}
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r ε : ℝ}
  {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P : Family F Λ} {P' : Family F' Λ'}
  {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {c : Λ → (M → FormSpace) → Φ} {c' : Λ' → (L → FormSpace) → Φ'}
  {m : Λ} {A : M → FormSpace} {A' : L → FormSpace}

section Half

variable (hP' : (P'.problem c').IsSlicewise s) (hA' : F'.theory.IsField A')
  (hC' : ∃ C, F'.imaginaryForms.IsEmbedded C)
include hP' hA' hC'

omit [SigmaCompactSpace M] in
/-- On the left half the linearised equation is that of the left half. -/
private theorem isHalf_plain (h : X.IsHalfProblem (P.problem c) (P'.problem c') π ϖ)
    (hA : F.theory.IsField A) (hC : ∃ C, F.imaginaryForms.IsEmbedded C)
    (hAA' : ∀ x, s x < 7 / 4 * r → A (X.left x) = A' x)
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : U →L[ℝ] Unit} {b : V →L[ℝ] Unit} (hε : 0 ≤ ε) :
    X.IsHalf h.isIdentification_imaginaryForms a b (plain U V P m A) (plain Unit Unit P' (π m) A')
      ε := by
  obtain ⟨_, hC⟩ := hC
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨D, hD, hD1⟩ := P.exists_operator_eq m hA hC
  obtain ⟨D', hD', hD1'⟩ := P'.exists_operator_eq (π m) hA' hC'
  have h0 : X.IsHalfProblem (P.problem (Φ := Unit) fun _ _ => ())
      (P'.problem (Φ := Unit) fun _ _ => ()) π (ContinuousLinearMap.id ℝ Unit) :=
    ⟨h.1, h.2, h.3, fun _ {_ _} _ _ _ => rfl⟩
  have h1 : (P'.problem fun _ _ => ()).IsSlicewise s := ⟨hP'.metric_eq_one, hP'.term_eq⟩
  intro y
  have h2 := (h0.isHalf h1 (z := (m, A)) hA hA' hAA' hD hD').fst_le (0, y.2)
  rw [map_zero, zero_mul, ← hD1, ← hD1'] at h2
  exact norm_prod_le_iff.2 ⟨h2.trans (by positivity), norm_zero.trans_le (by positivity)⟩

omit [I.Boundaryless] [SigmaCompactSpace L] [I''.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] in
/-- The linearised equation almost commutes with the cut-offs. -/
private theorem isCuttable_plain (l : Λ') (hε : 8 * neckSlope * symbolBound ≤ ε * r) :
    X.IsCuttable (plain Unit Unit P' l A') ε := by
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨D, hD, hD1⟩ := P'.exists_operator_eq l hA' hC'
  have h1 : (P'.problem fun _ _ => ()).IsSlicewise s := ⟨hP'.metric_eq_one, hP'.term_eq⟩
  have hr := X.pos
  have h2 : 0 ≤ neckSlope * symbolBound := mul_nonneg neckSlope_nonneg symbolBound_nonneg
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith) hr
  have h3 {δ : ℝ} {p : ℝ → ℝ} (hp : T'.IsSharedCutoff T' (.refl L) δ (p ∘ s) (p ∘ s))
      (hp0 : ∀ t ≤ 0, p t = p 0) (hδ : symbolBound * δ ≤ ε) (J : F'.imaginaryForms.jets) :
      ‖P'.operator l A' (hp.cutJets F'.imaginaryForms.isIdentification_refl J) -
        hp.cutLp _ (P'.operator l A' J)‖ ≤ ε * ‖J‖ := by
    rw [hD1, hD1]
    exact (h1.norm_cutJets_sub_le (z := (l, A')) X.isNeckTime_left.contMDiff.continuous hA'.1 hD hp
      hp0 J).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg J))
  have h4 {t : ℝ} (ht : t ≤ 0) : t / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hr.le
  refine ⟨fun u => ?_, fun J _ => ?_, fun J => ?_, fun J => ?_⟩
  · have h5 : (plain Unit Unit P' l A' (u, 0)).1 = 0 := map_zero (P'.operator l A')
    rw [h5, map_zero, sub_zero, norm_zero]
    positivity
  · exact norm_zero.trans_le (by positivity)
  · refine h3 (p := fun t => FurtherProofs.PropertyP.neckLeft (t / r - 1)) X.isSharedCutoff_self
      (fun t ht => ?_) ?_ J
    · rw [neckLeft_eq_one (by linarith [h4 ht]), neckLeft_eq_one (by norm_num)]
    · rw [mul_div_assoc', div_le_iff₀ hr]
      linarith
  · refine h3 (p := fun t => edge (-(11 / 16)) (t / r - 1)) (X.isSharedCutoff_edge_self _)
      (fun t ht => ?_) ?_ J
    · rw [edge_eq_one (by linarith [h4 ht]), edge_eq_one (by norm_num)]
    · rw [mul_div_assoc', div_le_iff₀ hr]
      linarith

end Half

variable [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R] {F'' : QuaternionBundle T''} {Λ'' Φ'' : Type*}
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {P'' : Family F'' Λ''} {π' : Λ →L[ℝ] Λ''} {ϖ' : Φ →L[ℝ] Φ''}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {A'' : R → FormSpace}

omit [SigmaCompactSpace M] in
/-- **The linearised equation on one long neck** is almost that of the halves.  The error depends
on nothing but the length of the neck. -/
theorem isSplit_operator (h' : X.IsHalfProblem (P.problem c) (P'.problem c') π ϖ)
    (h'' : X.swap.IsHalfProblem (P.problem c) (P''.problem c'') π' ϖ')
    (hP' : (P'.problem c').IsSlicewise s) (hP'' : (P''.problem c'').IsSlicewise s')
    (hC : ∃ C, F.imaginaryForms.IsEmbedded C) (hC' : ∃ C, F'.imaginaryForms.IsEmbedded C)
    (hC'' : ∃ C, F''.imaginaryForms.IsEmbedded C) (hA : F.theory.IsField A)
    (hA' : F'.theory.IsField A') (hA'' : F''.theory.IsField A'')
    (hAA' : ∀ x, s x < 7 / 4 * r → A (X.left x) = A' x)
    (hAA'' : ∀ x, s' x < 7 / 4 * r → A (X.right x) = A'' x) (m : Λ) (hr : 8 * neckSlope ≤ r)
    (hε : 160 * neckSlope * symbolBound ≤ ε * r) :
    (X.pieces (ImaginaryForm 4) h'.isIdentification_imaginaryForms
      h''.isIdentification_imaginaryForms).IsSplit (P.operator m A)
        ((P'.operator (π m) A').prodMap (P''.operator (π' m) A'')) ε := by
  have h1 : 8 * neckSlope * symbolBound ≤ ε / 20 * r := by linarith
  have h2 : 0 ≤ ε / 20 := nonneg_of_mul_nonneg_left ((mul_nonneg (mul_nonneg (by norm_num)
    neckSlope_nonneg) symbolBound_nonneg).trans h1) X.pos
  have h3 := isSplit_beside (isHalf_plain hP' hA' hC' h' hA hC hAA' h2 (m := m)
      (a := .fst ℝ Unit Unit) (b := .fst ℝ Unit Unit))
    (isHalf_plain hP'' hA'' hC'' h'' hA hC hAA'' h2 (m := m) (a := .snd ℝ Unit Unit)
      (b := .snd ℝ Unit Unit)) (isCuttable_plain hP' hA' hC' (π m) h1)
    (isCuttable_plain hP'' hA'' hC'' (π' m) h1) hr h2
  rw [mul_div_cancel₀ ε (by norm_num : (20 : ℝ) ≠ 0)] at h3
  exact ⟨fun u => (norm_fst_le _).trans ((h3.comm_cut (u, 0)).trans_eq (by simp)),
    fun v => (norm_fst_le _).trans ((h3.comm_glue (v, 0)).trans_eq (by simp))⟩

end FurtherProofs.Orbifold.LongNeck
