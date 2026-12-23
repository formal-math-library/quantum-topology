/-
Families of equations on an orbifold with a long neck and on its halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedConnection
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Slicewise

/-!
# Problems on long necks and on their halves

Let a family of perturbed equations on an orbifold with a long neck be on the left half the family
of the orbifold on the left.  Then, near connections which differ by a small form on the neck, the
equation with gauge fixing on the left half is that of the orbifold on the left, up to a small
Lipschitz map.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.IsHalfProblem`: the problem on the left half.
* `FurtherProofs.Orbifold.LongNeck.IsGluedProblem`: a problem made of two.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsHalfProblem.isHalfMap`: the slice maps.
* `FurtherProofs.Orbifold.LongNeck.IsHalfProblem.isHalf`: the linearised problems.
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (ImaginaryForm abs_edge_le edge_eq_one edge_eq_zero scalarPart
  toForm norm_scalarPart_le)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] [I'.Boundaryless] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [I''.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']

/-- On the left half the problem `P` is the problem `P'`. -/
structure IsHalfProblem (X : LongNeck T' s T'' s' T r) (P : Problem F.theory Λ Φ)
    (P' : Problem F'.theory Λ' Φ') (π : Λ →L[ℝ] Λ') (ϖ : Φ →L[ℝ] Φ') : Prop where
  isIdentification : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left
  metric_eq (l : Λ) {x : L} : s x < 2 * r →
    (P.metric l).toFun (X.left x) = (P'.metric (π l)).toFun x
  term_eq (l : Λ) {A : M → FormSpace} {A' : L → FormSpace} {x : L} : F.IsConnection A →
    F'.IsConnection A' → s x < 2 * r → (∀ y, max 0 (s y) = max 0 (s x) → A (X.left y) = A' y) →
      P.term l A (X.left x) = P'.term (π l) A' x
  condition_eq (l : Λ) {A : M → FormSpace} {A' : L → FormSpace} : F.theory.IsField A →
    F'.theory.IsField A' → (∀ y, s y < r → A (X.left y) = A' y) →
      ϖ (P.condition l A) = P'.condition (π l) A'

/-- **A glued problem**: on both halves the problem `P` is a given one.  Its parameters and
conditions are the pairs of those on the halves. -/
structure IsGluedProblem [FiniteDimensional ℝ E''] {F'' : QuaternionBundle T''} {Λ'' Φ'' : Type*}
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
    (X : LongNeck T' s T'' s' T r) (P : Problem F.theory (Λ' × Λ'') (Φ' × Φ''))
    (P' : Problem F'.theory Λ' Φ') (P'' : Problem F''.theory Λ'' Φ'') : Prop where
  left : X.IsHalfProblem P P' (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'')
  right : X.swap.IsHalfProblem P P'' (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'')

variable {X : LongNeck T' s T'' s' T r} {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ' Φ'}
  {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}

open QuaternionBundle

omit [I''.Boundaryless] in
theorem IsHalfProblem.isIdentification_imaginaryForms (h : X.IsHalfProblem P P' π ϖ) :
    F'.imaginaryForms.IsIdentification F.imaginaryForms X.left :=
  h.isIdentification.forms.restrict _ _

variable {z : Λ × (M → FormSpace)} {a : L → FormSpace} {d w' : L → ImaginaryForm 4}
  {w : M → ImaginaryForm 4} {x : L}

/-- Fields stay fields when a bounded form is added. -/
private theorem isField_add {A : M → FormSpace} (hA : F.theory.IsField A)
    (hw : F.imaginaryForms.IsSmooth w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) :
    F.theory.IsField (A + fun x => toForm (w x)) := by
  obtain ⟨K, hK⟩ := hA.2
  refine ⟨hA.1.add (F.isConnection_toForm hw), K + C, fun x => (norm_add_le _ _).trans ?_⟩
  exact add_le_add (hK x) ((toForm.norm_map _).trans_le (hC x))


omit [I''.Boundaryless] in
/-- The equations on the left half, near connections which differ by `d` on the neck. -/
private theorem sliceEquation_eq (h : X.IsHalfProblem P P' π ϖ) (hP' : P'.IsSlicewise s)
    (hz : F.IsConnection z.2) (ha : F'.IsConnection a) (hd : F'.imaginaryForms.IsSmooth d)
    (hd0 : ∀ x, s x < r / 2 → d x = 0)
    (hzd : ∀ x, s x < 7 / 4 * r → z.2 (X.left x) = a x + toForm (d x))
    (hw : F.imaginaryForms.IsSmooth w) (hw' : F'.imaginaryForms.IsSmooth w')
    (hww' : ∀ x, s x < 7 / 4 * r → w' x = w (X.left x)) (l : Λ) (hx : s x < 7 / 4 * r) :
    P.sliceEquation z (l, fun y => toForm (w y)) (X.left x) =
      P'.sliceEquation (π z.1, a) (π l, fun y => toForm (d y) + toForm (w' y)) x +
        scalarPart (formBracket (toForm (d x)) (toForm (w' x)) -
          F'.deformation a (fun y => toForm (d y)) x) := by
  have hr := X.pos
  have hc : Continuous s := X.isNeckTime_left.contMDiff.continuous
  have hxs : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (by linarith)
  have hG (l : Λ) : ∀ x ∈ X.left.source, (P.metric l).toFun (X.left x) =
      (P'.metric (π l)).toFun x := fun x hx => by
    rw [X.isNeckHalf_left.source_eq] at hx
    exact h.metric_eq l hx
  have hw1 := F.isConnection_toForm hw
  have hd1 := F'.isConnection_toForm hd
  have hw1' := F'.isConnection_toForm hw'
  have hA : F.IsConnection (z.2 + fun y => toForm (w y)) := hz.add hw1
  have hB : F'.IsConnection (a + fun y => toForm (d y) + toForm (w' y)) := ha.add (hd1.add hw1')
  have h1 {y : L} (hy : s y < 7 / 4 * r) : (z.2 + fun y => toForm (w y)) (X.left y) =
      (a + fun y => toForm (d y) + toForm (w' y)) y := by
    rw [Pi.add_apply, Pi.add_apply, hzd y hy, hww' y hy, add_assoc]
  have h2 : P.equation (z + (l, fun y => toForm (w y))) (X.left x) =
      P'.equation ((π z.1, a) + (π l, fun y => toForm (d y) + toForm (w' y))) x := by
    have h3 := equation_comp h.isIdentification (hG (z.1 + l)) hxs (hA.1.isSmoothAt _)
      (A' := a + fun y => toForm (d y) + toForm (w' y)) (by
        filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with y hy
        exact h1 hy)
    have h4 := h.term_eq (z.1 + l) hA hB (hx.trans (by linarith)) fun y hy => h1 <| by
      rcases lt_or_ge 0 (s y) with h0 | h0
      · rw [max_eq_right h0.le] at hy
        rcases max_eq_iff.1 hy.symm with h5 | h5
        · linarith
        · exact h5.1.symm ▸ hx
      · linarith
    rw [map_add] at h3 h4
    exact congrArg₂ (· + ·) h3.symm h4
  rw [Problem.sliceEquation, Problem.sliceEquation, h2, add_assoc]
  refine congrArg _ ?_
  have h3 := fixing_comp h.isIdentification (hG z.1) hxs (A := z.2) (A' := a) (hw1.1.isSmoothAt _)
    (a' := fun y => toForm (w' y)) (by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with y hy
      exact congrArg toForm (hww' y hy).symm)
  have h4 := F'.fixing_add (P'.metric (π z.1)) a (hd1.1.isSmoothAt x) (hw1'.1.isSmoothAt x)
  refine Eq.trans ?_ (congrArg (· + _) h4.symm)
  dsimp only
  rw [h3]
  rw [fixing_eq (P'.metric (π z.1)) a (fun y => toForm (d y))]
  rcases lt_or_ge 0 (s x) with h0 | h0
  · have h5 : (P'.metric (π z.1)).toFun x = 1 := hP'.metric_eq_one _ h0.le
    have h6 := (hG z.1 x hxs).trans h5
    rw [deformation_stretch (isOpen_lt continuous_const hc)
      (fun y hy => hP'.metric_eq_one _ (le_of_lt hy)) h0 _ (hd1.1.isSmoothAt x),
      MetricFrame.Stretch.components_of_eq_one _ _ h5,
      MetricFrame.Stretch.components_of_eq_one _ _ h6,
      MetricFrame.Stretch.components_of_eq_one _ _ h6, hzd x hx, hww' x hx, sub_add_cancel_left,
      map_neg, neg_apply, map_neg, map_sub scalarPart]
    abel
  · have h5 : (fun y => toForm (d y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (by linarith : s x < r / 2)]
        with y hy
      rw [hd0 y hy, map_zero, Pi.zero_apply]
    have h6 : (P'.metric (π z.1)).components (fun y => toForm (d y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [h5] with y hy
      ext i : 1
      rw [MetricFrame.Stretch.components_apply, hy]
      simp
    have h7 : (P'.metric (π z.1)).components a x = (P.metric z.1).components z.2 (X.left x) := by
      ext i : 1
      rw [MetricFrame.Stretch.components_apply, MetricFrame.Stretch.components_apply, hzd x hx,
        hd0 x (by linarith), map_zero, add_zero, hG z.1 x hxs]
    rw [deformation_eq_zero _ h5, deformation_eq_zero _ h6, h7, sub_self, hd0 x (by linarith)]
    simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]

omit [I''.Boundaryless] in
/-- Functions on the orbifold and on the left half which are close before the end of the neck. -/
private theorem norm_leftLp_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (X : LongNeck T' s T'' s' T r) {c : ℝ} {v : Lp W 2 T.volume}
    {u : Lp W 2 T'.volume} {g : Lp V 2 T'.volume}
    (h : ∀ᵐ x ∂T'.volume, s x < 7 / 4 * r → ‖v (X.left x) - u x‖ ≤ c * ‖g x‖) (hc : 0 ≤ c) :
    ‖X.leftLp W v - X.trimLp W u‖ ≤ c * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, Lp.coeFn_sub (X.leftLp W v) (X.trimLp W u),
    (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).coeFn_cutLp v,
    (X.isSharedCutoff_edge_self (11 / 16)).coeFn_cutLp u] with x h1 h2 h3 h4
  rw [h2, Pi.sub_apply]
  refine (congrArg norm (congrArg₂ (· - ·) h3 h4)).trans_le ?_
  rw [OpenPartialHomeomorph.refl_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rcases lt_or_ge (s x) (7 / 4 * r) with h5 | h5
  · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_edge_le _ _)).trans (h1 h5)
  · rw [edge_eq_zero, abs_zero, zero_mul]
    · positivity
    · rw [le_sub_iff_add_le, le_div_iff₀ X.pos]
      linarith

variable [T2Space L] {S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
  {S' : Λ' × F'.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
  {δ : F'.imaginaryForms.jets} {ε : ℝ}

omit [I''.Boundaryless] in
/-- Smooth forms on the left half, cut off late. -/
theorem IsHalfProblem.exists_isJet_leftJets (h : X.IsHalfProblem P P' π ϖ)
    {J : F.imaginaryForms.jets} (hJ : F.imaginaryForms.IsJet J.1 w) : ∃ w', F'.imaginaryForms.IsJet
      (X.leftJets h.isIdentification_imaginaryForms J).1 w' ∧
        (∀ y, s y < 7 / 4 * r → w' y = w (X.left y)) ∧ ∀ y, ‖w' y‖ ≤ ‖w (X.left y)‖ := by
  refine ⟨_, (X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).isJet_cutJets
    h.isIdentification_imaginaryForms hJ, fun y hy => ?_, fun y => ?_⟩
  · rw [edge_eq_one, one_smul]
    rw [sub_le_iff_le_add, div_le_iff₀ X.pos]
    linarith
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_edge_le _ _)

omit [I''.Boundaryless] in
/-- The slice maps at smooth forms. -/
private theorem ae_toForm_apply (h : X.IsHalfProblem P P' π ϖ) (hP' : P'.IsSlicewise s)
    (hz : F.theory.IsField z.2) (ha : F'.theory.IsField a) (hδ : F'.imaginaryForms.IsJet δ.1 d)
    (hd0 : ∀ x, s x < r / 2 → d x = 0)
    (hzd : ∀ x, s x < 7 / 4 * r → z.2 (X.left x) = a x + toForm (d x)) (hS : P.IsSliceMap z S)
    (hS' : P'.IsSliceMap (π z.1, a) S') (l : Λ) {J : F.imaginaryForms.jets}
    (hJ : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T'.volume, s x < 7 / 4 * r →
      toForm ((S (l, J)).1 (X.left x)) =
        toForm ((S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J))).1 x) +
          scalarPart (formBracket (toForm (d x)) (toForm (w (X.left x))) -
            F'.deformation a (fun y => toForm (d y)) x) := by
  obtain ⟨w', hJ', hww', -⟩ := h.exists_isJet_leftJets hJ
  have h1 : (0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J) =
      (π l, δ + X.leftJets h.isIdentification_imaginaryForms J) := Prod.ext (zero_add _) rfl
  filter_upwards [h.isIdentification.toIsIdentification.ae_comp (hS.apply_eq l hJ).1,
    (hS'.apply_eq (π l) (J := δ + X.leftJets h.isIdentification_imaginaryForms J)
      (hδ.add hJ')).1] with x h2 h3 hx
  have hxs : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (by linarith [X.pos])
  rw [h1]
  refine (h2 hxs).trans (Eq.trans ?_ (congrArg (· + _) h3.symm))
  have h4 := sliceEquation_eq h hP' hz.1 ha.1 hδ.isSmooth hd0 hzd hJ.isSmooth hJ'.isSmooth hww' l hx
  rw [hww' x hx] at h4
  refine h4.trans (congrArg (fun b => P'.sliceEquation (π z.1, a) (π l, b) x + _)
    (funext fun y => ?_))
  exact (map_add toForm _ _).symm

omit [I''.Boundaryless] in
/-- The conditions at smooth forms. -/
private theorem snd_apply (h : X.IsHalfProblem P P' π ϖ) (hz : F.theory.IsField z.2)
    (ha : F'.theory.IsField a) (hδ : F'.imaginaryForms.IsJet δ.1 d) (hdε : ∀ x, ‖d x‖ ≤ ε)
    (hzd : ∀ x, s x < 7 / 4 * r → z.2 (X.left x) = a x + toForm (d x)) (hS : P.IsSliceMap z S)
    (hS' : P'.IsSliceMap (π z.1, a) S') (l : Λ) {J : F.imaginaryForms.jets}
    (hJ : F.imaginaryForms.IsJet J.1 w) (hw : HasCompactSupport w) :
    ϖ (S (l, J)).2 = (S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J))).2 := by
  obtain ⟨w', hJ', hww', hw'⟩ := h.exists_isJet_leftJets hJ
  have h1 : (0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J) =
      (π l, δ + X.leftJets h.isIdentification_imaginaryForms J) := Prod.ext (zero_add _) rfl
  obtain ⟨C, hC⟩ := hJ.isSmooth.continuous_norm.bddAbove_range_of_hasCompactSupport hw.norm
  have hwC (x : M) : ‖w x‖ ≤ C := hC ⟨x, rfl⟩
  have hA := isField_add hz hJ.isSmooth hwC
  have hA' := isField_add ha (hδ.isSmooth.add hJ'.isSmooth) (C := ε + C) fun x =>
    (norm_add_le _ _).trans (add_le_add (hdε x) ((hw' x).trans (hwC _)))
  rw [h1]
  refine (congrArg ϖ (hS.apply_eq l hJ).2).trans (Eq.trans ?_ (hS'.apply_eq (π l)
    (J := δ + X.leftJets h.isIdentification_imaginaryForms J) (hδ.add hJ')).2.symm)
  refine (h.condition_eq (z.1 + l) hA hA' fun y hy => ?_).trans
    (congrArg (P'.condition · _) (map_add π z.1 l))
  have hr := X.pos
  rw [Pi.add_apply, Pi.add_apply, hzd y (by linarith), ← hww' y (by linarith), add_assoc]
  exact congrArg _ (map_add toForm _ _).symm

omit [I''.Boundaryless] in
/-- The slice maps at two smooth forms. -/
private theorem norm_sub_le (h : X.IsHalfProblem P P' π ϖ) (hP' : P'.IsSlicewise s)
    (hz : F.theory.IsField z.2) (ha : F'.theory.IsField a) (hδ : F'.imaginaryForms.IsJet δ.1 d)
    (hd0 : ∀ x, s x < r / 2 → d x = 0) (hdε : ∀ x, ‖d x‖ ≤ ε)
    (hzd : ∀ x, s x < 7 / 4 * r → z.2 (X.left x) = a x + toForm (d x)) (hS : P.IsSliceMap z S)
    (hS' : P'.IsSliceMap (π z.1, a) S') {l l' : Λ} {J J' : F.imaginaryForms.jets}
    {v : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) (hw : HasCompactSupport w)
    (hJ' : F.imaginaryForms.IsJet J'.1 v) (hv : HasCompactSupport v) {c : ℝ} (hε : 32 * ε ≤ c)
    (hc : 0 ≤ c) :
    ‖X.restrict _ ϖ (S (l, J) - S (l', J')) - X.trim _ Φ'
      (S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J)) -
        S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l', J')))‖ ≤
          c * ‖(l, J) - (l', J')‖ := by
  have h1 := ae_toForm_apply h hP' hz ha hδ hd0 hzd hS hS' l hJ
  have h2 := ae_toForm_apply h hP' hz ha hδ hd0 hzd hS hS' l' hJ'
  have h3 := snd_apply h hz ha hδ hdε hzd hS hS' l hJ hw
  have h4 := snd_apply h hz ha hδ hdε hzd hS hS' l' hJ' hv
  generalize S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J)) = p at h1 h3 ⊢
  generalize S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l', J')) = q at h2 h4 ⊢
  generalize S (l, J) = p' at h1 h3 ⊢
  generalize S (l', J') = q' at h2 h4 ⊢
  have hj := h.isIdentification.toIsIdentification
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (norm_leftLp_sub_le X (v := p'.1 - q'.1) (u := p.1 - q.1)
      (g := hj.carryLp _ (F.imaginaryForms.jetValue (J - J'))) ?_ hc).trans
      (mul_le_mul_of_nonneg_left ((hj.norm_carryLp_le _).trans
        ((MetricBundle.norm_jetValue_le _).trans (norm_snd_le ((l, J) - (l', J'))))) hc)
    filter_upwards [h1, h2, hj.ae_comp (Lp.coeFn_sub p'.1 q'.1), Lp.coeFn_sub p.1 q.1,
      hj.coeFn_carryLp (F.imaginaryForms.jetValue (J - J')),
      hj.ae_comp (hJ.sub hJ').fst_ae_eq] with x a1 a2 a3 a4 a5 a6 hx
    have hxs : x ∈ X.left.source := by
      rw [X.isNeckHalf_left.source_eq]
      exact hx.trans (by linarith [X.pos])
    have a7 : F.imaginaryForms.jetValue (J - J') (X.left x) = w (X.left x) - v (X.left x) := a6 hxs
    rw [a3 hxs, a4, a5, indicator_of_mem hxs, Function.comp_apply, a7, Pi.sub_apply, Pi.sub_apply,
      ← toForm.norm_map, map_sub, map_sub, map_sub, a1 hx, a2 hx]
    have a8 (p q f g h : FormSpace) : p + scalarPart (f - h) - (q + scalarPart (g - h)) - (p - q) =
        scalarPart (f - g) := by
      rw [map_sub, map_sub, map_sub]
      abel
    rw [a8, ← map_sub, ← map_sub]
    refine (norm_scalarPart_le _).trans ((PropertyP.norm_formBracket_le _ _).trans ?_)
    rw [toForm.norm_map, toForm.norm_map, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hdε x) (by norm_num)).trans hε)
      (norm_nonneg _)
  · have h5 : ϖ (p'.2 - q'.2) - (p.2 - q.2) = 0 := by rw [map_sub, h3, h4, sub_self]
    exact (congrArg norm h5).trans_le (norm_zero.trans_le (by positivity))

omit [I''.Boundaryless] in
/-- **The slice map on the left half** is that of the left half, near connections which are close to
the one on the left half. -/
theorem IsHalfProblem.isHalfMap (h : X.IsHalfProblem P P' π ϖ) (hP' : P'.IsSlicewise s)
    (hz : F.theory.IsField z.2) (ha : F'.theory.IsField a) (hA : X.IsNear z.2 a δ ε)
    (hS : P.IsSliceMap z S) (hS' : P'.IsSliceMap (π z.1, a) S') {c : ℝ} (hε : 32 * ε ≤ c)
    (hc : ‖F'.deformationOperator ha.1 ha.2‖ * ‖δ‖ ≤ c) :
    X.IsHalfMap h.isIdentification_imaginaryForms π ϖ S S' δ c := by
  obtain ⟨d, hδ, hd0, hdε, hzd⟩ := hA
  constructor
  · intro ⟨l, J⟩ ⟨l', J'⟩
    have h1 := hS.continuous
    have h2 := hS'.continuous
    refine MetricBundle.jets_induction (P := fun J => ‖X.restrict _ ϖ (S (l, J) - S (l', J')) -
      X.trim _ Φ' (S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J)) -
        S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l', J')))‖ ≤
          c * ‖(l, J) - (l', J')‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
    refine MetricBundle.jets_induction (P := fun J' => ‖X.restrict _ ϖ (S (l, J) - S (l', J')) -
      X.trim _ Φ' (S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l, J)) -
        S' ((0, δ) + X.toHalf h.isIdentification_imaginaryForms π (l', J')))‖ ≤
          c * ‖(l, J) - (l', J')‖) (isClosed_le (by fun_prop) (by fun_prop))
            (fun J' v hv hJ' => ?_) J'
    exact norm_sub_le h hP' hz ha hδ hd0 hdε hzd hS hS' hJ hw hJ' hv hε
      (le_trans (by positivity) hc)
  · have h1 := ae_toForm_apply h hP' hz ha hδ hd0 hzd hS hS' 0 (J := 0) .zero
    have h2 := snd_apply h hz ha hδ hdε hzd hS hS' 0 (J := 0) .zero .zero
    have h3 : (0, δ) + X.toHalf h.isIdentification_imaginaryForms π (0, 0) = (0, δ) := by
      rw [Prod.mk_zero_zero, map_zero, add_zero]
    rw [h3] at h1 h2
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine (norm_leftLp_sub_le X (v := (S 0).1) (u := (S' (0, δ)).1)
        (g := F'.deformationOperator ha.1 ha.2 δ) (c := 1) ?_ zero_le_one).trans ?_
      · filter_upwards [h1, F'.toForm_deformationOperator ha.1 ha.2 hδ] with x a1 a2 hx
        have a3 : toForm ((S 0).1 (X.left x)) = _ := a1 hx
        rw [one_mul, ← toForm.norm_map, map_sub, a3, ← toForm.norm_map, a2, Pi.zero_apply, map_zero,
          map_zero, zero_sub, map_neg, add_sub_cancel_left, norm_neg]
        exact norm_scalarPart_le _
      · rw [one_mul]
        exact ((F'.deformationOperator ha.1 ha.2).le_opNorm δ).trans hc
    · have h5 : ϖ (S 0).2 - (S' (0, δ)).2 = 0 := sub_eq_zero.2 h2
      exact (congrArg norm h5).trans_le (norm_zero.trans_le (le_trans (by positivity) hc))

omit [I''.Boundaryless] in
/-- **The linearised problem on the left half** is that of the left half, if the connections agree
there. -/
theorem IsHalfProblem.isHalf (h : X.IsHalfProblem P P' π ϖ) (hP' : P'.IsSlicewise s)
    (hz : F.theory.IsField z.2) (ha : F'.theory.IsField a)
    (hza : ∀ x, s x < 7 / 4 * r → z.2 (X.left x) = a x)
    {D : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    {D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    (hD : P.IsLinearization z D) (hD' : P'.IsLinearization (π z.1, a) D') :
    X.IsHalf h.isIdentification_imaginaryForms π ϖ D D' 0 := by
  intro ⟨l, J⟩
  refine MetricBundle.jets_induction (P := fun J => ‖X.restrict _ ϖ (D (l, J)) - X.trim _ Φ'
    (D' (X.toHalf h.isIdentification_imaginaryForms π (l, J)))‖ ≤ 0 * ‖(l, J)‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
  have hr := X.pos
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖w x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hJ.isSmooth.continuous_norm.bddAbove_range_of_hasCompactSupport hw.norm
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  obtain ⟨w', hJ', hww', hw'⟩ := h.exists_isJet_leftJets hJ
  obtain ⟨h1, h2⟩ := hD l J w hJ
  obtain ⟨h3, h4⟩ := hD' (π l) (X.leftJets h.isIdentification_imaginaryForms J) w' hJ'
  have hj := h.isIdentification.toIsIdentification
  rw [zero_mul]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (norm_leftLp_sub_le X (v := (D (l, J)).1)
      (u := (D' (π l, X.leftJets h.isIdentification_imaginaryForms J)).1)
      (g := (0 : Lp ℝ 2 T'.volume)) (c := 0) ?_ le_rfl).trans_eq (zero_mul _)
    filter_upwards [hj.ae_comp h1, h3] with x a1 a2 hx
    have hxs : x ∈ X.left.source := by
      rw [X.isNeckHalf_left.source_eq]
      exact hx.trans (by linarith)
    have a3 := a2.congr_of_eventuallyEq (.of_forall fun σ => ?_) |>.unique (a1 hxs)
    · rw [zero_mul, norm_le_zero_iff, sub_eq_zero]
      exact (toForm.injective a3).symm
    · have a4 := sliceEquation_eq h hP' hz.1 ha.1 (d := 0) F'.imaginaryForms.isSmooth_zero
        (fun _ _ => rfl) (fun y hy => by rw [hza y hy, Pi.zero_apply, map_zero, add_zero])
        (hJ.isSmooth.const_smul σ) (hJ'.isSmooth.const_smul σ)
        (fun y hy => congrArg (σ • ·) (hww' y hy)) (σ • l) hx
      have a5 : F'.deformation a (fun y => toForm ((0 : L → ImaginaryForm 4) y)) x = 0 :=
        deformation_eq_zero _ (.of_forall fun _ => map_zero _)
      rw [a5] at a4
      simp only [Pi.zero_apply, map_zero, zero_add, zero_apply, sub_zero, smul_zero, add_zero,
        map_smul] at a4
      exact a4
  · have h5 := (ϖ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).congr_of_eventuallyEq
      (.of_forall fun σ => ?_) |>.unique h4
    · exact (congrArg norm (sub_eq_zero.2 h5)).trans_le norm_zero.le
    · have h6 (x : M) : ‖σ • w x‖ ≤ |σ| * C := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg σ)
      have h7 (x : L) : ‖σ • w' x‖ ≤ |σ| * C := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hw' x).trans (hC _)) (abs_nonneg σ)
      have h8 := h.condition_eq (z.1 + σ • l) (isField_add hz (hJ.isSmooth.const_smul σ) h6)
        (isField_add ha (hJ'.isSmooth.const_smul σ) h7) fun y hy => by
          rw [Pi.add_apply, Pi.add_apply, hza y (by linarith), hww' y (by linarith)]
      rw [map_add, map_smul] at h8
      simp only [map_smul] at h8
      exact h8.symm

end FurtherProofs.Orbifold.LongNeck
