/-
Perturbations on longer and longer necks whose averages have one bound.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# Averages on longer and longer necks

The estimates of a perturbation contain averages of the variation of the connection.  On longer and
longer necks these averages may be chosen such that they have one bound, if the terms on both halves
are given.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.withAverages`: the same perturbation with other
  averages.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_averages`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}

/-- **The term of `P` with the averages of `Q`**, if both terms are the same at the connections. -/
def Perturbation.withAverages (P Q : Perturbation F)
    (h : ∀ A, F.IsConnection A → Q.toFun A = P.toFun A) : Perturbation F :=
  { Q with
    toFun := P.toFun
    support := P.support
    isSmooth := P.isSmooth
    apply_zero := P.apply_zero
    re_eq_zero := P.re_eq_zero
    eq_zero := P.eq_zero
    enorm_mul_sub_le := fun x hA hB hf => h _ hA ▸ h _ hB ▸ Q.enorm_mul_sub_le x hA hB hf
    enorm_le := fun x hA => h _ hA ▸ Q.enorm_le x hA
    enorm_gradient_le := fun x hA => h _ hA ▸ Q.enorm_gradient_le x hA
    enorm_sub_le := fun x hA ha => h _ (hA.add ha) ▸ h _ hA ▸ Q.enorm_sub_le x hA ha
    orderSize_le := fun m => (Q.orderSize_le m).imp fun _ hC A x R hA => h _ hA ▸ hC A x R hA }

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {r a : ℝ} {X : LongNeck T' s T'' s' T r}
  {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

/-- The terms on the left half, up to the middle of the neck. -/
private theorem IsHalfProblem.agreesOnHalf [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
    [BorelSpace L] {P' : Perturbation F'} {c : Λ → (M → FormSpace) → Φ}
    {c' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ) :
    X.AgreesOnHalf F F' P.toFun P'.toFun := by
  intro A A' hA hA' hAA' x hx
  have h1 := h.term_eq 0 hA hA' (x := x) (by linarith [X.pos]) fun y hy => hAA' y <|
    (le_max_right 0 (s y)).trans (hy.trans_le (max_le X.pos.le hx))
  simpa only [Family.problem_term, Perturbation.family_term] using h1

variable [SigmaCompactSpace L] [T2Space L] [FiniteDimensional ℝ E₂] [SigmaCompactSpace R]
  [T2Space R]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Terms which are the same on both halves are the same. -/
private theorem AgreesOnHalf.eq {Q Q' : (M → FormSpace) → M → FormSpace}
    {Q₁ : (L → FormSpace) → L → FormSpace} {Q₂ : (R → FormSpace) → R → FormSpace}
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hr : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (h : X.AgreesOnHalf F F' Q Q₁) (h' : X.AgreesOnHalf F F' Q' Q₁)
    (h₁ : X.swap.AgreesOnHalf F F'' Q Q₂) (h₁' : X.swap.AgreesOnHalf F F'' Q' Q₂)
    {A : M → FormSpace} (hA : F.IsConnection A) : Q A = Q' A := by
  funext y
  have h0 : r < 2 * r := by linarith [X.pos]
  rcases le_or_gt (X.time y) 0 with hy | hy
  · obtain ⟨B, hB, hBA⟩ := exists_isConnection_left hl hA h0
    obtain ⟨h2, h3⟩ := X.isNeckHalf_left.apply_symm (hy.trans_lt X.pos)
    have h4 (x) (hx : s x ≤ r) : A (X.left x) = B x := (hBA x hx).eq_of_nhds.symm
    rw [← X.left.right_inv h2]
    exact (h hA hB h4 _ (by linarith)).trans (h' hA hB h4 _ (by linarith)).symm
  · obtain ⟨B, hB, hBA⟩ := exists_isConnection_left (X := X.swap) hr hA h0
    obtain ⟨h2, h3⟩ := X.isNeckHalf_right.apply_symm (y := y) (by linarith [X.pos])
    have h4 (x) (hx : s' x ≤ r) : A (X.right x) = B x := (hBA x hx).eq_of_nhds.symm
    rw [← X.right.right_inv h2]
    exact (h₁ hA hB h4 _ (by linarith)).trans (h₁' hA hB h4 _ (by linarith)).symm

variable [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] {P' : Perturbation F'} {P'' : Perturbation F''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}

/-- **The averages on one neck**, with the sum of the bounds on both halves. -/
private theorem IsGluedProblem.exists_averages [BoundarylessManifold I M] [SigmaCompactSpace M]
    {c : Λ' × Λ'' → (M → FormSpace) → Φ' × Φ''}
    (h : X.IsGluedProblem ((P.family (Λ' × Λ'')).problem c) ((P'.family Λ').problem c')
      ((P''.family Λ'').problem c'')) {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (ha : 0 < a) (hr : a + 2 ≤ r)
    (h' : (P'.family Λ').IsCylindricalAfter W' a)
    (h'' : (P''.family Λ'').IsCylindricalAfter W'' a) :
    ∃ Q : Perturbation F, Q.toFun = P.toFun ∧ (Q.family Unit).IsCylindrical W ∧
      Q.majorant.bound = P'.majorant.bound + P''.majorant.bound := by
  obtain ⟨r, rfl⟩ : ∃ r₁, r = r₁ + a := ⟨r - a, (sub_add_cancel r a).symm⟩
  obtain ⟨Q, h1, h2, h3, h4⟩ := hX.exists_perturbation hW (by linarith) ha h' h''
  have h5 {A} (hA : F.IsConnection A) : Q.toFun A = P.toFun A :=
    h1.eq hX.isIdentification_left hX.isIdentification_right h.left.agreesOnHalf h2
      h.right.agreesOnHalf hA
  refine ⟨P.withAverages Q fun _ => h5, rfl, ?_, h3⟩
  obtain ⟨R₁, h6⟩ := (h4.of_late ha.le).isAdapted
  obtain ⟨R₂, h7, -⟩ := (h4.of_late ha.le).exists_isLocalOver
  exact ⟨fun _ _ => Matrix.PosDef.one, ⟨R₁, fun k A hA t y ht =>
    (congrFun (h5 hA) _).symm.trans (h6 k A hA t y ht)⟩, R₂, h7, Empty.rec⟩

/-- **On longer and longer necks** there are averages with one bound. -/
theorem IsStretching.exists_averages {ι : Type*} {l : Filter ι} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, SigmaCompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
    {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    {P : ∀ i, Perturbation (F i)}
    {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
    {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) :
    ∃ Q : ∀ i, Perturbation (F i), (∀ i, (Q i).toFun = (P i).toFun) ∧ ∀ᶠ i in l,
      ((Q i).family Unit).IsCylindrical (W i) ∧
        (Q i).majorant.bound = P'.majorant.bound + P''.majorant.bound := by
  obtain ⟨a, ha, h1, h2⟩ := ((eventually_gt_atTop 0).and
    (h.isCylindrical_left.eventually.and h.isCylindrical_right.eventually)).exists
  have h3 (i : ι) : ∃ Q : Perturbation (F i), Q.toFun = (P i).toFun ∧ (a + 2 ≤ r i →
      (Q.family Unit).IsCylindrical (W i) ∧
        Q.majorant.bound = P'.majorant.bound + P''.majorant.bound) := by
    by_cases hi : a + 2 ≤ r i
    · obtain ⟨Q, hQ, h3⟩ := (h.isGluedProblem i).exists_averages (h.joinsEnds i) (h.hasOuterEnds i)
        ha hi h1 h2
      exact ⟨Q, hQ, fun _ => h3⟩
    · exact ⟨P i, rfl, fun h => (hi h).elim⟩
  choose Q hQ h3 using h3
  exact ⟨Q, hQ, (h.tendsto.eventually_ge_atTop (a + 2)).mono h3⟩

end LongNeck

end FurtherProofs.InstantonKnot
