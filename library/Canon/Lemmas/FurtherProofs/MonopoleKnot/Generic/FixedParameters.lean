/-
Regular monopoles at parameters where an added form does not change the equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm

/-!
# Parameters without further perturbations

A self-dual form whose coefficient depends on the parameter is added to the perturbations of a
family.  Where the coefficient vanishes with its derivative, neither the Seiberg-Witten equations
nor the linearised problem change.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isRegularTo_addForm`: regular families.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S.Family Λ} {b : Λ → ℝ}
  (hb : ContDiff ℝ ∞ b) {η : M → PairSpace} (hη : S.IsForm η) {c : Λ → (M → PairSpace) → Φ} {l : Λ}
  {u : M → PairSpace}

/-- The linearised problem does not change where the derivative of the coefficient vanishes. -/
private theorem isLinearization_of_addForm (h1 : fderiv ℝ b l = 0)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : ((P.addForm hb hη).problem c).IsLinearization (l, u) L) :
    (P.problem c).IsLinearization (l, u) L := by
  intro l' J a hJ
  obtain ⟨h2, h3⟩ := hL l' J a hJ
  refine ⟨h2.mono fun x hx => ?_, h3⟩
  have h4 : HasDerivAt (fun s : ℝ => b (l + s • l')) 0 0 :=
    ((hb.differentiable (by simp) l).hasFDerivAt.hasLineDerivAt l').congr_deriv (by rw [h1]; rfl)
  refine ((hx.sub (h4.smul_const (η x))).congr_deriv (by simp)).congr_of_eventuallyEq
    (.of_forall fun s => eq_sub_of_add_eq ?_)
  have h5 := P.addForm_term hb hη (l + s • l') (u + s • a) x
  show S.theory.equation (P.metric (l + s • l')) (u + s • a) x + P.term (l + s • l') (u + s • a) x +
    S.theory.fixing (P.metric l) u (s • a) x + b (l + s • l') • η x =
      S.theory.equation (P.metric (l + s • l')) (u + s • a) x +
        (P.addForm hb hη).term (l + s • l') (u + s • a) x + S.theory.fixing (P.metric l) u (s • a) x
  rw [h5, add_right_comm, add_assoc (S.theory.equation _ _ _)]

/-- **Regular families.**  The family with a further form is regular if it is so where the
coefficient of the form is positive and if the family without it is regular elsewhere. -/
theorem isRegularTo_addForm {K : Set (Λ × (M → PairSpace))} {k : ℤ} (hb0 : ∀ l, 0 ≤ b l)
    (h : (P.problem c).IsRegularTo {z | z ∈ K ∧ b z.1 = 0} k)
    (h' : ((P.addForm hb hη).problem c).IsRegularTo {z | z ∈ K ∧ b z.1 ≠ 0} k) :
    ((P.addForm hb hη).problem c).IsRegularTo K k := by
  rintro ⟨l, u⟩ ⟨hz, hzK⟩ L hL
  by_cases h0 : b l = 0
  swap
  · exact h' (l, u) ⟨hz, hzK, h0⟩ L hL
  have h1 : IsLocalMin b l := .of_forall fun m => h0.trans_le (hb0 m)
  refine h (l, u) ⟨⟨hz.isField, ?_, hz.condition_eq_zero⟩, hzK, h0⟩ L
    (isLinearization_of_addForm hb hη h1.fderiv_eq_zero hL)
  rw [← hz.equation_eq_zero]
  funext x
  have h2 : P.term l u x + b l • η x = P.term l u x := by rw [h0, zero_smul, add_zero]
  exact congrArg (S.theory.equation (P.metric l) u x + ·)
    ((P.addForm_term hb hη l u x).trans h2).symm

end FurtherProofs.MonopoleKnot.SpincBundle.Family
