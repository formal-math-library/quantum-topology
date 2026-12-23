/-
Slice maps of the problem with self-dual forms as parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.AddedForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FormJets

/-!
# Slice maps with self-dual forms as parameters

If self-dual forms are parameters of the Seiberg-Witten equations, the slice map and the linearised
problem are those for one of the forms, with one more term which is linear in the forms.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isGaugeInvariant_universal`: invariance under
  gauge transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isLinearization_universal`: the linearised
  problem.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isSecondSliceMap_universal`: the slice
  map.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : W →ₗ[ℝ] M → PairSpace} {w : W}
  (hη : S.IsForm (η w)) {Φ : Type*} {f : Λ → Φ} {l : Λ} {u : M → PairSpace}

/-- The equation with gauge fixing. -/
private theorem sliceEquation_universal (w' : W) (l : Λ) (y : (W × Λ) × (M → PairSpace)) (x : M) :
    (P.universal b η f).sliceEquation ((w', l), u) y x =
      ((P.addForm hb hη).problem fun l _ => f l).sliceEquation (l, u) (y.1.2, y.2) x +
        b (l + y.1.2) • η (w' + y.1.1 - w) x := by
  have h1 := P.addForm_term hb hη (l + y.1.2) (u + y.2) x
  show S.theory.equation (P.metric (l + y.1.2)) (u + y.2) x + (P.term (l + y.1.2) (u + y.2) x +
    b (l + y.1.2) • η (w' + y.1.1) x) + S.theory.fixing (P.metric l) u y.2 x =
      S.theory.equation (P.metric (l + y.1.2)) (u + y.2) x + (P.addForm hb hη).term (l + y.1.2)
        (u + y.2) x + S.theory.fixing (P.metric l) u y.2 x + b (l + y.1.2) • η (w' + y.1.1 - w) x
  rw [h1, map_sub, Pi.sub_apply, smul_sub]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

include hb in
omit hη in
/-- **The problem is invariant** under gauge transformations. -/
theorem isGaugeInvariant_universal (hη : ∀ w, S.IsForm (η w)) (hf : ContDiff ℝ ∞ f) :
    IsGaugeInvariant (P.universal b η f) where
  term_gauge l x hg h1 hu := by
    have h := (P.addForm hb (hη l.1)).term_gauge hg h1 hu l.2 x
    rwa [addForm_term, addForm_term] at h
  isCondition := S.theory.isCondition_of_contDiff (hf.comp contDiff_snd)

omit hη in
/-- The slice map for another form. -/
theorem isSecondEquation_of_universal {Ψ : (W × Λ) × S.pairs.secondJets → S.targets.jets × Φ}
    (hΨ : (P.universal b η f).IsSecondSliceMap S.targets ((w, l), u) Ψ) (hΨc : ContDiff ℝ ∞ Ψ)
    {w' : W} (hη : S.IsForm (η (w + w'))) :
    ((P.addForm hb hη).problem fun l _ => f l).IsSecondEquation S.targets (l, u)
      fun y => (Ψ ((w', y.1), y.2)).1 where
  contDiff := by fun_prop
  coeFn_apply l' J a hJ := by
    filter_upwards [(hΨ.apply_eq (w', l') hJ).1] with x hx
    refine hx.trans ((sliceEquation_universal hb hη (w + w') (l + l') (0, a) x).trans ?_)
    have h1 : b (l + l' + 0) • η (w + w' + 0 - (w + w')) x = 0 := by simp
    exact (congrArg (((P.addForm hb hη).problem fun l _ => f l).sliceEquation
      (l + l', u) (0, a) x + ·) h1).trans (add_zero _)

variable {A : W →L[ℝ] S.targets.jets}
  (hA : ∀ w, S.targets.IsJet (A w).1 (η w))
include hA

/-- **The linearised problem** with self-dual forms as parameters. -/
theorem exists_isLinearization_universal {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : ((P.addForm hb hη).problem fun l _ => f l).IsLinearization (l, u) L) :
    ∃ L', (P.universal b η f).IsLinearization ((w, l), u) L' ∧
      ∀ w' l' J, L' ((w', l'), J) = L (l', J) + (b l • S.targets.jetValue (A w'), 0) := by
  refine ⟨L ∘L (ContinuousLinearMap.snd ℝ W Λ).prodMap (.id ℝ S.pairs.jets) +
    .inl ℝ (Lp PairSpace 2 T.volume) Φ ∘L (b l • (S.targets.jetValue ∘L A)) ∘L .fst ℝ W Λ ∘L
      .fst ℝ (W × Λ) S.pairs.jets, ?_, fun w' l' J => rfl⟩
  rintro ⟨w', l'⟩ J a hJ
  obtain ⟨h1, h2⟩ := hL l' J a hJ
  have h3 : HasDerivAt (fun s : ℝ => b (l + s • l') * s) (b l) 0 := by
    have h4 : DifferentiableAt ℝ (fun s : ℝ => b (l + s • l')) 0 :=
      (hb.differentiable (by simp)).differentiableAt.comp (0 : ℝ) (by fun_prop)
    exact (h4.hasDerivAt.mul (hasDerivAt_id 0)).congr_deriv (by simp)
  refine ⟨?_, h2.congr_deriv (add_zero _).symm⟩
  filter_upwards [h1, (hA w').fst_ae_eq, Lp.coeFn_smul (b l) (S.targets.jetValue (A w')),
    Lp.coeFn_add (L (l', J)).1 (b l • S.targets.jetValue (A w'))] with x h4 h5 h6 h7
  refine ((h4.add (h3.smul_const (η w' x))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  · exact (h7.trans (congrArg ((L (l', J)).1 x + ·) (h6.trans (congrArg (b l • ·) h5)))).symm
  · have h8 : b (l + s • l') • η (w + s • w' - w) x = (b (l + s • l') * s) • η w' x := by
      rw [add_sub_cancel_left, map_smul, Pi.smul_apply, smul_smul]
    exact (sliceEquation_universal hb hη w l _ x).trans (congrArg (((P.addForm hb hη).problem
      fun l _ => f l).sliceEquation (l, u) (s • (l', a)) x + ·) h8)

/-- **The slice map** with self-dual forms as parameters. -/
theorem exists_isSecondSliceMap_universal (hf : ContDiff ℝ ∞ f)
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets}
    (hΨ : ((P.addForm hb hη).problem fun l _ => f l).IsSecondEquation S.targets (l, u) Ψ) :
    ∃ Ψ', (P.universal b η f).IsSecondSliceMap S.targets ((w, l), u) Ψ' ∧ ContDiff ℝ ∞ Ψ' := by
  have h1 : ContDiff ℝ ∞ fun y : (W × Λ) × S.pairs.secondJets =>
      (Ψ (y.1.2, y.2) + b (l + y.1.2) • A y.1.1, f (l + y.1.2)) := by
    have h2 := hΨ.contDiff
    fun_prop
  refine ⟨_, ⟨h1.continuous, fun y J a hJ => ⟨?_, rfl⟩⟩, h1⟩
  filter_upwards [hΨ.coeFn_apply y.2 hJ, (hA y.1).fst_ae_eq,
    Lp.coeFn_smul (b (l + y.2)) (S.targets.jetValue (A y.1)), Lp.coeFn_add
      (S.targets.jetValue (Ψ (y.2, J))) (b (l + y.2) • S.targets.jetValue (A y.1))]
    with x h4 h5 h6 h7
  have h8 : b (l + y.2 + 0) • η (w + y.1 + 0 - w) x = b (l + y.2) • η y.1 x := by
    rw [add_zero, add_zero, add_sub_cancel_left]
  refine Eq.trans ?_ (sliceEquation_universal hb hη (w + y.1) (l + y.2) (0, a) x).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) h4 h8.symm)
  show S.targets.jetValue (Ψ (y.2, J) + b (l + y.2) • A y.1) x = _
  rw [map_add, map_smul, h7]
  exact congrArg (S.targets.jetValue (Ψ (y.2, J)) x + ·) (h6.trans (congrArg (b (l + y.2) • ·) h5))

end FurtherProofs.MonopoleKnot.SpincBundle.Family
