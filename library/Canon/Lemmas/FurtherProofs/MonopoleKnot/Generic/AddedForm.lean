/-
The problem with self-dual forms as parameters, for one of the forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Charts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Universal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance

/-!
# The problem for one form

If self-dual forms are parameters of the Seiberg-Witten equations, the problem for one of the forms
is that of the family to which this form is added.  A monopole is regular for the second problem if
the first one is regular at it with the other parameters.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isSolution_universal`: the monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.surjective_of_isOntoOver`: regular monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasEnds.addForm`: the new family far out.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b)

/-- Far out a form with compact support does not change the perturbations. -/
theorem HasEnds.addForm {κ : Type*} {e : κ → S.End} {τ : M → ℝ} (hP : P.HasEnds e)
    (he : IsEndSystem τ fun k => (e k).toMetricEnd) {η : M → PairSpace} (hη : S.IsForm η) :
    (P.addForm hb hη).HasEnds e := by
  refine ⟨?_, hP.isConstantFarOut⟩
  obtain ⟨R, hR⟩ := hP.isAdapted
  obtain ⟨R', hR'⟩ := hη.hasCompactSupport.bddAbove_image he.contMDiff.continuous.continuousOn
  refine ⟨max R (max R' 0), fun k l v t y ht => ?_⟩
  have h1 := he.apply_map k (t, y) (((e k).toMetricEnd.mem_source_map (t, y)).2
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht))
  have h2 : (e k).map (t, y) ∉ tsupport η := fun h2 => by
    have h3 : R' < (e k).sign * t := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht
    exact (h3.trans_eq h1.symm).not_ge (hR' (mem_image_of_mem τ h2))
  rw [addForm_term, image_eq_zero_of_notMem_tsupport h2, smul_zero, add_zero]
  exact hR k l v t y ((le_max_left _ _).trans_lt ht)

variable {Φ W : Type*} {c : Λ → Φ} {η : W → M → PairSpace} {w : W} (hη : S.IsForm (η w)) {l : Λ}
  {u v : M → PairSpace}

/-- The equation for one form. -/
theorem universal_equation (l : Λ) (u : M → PairSpace) :
    (P.universal b η c).equation ((w, l), u) =
      ((P.addForm hb hη).problem fun l _ => c l).equation (l, u) := by
  funext x
  exact congrArg (S.theory.equation (P.metric l) u x + ·) (P.addForm_term hb hη l u x).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The linearised problem for one form. -/
theorem isLinearization_of_universal [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : (W × Λ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.universal b η c).IsLinearization ((w, l), u) L) :
    ((P.addForm hb hη).problem fun l _ => c l).IsLinearization (l, u)
      (L ∘L (ContinuousLinearMap.inr ℝ W Λ).prodMap (.id ℝ S.pairs.jets)) := by
  intro l' J a hJ
  obtain ⟨h1, h2⟩ := hL (0, l') J a hJ
  have key (s : ℝ) (v : M → PairSpace) : (((w, l), u) + s • (((0 : W), l'), v) :
      (W × Λ) × (M → PairSpace)) = ((w, l + s • l'), u + s • v) :=
    Prod.ext (Prod.ext (by simp) rfl) rfl
  refine ⟨h1.mono fun x hx => hx.congr_of_eventuallyEq (.of_forall fun s => ?_),
    h2.congr_of_eventuallyEq (.of_forall fun s => ?_)⟩
  · dsimp only
    rw [Problem.sliceEquation, Problem.sliceEquation, key, universal_equation hb hη]
    rfl
  · dsimp only
    rw [key]
    rfl

variable [BoundarylessManifold I M] (hc : ContDiff ℝ ∞ c)
  (hu : ((P.addForm hb hη).problem fun l _ => c l).IsSolution (l, u)) (hv : S.theory.IsField v)
  (h : IsGaugeEquivalent T u v)
include hc hu hv h

/-- **Monopoles for one form** are solutions of the problem with all forms, also after gauge
transformations. -/
theorem isSolution_universal : (P.universal b η c).IsSolution ((w, l), v) := by
  have h1 := isGaugeInvariant_problem (P.addForm hb hη) (S.theory.isCondition_of_contDiff hc)
  have h2 := (h1.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions ⟨hu, trivial⟩ hv h
  exact ⟨hv, (universal_equation hb hη l v).trans h2.1.equation_eq_zero, hu.condition_eq_zero⟩

/-- **Regular monopoles for one form.** -/
theorem surjective_of_isOntoOver [T2Space M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : ((P.addForm hb hη).problem fun l _ => c l).IsLinearization (l, u) L)
    {L' : (W × Λ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL' : (P.universal b η c).IsLinearization ((w, l), v) L')
    (h' : IsOntoOver L' (ContinuousLinearMap.fst ℝ W Λ).ker) : Surjective L := by
  have h1 := isGaugeInvariant_problem (P.addForm hb hη) (S.theory.isCondition_of_contDiff hc)
  obtain ⟨g, rfl⟩ := exists_turn_eq hv hu.isField ((equivalence_isGaugeEquivalent T).symm h)
  have h2 : Surjective
      (L' ∘L (ContinuousLinearMap.inr ℝ W Λ).prodMap (.id ℝ S.pairs.jets)) := fun y => by
    obtain ⟨p, hp, x, rfl⟩ := h' y
    exact ⟨(p.2, x), congrArg (fun p => L' (p, x)) (Prod.ext hp.symm rfl : (0, p.2) = p)⟩
  rw [hL.eq (h1.isLinearization hv g (isLinearization_of_universal hb hη hL'))]
  exact ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).surjective.comp
    (h2.comp ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (turnJets S g)).symm.surjective)

end FurtherProofs.MonopoleKnot.SpincBundle.Family
