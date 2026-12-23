/-
Smooth families of fields of linear maps between bundles, on sections of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.FieldFamily

/-!
# Smooth families of fields of linear maps on sections of class `L²_2`

Let fields of linear maps between the fibres of two bundles vanish off a compact set and depend
smoothly on a parameter and the point together.  Then they are a smooth map of the parameter to the
bounded operators on sections of class `L²_2`.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.secondJetMap`: the operators.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.contDiff_secondJetMap`: they depend
  smoothly on the parameter.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An operator on a closed subspace of pairs, by the rule of Leibniz. -/
private theorem exists_contDiff_leibnizMap {P X X₁ X₂ Y Y' : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] {S₁ : Submodule ℝ Y}
    {S₂ : Submodule ℝ Y'} (S : Submodule ℝ (WithLp 2 (Y × Y'))) [CompleteSpace S] (i : X →L[ℝ] X₁)
    (j : X →L[ℝ] X₂) {a : P → X₁ →L[ℝ] S₁} {b : P → X₂ →L[ℝ] S₂} {d : P → X₁ →L[ℝ] S₂}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) :
    ∃ B : P → X →L[ℝ] S, ContDiff ℝ ∞ B ∧ ∀ p x (y : S), (a p (i x)).1 = y.1.fst →
      (b p (j x)).1 + (d p (i x)).1 = y.1.snd → B p x = y := by
  obtain ⟨L, hL⟩ := exists_leftInverse S
  refine ⟨_, contDiff_leibnizMap L i j (contDiff_const (c := S₁.subtypeL).clm_comp ha)
    (contDiff_const (c := S₂.subtypeL).clm_comp hb)
    (contDiff_const (c := S₂.subtypeL).clm_comp hd), fun p x y h1 h2 => ?_⟩
  rw [leibnizMap_apply, ← hL y]
  exact congrArg L (Prod.ext h1 h2)

namespace MetricBundle.IsFieldFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set M} {A : P → M → V →L[ℝ] W}
  (hA : F.IsFieldFamily F' K A)
include hA

/-- The operators exist. -/
private theorem exists_secondJetMap : ∃ B : P → F.secondJets →L[ℝ] F'.secondJets, ContDiff ℝ ∞ B ∧
    ∀ p (J : F.secondJets) w, F.IsSecondJet J.1 w →
      F'.IsSecondJet (B p J).1 fun x => A p x (w x) := by
  refine (exists_contDiff_leibnizMap F'.secondJets F.toJet F.gradientJet hA.contDiff_jetMap
    hA.forms.contDiff_jetMap hA.isFieldFamily_gradient.contDiff_jetMap).imp fun B hB =>
      ⟨hB.1, fun p J w hJ => ?_⟩
  have h0 : HasCompactSupport fun x => A p x (w x) :=
    HasCompactSupport.intro hA.isCompact fun x hx => by rw [hA.eq_zero p hx]; rfl
  obtain ⟨K', hK⟩ :=
    ((hA.isSmoothFamily hJ.fst.isSmooth).isSmooth (mem_univ p)).exists_isSecondJet h0
  have h1 : F'.gradient (fun x => A p x (w x)) = fun x =>
      mapForm n (A p x).toLinearMap (F.gradient w x) + hA.gradient p x (w x) :=
    funext fun x => hA.gradient_apply p (hJ.fst.isSmooth.isDiffAt x)
  have h2 := hB.2 p J K' ((hA.isJet_jetMap (J := F.toJet J) hJ.fst p).eq hK.fst)
    (((hA.forms.isJet_jetMap (J := F.gradientJet J) hJ.snd p).add
      (hA.isFieldFamily_gradient.isJet_jetMap (J := F.toJet J) hJ.fst p)).eq (h1 ▸ hK.snd))
  exact h2 ▸ hK

/-- The fields on sections of class `L²_2`. -/
def secondJetMap : P → F.secondJets →L[ℝ] F'.secondJets := hA.exists_secondJetMap.choose

/-- **The fields act smoothly on sections of class `L²_2`.** -/
theorem contDiff_secondJetMap : ContDiff ℝ ∞ hA.secondJetMap :=
  hA.exists_secondJetMap.choose_spec.1

/-- The image of a smooth section. -/
theorem isSecondJet_secondJetMap {J : F.secondJets} {w : M → V} (hJ : F.IsSecondJet J.1 w) (p : P) :
    F'.IsSecondJet (hA.secondJetMap p J).1 fun x => A p x (w x) :=
  hA.exists_secondJetMap.choose_spec.2 p J w hJ

/-- The operators on sections of class `L²_2` are restrictions of those on sections of class
`L²_1`. -/
theorem toJet_secondJetMap (p : P) (J : F.secondJets) :
    F'.toJet (hA.secondJetMap p J) = hA.jetMap p (F.toJet J) :=
  secondJets_induction (P := fun J => F'.toJet (hA.secondJetMap p J) = hA.jetMap p (F.toJet J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J _ _ hJ => Subtype.ext
      ((hA.isSecondJet_secondJetMap hJ p).fst.eq (hA.isJet_jetMap (J := F.toJet J) hJ.fst p))) J

end MetricBundle.IsFieldFamily

end FurtherProofs.InstantonKnot
