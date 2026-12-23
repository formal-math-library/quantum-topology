/-
The algebra of operators of order zero over the cylinder over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LabelAction
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StructureAlgebra

/-!
# Operators of order zero over a cylinder

Paths of bounded operators over the slice act on the square integrable forms over the cylinder, and
this action is multiplicative.  So the complex linear part of an operator over the cylinder is given
by the complex linear part of its term, and gauge transformations keep complex linear parts.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.valueTerm_comp`: the action is multiplicative.
* `FurtherProofs.Orbifold.SliceDatum.injective_line_const`: an operator determines its term.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.line_complexPart`: the complex linear part.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.conjugateTerm_complexPart`: gauge transformations.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Abstract

variable {A L R : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Ring R] [Algebra ℝ R] {c : R →ₐ[ℝ] L →L[ℝ] L} {j D : A →L[ℝ] L}
  {J : A →L[ℝ] A} {p q : R}

/-- The complex linear part of an operator with a term of order zero. -/
private theorem apply_complexPart {l : R → A →L[ℝ] L} (hl : ∀ β K, l β K = D K + c β (j K))
    {P : L →L[ℝ] L} (hP : P = c p) (h1 : ∀ K, j (J K) = c p (j K)) (hp : p * p = -1)
    (h2 : ∀ K, D (J K) = c p (D K) + c q (j K)) (β : R) (K : A) :
    l ((1 / 2 : ℝ) • (β - p * (β * p) - p * q)) K = (1 / 2 : ℝ) • (l β K - P (l β (J K))) := by
  have h3 : c p (c p (D K)) = -D K := by
    rw [← mul_apply_eq_comp, ← map_mul, hp]
    simp
  rw [hP, hl, hl, hl, h1, h2, map_add, map_add, h3]
  simp only [map_smul, map_sub, map_mul, smul_apply, sub_apply, mul_apply_eq_comp]
  module

private theorem comp_comp_comp {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S S₁ S₂ : C →L[ℝ] C} (h : S = S₁ ∘L S₂)
    {d : F →L[ℝ] C} {d' : C →L[ℝ] F} (hd : ∀ x, d (d' x) = x) :
    d' ∘L S ∘L d = (d' ∘L S₁ ∘L d) ∘L (d' ∘L S₂ ∘L d) := by
  ext x
  simp [h, hd]

private theorem continuous_comp_comp {B C F G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (s : B →L[ℝ] C →L[ℝ] C) (l : C →L[ℝ] G)
    (l' : F →L[ℝ] C) : Continuous fun b => l ∘L s b ∘L l' :=
  continuous_const.clm_comp (s.continuous.clm_comp continuous_const)

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section Slice

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

private theorem MetricBundle.sliceTerm_comp
    {b b' c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : ∀ t, c t = b t ∘L b' t) : F.sliceTerm c = F.sliceTerm b ∘L F.sliceTerm b' :=
  ContinuousLinearMap.ext fun f => F.sliceEquiv.injective <| Lp.ext <| by
    filter_upwards [F.coeFn_sliceEquiv_sliceTerm c f, F.coeFn_sliceEquiv_sliceTerm b' f,
      F.coeFn_sliceEquiv_sliceTerm b (F.sliceTerm b' f)] with t h1 h2 h3
    exact h1.trans ((DFunLike.congr_fun (h t) _).trans ((congrArg (b t) h2).symm.trans h3.symm))

private theorem MetricBundle.sliceTerm_one : F.sliceTerm 1 = .id ℝ _ :=
  ContinuousLinearMap.ext fun f => F.sliceEquiv.injective <| Lp.ext <|
    F.coeFn_sliceEquiv_sliceTerm 1 f

private theorem MetricBundle.sliceTerm_smul (c : ℝ)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.sliceTerm (c • b) = c • F.sliceTerm b := map_smul _ _ _

end Slice

namespace SliceDatum

variable {N : SliceDatum I}

theorem valueTerm_comp {b b' c : ℝ →ᵇ N.ZeroTerm} (h : ∀ t, c t = b t ∘L b' t) :
    N.valueTerm c = N.valueTerm b ∘L N.valueTerm b' :=
  comp_comp_comp (MetricBundle.sliceTerm_comp h) fun x => (toPairs N.frame).apply_symm_apply x

theorem valueTerm_one : N.valueTerm 1 = .id ℝ _ := by
  have h1 := MetricBundle.sliceTerm_one (F := N.bundle.imaginaryPairs)
  refine ContinuousLinearMap.ext fun f => ?_
  exact (congrArg (toPairs N.frame).symm (DFunLike.congr_fun h1 (toPairs N.frame f))).trans
    ((toPairs N.frame).symm_apply_apply f)

theorem valueTerm_smul (c : ℝ) (b : ℝ →ᵇ N.ZeroTerm) : N.valueTerm (c • b) = c • N.valueTerm b := by
  have h1 := MetricBundle.sliceTerm_smul c b
  refine ContinuousLinearMap.ext fun f => ?_
  exact (congrArg (toPairs N.frame).symm (DFunLike.congr_fun h1 (toPairs N.frame f))).trans
    (map_smul (toPairs N.frame).symm c _)

theorem continuous_valueTerm : Continuous N.valueTerm := by
  unfold valueTerm
  exact continuous_comp_comp _ _ _

/-- **An operator over the cylinder determines its term.** -/
theorem injective_line_const : Function.Injective fun β : N.ZeroTerm => N.line (.const ℝ β) := by
  intro β β' h
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  refine eq_of_apply_jet (injective_constTerm e)
    N.bundle.cylinder.imaginaryForms.denseRange_jetValue fun K => ?_
  have h1 := (line_const_apply β K).symm.trans ((DFunLike.congr_fun h K).trans
    (line_const_apply β' K))
  rw [← he, ← he]
  exact add_left_cancel h1

namespace UnitForm

variable (v : N.UnitForm)

/-- **The complex linear part** of an operator over the cylinder. -/
theorem line_complexPart (β : N.ZeroTerm) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line (.const ℝ (v.complexPart β)) K = (1 / 2 : ℝ) •
      (N.line (.const ℝ β) K - v.lpStructure (N.line (.const ℝ β) (v.jetStructure K))) := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  exact apply_complexPart (l := fun β => N.line (.const ℝ β)) (c := constTerm e)
    (fun β K => (line_const_apply β K).trans (congrArg _ (DFunLike.congr_fun (he _) _))) (he _)
    (fun K => (v.jetValue_jetStructure K).trans (DFunLike.congr_fun (he _) _)) v.product_comp_self
    (fun K => (v.line_jetStructure K).trans
      (congrArg₂ (· + ·) (DFunLike.congr_fun (he _) _) (DFunLike.congr_fun (he _) _))) β K

/-- **Gauge transformations keep complex linear parts.** -/
theorem conjugateTerm_complexPart (g : N.bundle.gaugeGroup) (β : N.ZeroTerm) :
    conjugateTerm g (v.complexPart β) = v.complexPart (conjugateTerm g β) := by
  have h1 (β : N.ZeroTerm) (K) : N.line (.const ℝ (conjugateTerm g β)) (N.conjugateJets g K) =
      N.conjugateLp g (N.line (.const ℝ β) K) :=
    line_conjugateJets g (fun _ => carriesTerm_conjugateTerm g β) K
  refine injective_line_const (ContinuousLinearMap.ext fun K => ?_)
  obtain ⟨K, rfl⟩ := (N.conjugateJets g).surjective K
  refine (h1 _ K).trans (Eq.trans ?_ (v.line_complexPart _ _).symm)
  rw [line_complexPart, map_smul, map_sub, conjugateLp_lpStructure, ← h1, ← h1,
    conjugateJets_jetStructure]

end UnitForm

end SliceDatum

end FurtherProofs.Orbifold
