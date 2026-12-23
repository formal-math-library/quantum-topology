/-
Signs of the solutions of a family on the levels of a condition.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SolutionSigns

/-!
# The signs of a family

Orientations of the linearised equations of a family give signs to the solutions with all
conditions.  Gauge transformations carry the linearised problems and their signs along.

## Main results

* `FurtherProofs.Orbifold.Family.Signs.isSign`: the signs of the solutions on a level.
* `FurtherProofs.Orbifold.Family.Signs.IsInvariant.sgn_eq`: equivalent solutions.
* `FurtherProofs.Orbifold.Family.Signs.isRegular_level_div`: multiples of a condition.
* `FurtherProofs.Orbifold.Family.Signs.IsInvariant.isEquivariant`: gauge transformations.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation)

open FurtherProofs.InstantonKnot (apply_ne_zero_of_isInvertible bordered carried conjugate)

open FurtherProofs.InstantonKnot (corner_bordered)

open FurtherProofs.InstantonKnot (isInvertible_bordered)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod toForm_conjugate)

open FurtherProofs.InstantonKnot (withCondition)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation)

open FurtherProofs.InstantonKnot (apply_ne_zero_of_isInvertible bordered carried conjugate)

open FurtherProofs.InstantonKnot (corner_bordered)

open FurtherProofs.InstantonKnot (isInvertible_bordered)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod toForm_conjugate)

open FurtherProofs.InstantonKnot (withCondition)

/-- **The difference of two transforms** is the conjugate of the difference. -/
theorem difference_gaugeTransform (g : F.gaugeGroup) (A B : M → FormSpace) :
    F.theory.difference (F.gaugeTransform (fun x => (g.1 x)⁻¹) A)
      (F.gaugeTransform (fun x => (g.1 x)⁻¹) B) = conjugateLp g (F.theory.difference A B) := by
  have h0 := ne_zero_of_mem_gaugeGroup g.2
  have h1 (x : M) : F.gaugeTransform (fun x => (g.1 x)⁻¹) B x -
      F.gaugeTransform (fun x => (g.1 x)⁻¹) A x = twistForm g.1 x (B x - A x) := by
    ext i : 1
    rw [PiLp.sub_apply, gaugeTransform_inv_apply g.2, gaugeTransform_inv_apply g.2, twistForm_apply,
      PiLp.sub_apply]
    noncomm_ring
  by_cases h : ∃ w : Lp (ImaginaryForm 4) 2 T.volume,
      (fun p => F.theory.inclusion (w p)) =ᵐ[T.volume] B - A
  · obtain ⟨w, hw⟩ := h
    rw [Theory.difference_eq hw]
    refine Theory.difference_eq ?_
    filter_upwards [hw, coeFn_conjugateLp g w] with x hx hx'
    rw [hx']
    refine (toForm_conjugate g.1 x (w x)).trans ((congrArg _ hx).trans (h1 x).symm)
  · have h' : ¬∃ w : Lp (ImaginaryForm 4) 2 T.volume,
        (fun p => F.theory.inclusion (w p)) =ᵐ[T.volume]
          F.gaugeTransform (fun x => (g.1 x)⁻¹) B - F.gaugeTransform (fun x => (g.1 x)⁻¹) A := by
      rintro ⟨w, hw⟩
      refine h ⟨conjugateLp g⁻¹ w, ?_⟩
      filter_upwards [hw, coeFn_conjugateLp g⁻¹ w] with x hx hx'
      rw [hx']
      refine (toForm_conjugate _ x (w x)).trans ((congrArg _ (hx.trans (h1 x))).trans ?_)
      exact PropertyP.twistForm_inv_twistForm h0 x _
    rw [Theory.difference, dif_neg h', Theory.difference, dif_neg h, map_zero]

end QuaternionBundle

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {S : Set (M → FormSpace)}

namespace Family

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation)

open FurtherProofs.InstantonKnot (apply_ne_zero_of_isInvertible bordered carried conjugate)

open FurtherProofs.InstantonKnot (corner_bordered)

open FurtherProofs.InstantonKnot (isInvertible_bordered)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod toForm_conjugate)

open FurtherProofs.InstantonKnot (withCondition)

/-- The linearised equation in the direction of the fields does not depend on the conditions. -/
theorem fst_comp_eq_fieldOperator {z : Λ × (M → FormSpace)}
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (h : (P.problem C).IsLinearization z L) (hz : F.theory.IsField z.2) :
    .fst ℝ _ Φ ∘L L ∘L .inr ℝ Λ _ = (P.problem fun _ _ => ()).fieldOperator z := by
  have h1 : (P.problem fun _ _ => ()).IsLinearization z
      ((ContinuousLinearMap.fst ℝ _ Φ ∘L L).prod 0) :=
    fun l J w hJ => ⟨(h l J w hJ).1, hasDerivAt_const _ _⟩
  exact (h1.fieldOperator_eq hz).symm

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

/-- **The signs of the solutions on a level of a condition.** -/
theorem Signs.isSign (o : P.Signs S) {K : Set (Λ × (M → FormSpace))} (hK : ∀ z ∈ K, z.2 ∈ S)
    (u : Λ → (M → FormSpace) → ℝ) (a : ℝ) : ((P.problem C).level u a).IsSign
      (fun y : (P.problem C).SolutionSpace K => (y.parameter, y.field)) (o.sgn (Ψ := Φ × ℝ)) := by
  let f (y : (P.problem C).SolutionSpace K) : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} :=
    ⟨(y.parameter, y.field), hK _ y.mem⟩
  have hf : Isometry f := fun y y' => rfl
  exact Problem.Signs.isSign o hf.continuous fun {y _} h =>
    fst_comp_eq_fieldOperator h y.isSolution.isField

/-- The signs of the linearised problems for multiples of a condition. -/
private theorem Signs.sgn_withCondition_smul (o : P.Signs S) {z : Λ × (M → FormSpace)}
    (hz : z.2 ∈ S) (hA : F.theory.IsField z.2)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem C).IsLinearization z L) {l : Λ × F.imaginaryForms.jets →L[ℝ] ℝ}
    (hl : (withCondition L l).IsInvertible) {c : ℝ} (hc : 0 < c) :
    (withCondition L (c • l)).IsInvertible ∧
      o.sgn (Ψ := Φ × ℝ) z (withCondition L (c • l)) =
        o.sgn (Ψ := Φ × ℝ) z (withCondition L l) := by
  let y : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} := ⟨z, hz⟩
  have h1 := InstantonKnot.Orientation.isSignRule o (z := y) (L := L)
      (fst_comp_eq_fieldOperator hL hA)
  have h2 := isInvertible_withCondition_iff.1 hl
  obtain ⟨k, hk, hk0, h3⟩ := h1.exists_sign_eq (isRegular_of_isInvertible_prod h2)
  have h4 : (L.prod (c • l)).IsInvertible := (isRegular_of_isInvertible_prod h2).isInvertible hk
    (mul_ne_zero hc.ne' (apply_ne_zero_of_isInvertible h2 hk hk0))
  have h5 (A : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ × ℝ) :
      o.sgn z A = o.signOf y A := dif_pos hz
  refine ⟨isInvertible_withCondition_iff.2 h4,
    (h5 _).trans (((h3 _ h4).trans ?_).trans ((h3 _ h2).symm.trans (h5 _).symm))⟩
  rw [smul_apply, smul_eq_mul, sign_mul, sign_pos hc, one_mul]

/-- **A multiple of a condition** has the same regular solutions with the value zero, with the same
signs. -/
theorem Signs.isRegular_level_div (o : P.Signs S) {u : Λ → (M → FormSpace) → ℝ}
    (hu : F.theory.IsCondition u) {c : ℝ} (hc : 0 < c) {z : Λ × (M → FormSpace)} (hz : z.2 ∈ S)
    (hA : F.theory.IsField z.2) (hr : ((P.problem C).level u 0).IsRegular z) :
    ((P.problem C).level (fun l A => u l A / c) 0).IsRegular z ∧
      o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level (fun l A => u l A / c) 0).linearization z) =
        o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level u 0).linearization z) := by
  obtain ⟨L, hL, hi⟩ := hr
  obtain ⟨k, hk, hku⟩ := hu.exists_contDiff hA
  have hd := hk.differentiable two_ne_zero (z.1, 0)
  have h1 := hL.of_level.level hku hd 0
  have h2 := hL.of_level.level (u := fun l A => u l A / c) (c := c⁻¹ • k)
    (fun l J w hJ => by rw [hku l J w hJ, div_eq_inv_mul]; rfl) (hd.const_smul c⁻¹) 0
  rw [fderiv_const_smul hd] at h2
  obtain ⟨h3, h4⟩ := o.sgn_withCondition_smul hz hA hL.of_level (hL.eq h1 ▸ hi) (inv_pos.2 hc)
  exact ⟨⟨_, h2, h3⟩, (congrArg _ h2.linearization_eq).trans
    (h4.trans (congrArg _ h1.linearization_eq.symm))⟩

variable [T2Space M]

/-- The sign at a gauge transform. -/
theorem Signs.IsInvariant.sgn_gaugeTransform {o : P.Signs S} (ho : o.IsInvariant)
    {z : Λ × (M → FormSpace)} (hz : F.theory.IsField z.2) (hS : z.2 ∈ S) (g : F.boundedGaugeGroup)
    (hg : F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.2 ∈ S)
    {A A' : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hA : .fst ℝ _ Φ ∘L A ∘L .inr ℝ Λ _ = (P.problem fun _ _ => ()).fieldOperator z)
    (hi : A.IsInvertible)
    (h : ∀ l J, A' (l, QuaternionBundle.conjugateJets g J) =
      (QuaternionBundle.conjugateLp g.1 (A (l, J)).1, (A (l, J)).2)) :
    o.sgn (z.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.2) A' = o.sgn z A := by
  let y : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} := ⟨z, hS⟩
  let y' : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} :=
    ⟨(z.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.2), hg⟩
  have h1 : bordered A' = carried (QuaternionBundle.conjugateJets g)
      (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv (bordered A) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h2 := (congrArg (fun J => A' ((finBasis ℝ Λ).equivFunL.symm x.2, J))
      ((QuaternionBundle.conjugateJets g).apply_symm_apply x.1)).symm.trans (h _ _)
    exact congrArg (fun v : Lp (ImaginaryForm 4) 2 T.volume × Φ =>
      (v.1, (finBasis ℝ Φ).equivFunL v.2)) h2
  refine (dif_pos hg).trans (Eq.trans ?_ (dif_pos hS).symm)
  exact (congrArg (o.sign y') h1).trans (ho g y y' hz rfl ((corner_bordered A).trans hA)
    (isInvertible_bordered hi))

/-- **Gauge equivalent solutions have the same sign.** -/
theorem Signs.IsInvariant.sgn_eq {o : P.Signs S} (ho : o.IsInvariant) (hC : F.theory.IsCondition C)
    {z w : Λ × (M → FormSpace)} (hz : F.theory.IsField z.2) (hw : F.theory.IsField w.2)
    (hzS : z.2 ∈ S) (hwS : w.2 ∈ S) (h : z.1 = w.1) (h' : F.IsGaugeEquivalent z.2 w.2)
    (hr : (P.problem C).IsRegular z) : (P.problem C).IsRegular w ∧
      o.sgn z ((P.problem C).linearization z) = o.sgn w ((P.problem C).linearization w) := by
  obtain ⟨l, A⟩ := z
  obtain ⟨l', B⟩ := w
  obtain rfl : l = l' := h
  refine ⟨hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem hC) hz hw h', ?_⟩
  obtain ⟨L, hL, hi⟩ := hr
  obtain ⟨g, hg⟩ := QuaternionBundle.exists_boundedGaugeGroup hz hw h'
  have h1 : F.gaugeTransform (fun x => (g⁻¹.1.1 x)⁻¹) A = B :=
    (congrArg (F.gaugeTransform · A) (funext fun x => inv_inv _)).trans hg
  subst h1
  have h2 := hL.gaugeTransform (P.isGaugeInvariant_problem hC) hz g⁻¹
  rw [hL.linearization_eq, h2.linearization_eq]
  refine (ho.sgn_gaugeTransform hz hzS g⁻¹ hwS (fst_comp_eq_fieldOperator hL hz) hi
    fun l J => ?_).symm
  exact congrArg (fun J => Problem.conjugateValue Φ g⁻¹.1 (L (l, J)))
    ((QuaternionBundle.conjugateJets g⁻¹).symm_apply_apply J)

variable [SigmaCompactSpace M] {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K' : Set M}
  (hK' : IsCompact K') (h1 : ∀ l, ∀ x ∉ K', (G l).toFun x = 1)

omit [SigmaCompactSpace M] in
/-- **Gauge transformations carry the signs along.** -/
theorem Signs.IsInvariant.isEquivariant {o : P.Signs S} (ho : o.IsInvariant)
    (hC : F.theory.IsCondition C) {K : Set (Λ × (M → FormSpace))} [(P.problem C).IsInvariant K]
    (hK : ∀ z ∈ K, z.2 ∈ S) {u : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u)
    (g : F.boundedGaugeGroup) :
    ((P.problem C).level u 0).IsEquivariant (F.sliceSpaces hG hK' h1)
      (fun y : (P.problem C).SolutionSpace K => (y.parameter, y.field)) (o.sgn (Ψ := Φ × ℝ)) g
      (QuaternionBundle.conjugateJets g) (QuaternionBundle.conjugateLp g.1)
      (QuaternionBundle.conjugateLp g.1) where
  jetValue_apply J := by
    refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue
      (QuaternionBundle.conjugateJets g J) = QuaternionBundle.conjugateLp g.1
        (F.imaginaryForms.jetValue J)) (isClosed_eq ?_ ?_) (fun J w _ hJ => Lp.ext ?_) J
    · exact F.imaginaryForms.jetValue.continuous.comp (QuaternionBundle.conjugateJets g).continuous
    · exact (QuaternionBundle.conjugateLp g.1).continuous.comp F.imaginaryForms.jetValue.continuous
    · filter_upwards [(QuaternionBundle.isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
        QuaternionBundle.coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h2 h3 h4
      exact h2.trans ((congrArg _ h3.symm).trans h4.symm)
  embedding_apply l w := F.embedding_conjugateLp hG hK' h1 l g.1 w
  difference_smul y y' := QuaternionBundle.difference_gaugeTransform g.1 _ _
  isLinearization {y L L'} hL hL' := by
    have h2 := hL.gaugeTransform (((P.isGaugeInvariant_problem hC).level hu 0))
      y.isSolution.isField g
    have h3 : L' = (Problem.conjugateValue (Φ × ℝ) g.1).toContinuousLinearMap ∘L L ∘L
        (Problem.conjugateVariation Λ g).symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x => (congrArg (fun J => L' (x.1, J))
        ((QuaternionBundle.conjugateJets g).apply_symm_apply x.2)).symm.trans (hL' x.1 _)
    exact h3 ▸ h2
  sgn_eq {y L A A'} hL hA h hA' := by
    refine ho.sgn_gaugeTransform y.isSolution.isField (hK _ y.mem) g (hK _ (g • y).mem) ?_ hA hA'
    rw [← fst_comp_eq_fieldOperator hL y.isSolution.isField]
    exact ContinuousLinearMap.ext fun x => h (0, x)

end Family

end FurtherProofs.Orbifold
