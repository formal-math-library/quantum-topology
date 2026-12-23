/-
Problems in which the value of a condition is a further parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConditionMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Level
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.LevelDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter

/-!
# The value of a condition as a parameter

The value of a real condition `b` on the fields may be a further parameter of a problem.  This
changes neither the solutions nor their dimensions, and regular solutions stay regular.  The signs
of their linearised problems change by a constant.

## Main definitions

* `FurtherProofs.InstantonKnot.withValue L m`: an operator with the value of the functional `m` as
  a further parameter.
* `FurtherProofs.InstantonKnot.Problem.withValue Q b`: the problem with the further parameter.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.signOf_withValue`: the signs.
* `FurtherProofs.InstantonKnot.Problem.hasDimension_withValue_iff`: the dimensions.
* `FurtherProofs.InstantonKnot.Problem.IsRegularTo.withValue`: regular solutions.
* `FurtherProofs.InstantonKnot.Problem.count_withValue`: the number of solutions.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Operators

variable {X Y Λ Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] (L : Λ × X →L[ℝ] Y × Φ) (m : Λ × X →L[ℝ] ℝ)

/-- The operator `L` with the further parameter `t` and the condition `m - t`. -/
def withValue : (Λ × ℝ) × X →L[ℝ] Y × Φ × ℝ :=
  withCondition (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X))
    (m ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X) - .snd ℝ Λ ℝ ∘L .fst ℝ (Λ × ℝ) X)

theorem withValue_apply (x : (Λ × ℝ) × X) :
    withValue L m x = ((L (x.1.1, x.2)).1, (L (x.1.1, x.2)).2, m (x.1.1, x.2) - x.1.2) := rfl

/-- The difference of the value and of the parameter as a new parameter. -/
private def shear : ((Λ × ℝ) × X) ≃L[ℝ] (Λ × ℝ) × X :=
  let f : (Λ × ℝ) × X →L[ℝ] (Λ × ℝ) × X := ((.fst ℝ Λ ℝ ∘L .fst ℝ (Λ × ℝ) X).prod
    (m ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X) - .snd ℝ Λ ℝ ∘L .fst ℝ (Λ × ℝ) X)).prod
      (.snd ℝ (Λ × ℝ) X)
  have h : LeftInverse f f := fun _ => Prod.ext (Prod.ext rfl (sub_sub_cancel _ _)) rfl
  .equivOfInverse f f h h

variable {L m}

theorem isInvertible_withValue_iff : (withValue L m).IsInvertible ↔ L.IsInvertible := by
  have h : withValue L m = withParameter L 1 ∘L (shear m : (Λ × ℝ) × X →L[ℝ] (Λ × ℝ) × X) :=
    ContinuousLinearMap.ext fun x => Prod.ext rfl (Prod.ext rfl (one_mul _).symm)
  rw [h]
  exact (ContinuousLinearMap.isInvertible_comp_equiv (e := shear m) (f := withParameter L 1)).trans
    (isInvertible_withParameter_iff one_ne_zero)

theorem surjective_withValue (hL : Surjective L) : Surjective (withValue L m) := fun ⟨y, a, t⟩ => by
  obtain ⟨x, hx⟩ := hL (y, a)
  refine ⟨((x.1, m x - t), x.2), (withValue_apply L m _).trans ?_⟩
  rw [Prod.mk.eta, hx, sub_sub_cancel]

/-- **The sign of an operator with the value of a functional as a further parameter.** -/
theorem Orientation.signOf_withValue [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {Z : Type*} [TopologicalSpace Z] {D : Z → X →L[ℝ] Y} (o : Orientation D)
    {z : Z} (hz : .fst ℝ Y Φ ∘L L ∘L .inr ℝ Λ X = D z) (hL : L.IsInvertible) :
    o.signOf (Λ := Λ × ℝ) (Φ := Φ × ℝ) z (withValue L m) =
      -(lastSign Λ * lastSign Φ) * o.signOf z L := by
  have := FiniteDimensional.complete ℝ Λ
  have := FiniteDimensional.complete ℝ Φ
  let q : (Λ × ℝ) × X →L[ℝ] Λ × X := (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X)
  have h1 : .fst ℝ Y Φ ∘L (L ∘L q) ∘L .inr ℝ (Λ × ℝ) X = D z := hz
  have h2 : PropertyP.Invariance.IsRegular (L ∘L q) := by
    refine ⟨hL.bijective.surjective.comp fun x => ⟨((x.1, 0), x.2), rfl⟩, ?_⟩
    refine finrank_eq_one_iff'.2 ⟨⟨((0, 1), 0), map_zero L⟩, fun h => one_ne_zero
      (congrArg (fun x : (L ∘L q).ker => x.1.1.2) h), fun ⟨x, hx⟩ => ⟨x.1.2, Subtype.ext ?_⟩⟩
    have h3 : (x.1.1, x.2) = 0 := hL.injective (hx.trans (map_zero L).symm)
    obtain ⟨h4, h5⟩ := Prod.mk_eq_zero.1 h3
    exact Prod.ext (Prod.ext ((smul_zero _).trans h4.symm) (mul_one _))
      ((smul_zero _).trans h5.symm)
  obtain ⟨k, hk, -, h⟩ := (o.isSignRule h1).exists_sign_eq h2
  have h3 : (k.1.1, k.2) = 0 := hL.injective (hk.trans (map_zero L).symm)
  have h4 := h _ (isInvertible_withCondition_iff.1 (isInvertible_withValue_iff (m := m).2 hL))
  have h5 := h _ (isInvertible_withCondition_iff.1
    ((isInvertible_withParameter_iff (neg_ne_zero.2 one_ne_zero)).2 hL))
  have h6 := o.signOf_withParameter hz hL (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
  refine h4.trans (Eq.trans ?_ (h5.symm.trans (h6.trans ?_)))
  · refine congrArg (fun x : ℝ => (SignType.sign x : ℤ)) ?_
    change m (k.1.1, k.2) - k.1.2 = (-1 : ℝ) • k.1.2
    rw [h3, map_zero, zero_sub, neg_one_smul]
  · simp

end Operators

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}

/-- The value of `b` as a further parameter. -/
def withValue (Q : Problem 𝒯 Λ Φ) (b : Λ → (M → V) → ℝ) : Problem 𝒯 (Λ × ℝ) (Φ × ℝ) where
  metric l := Q.metric l.1
  term l := Q.term l.1
  condition l A := (Q.condition l.1 A, b l.1 A - l.2)

variable {Q : Problem 𝒯 Λ Φ} {b : Λ → (M → V) → ℝ} {l : Λ} {t : ℝ} {A : M → V}

theorem isSolution_withValue_iff [Zero Φ] :
    (Q.withValue b).IsSolution ((l, t), A) ↔ Q.IsSolution (l, A) ∧ t = b l A :=
  ⟨fun h => ⟨⟨h.isField, h.equation_eq_zero, congrArg Prod.fst h.condition_eq_zero⟩,
    (sub_eq_zero.1 (congrArg Prod.snd h.condition_eq_zero)).symm⟩, fun h =>
      ⟨h.1.isField, h.1.equation_eq_zero, Prod.ext h.1.condition_eq_zero (sub_eq_zero.2 h.2.symm)⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- **The linearised problem with the further parameter.** -/
theorem IsLinearization.exists_withValue (hb : 𝒯.IsCondition b) (hA : 𝒯.IsField A)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : Q.IsLinearization (l, A) L) :
    ∃ m, ∀ t, (Q.withValue b).IsLinearization ((l, t), A) (InstantonKnot.withValue L m) := by
  obtain ⟨k, hk, hkb⟩ := hb.exists_contDiff hA
  have h1 := hL.level hkb (hk.differentiable two_ne_zero (l, 0)) 0
  refine ⟨fderiv ℝ k (l, 0), fun t m J w hJ =>
    ⟨(hL m.1 J w hJ).1, (hL m.1 J w hJ).2.prodMk ?_⟩⟩
  have h2 : HasDerivAt (fun s : ℝ => t + s * m.2) m.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const m.2).const_add t
  have h3 : HasDerivAt (fun s : ℝ => b (l + s • m.1) (A + s • fun x => 𝒯.inclusion (w x)) - 0)
      (fderiv ℝ k (l, 0) (m.1, J)) 0 := (h1 m.1 J w hJ).2.snd
  exact (h3.sub h2).congr_of_eventuallyEq (.of_forall fun s => congrArg (· - _) (sub_zero _).symm)

/-- **The dimensions** are the same. -/
theorem hasDimension_withValue_iff (hb : 𝒯.IsCondition b) (hA : 𝒯.IsField A) {d : ℤ} :
    (Q.withValue b).HasDimension ((l, t), A) d ↔ Q.HasDimension (l, A) d := by
  have h1 : (Q.comp Prod.fst).AgreesNear (Q.comp Prod.fst) (l, t) :=
    .of_forall fun _ => ⟨rfl, rfl, rfl⟩
  have h2 : Q.withValue b = (Q.comp Prod.fst).level (fun l A => b l.1 A - l.2) 0 :=
    congrArg (Problem.mk _ _) (funext₂ fun l A => Prod.ext rfl (sub_zero _).symm)
  have h3 : 𝒯.IsCondition fun (l : Λ × ℝ) A => b l.1 A - l.2 :=
    (hb.precomp contDiff_fst).comp (f := fun y : (Λ × ℝ) × ℝ => y.2 - y.1.2) (by fun_prop)
  rw [h2]
  refine ⟨fun h => h1.hasDimension_iff.1 h.of_level, fun h => ?_⟩
  exact (add_sub_cancel_right d 1) ▸ (h1.hasDimension_iff.2 h).level hA h3 0

/-- **Regular solutions** are regular with the further parameter, too. -/
theorem IsRegularTo.withValue {K : Set (Λ × (M → V))} {k : ℤ} (h : Q.IsRegularTo K k)
    (hb : 𝒯.IsCondition b) {K' : Set ((Λ × ℝ) × (M → V))} (hK : ∀ z ∈ K', (z.1.1, z.2) ∈ K) :
    (Q.withValue b).IsRegularTo K' k := by
  rintro ⟨⟨l, t⟩, A⟩ hz L hL hF hi
  have h1 := (isSolution_withValue_iff.1 hz.1).1
  obtain ⟨L', hL', hF', hi'⟩ := (hasDimension_withValue_iff hb h1.isField).1 ⟨L, hL, hF, rfl⟩
  obtain ⟨m, hm⟩ := hL'.exists_withValue hb h1.isField
  rw [hL.eq (hm t)]
  exact surjective_withValue (h _ ⟨h1, hK _ hz.2⟩ L' hL' hF' (hi'.trans_le hi))

/-- If the value `t` of the condition is regular, the solutions with the parameter `t` have at least
the dimension one, and those of dimension one are solutions of dimension zero on the level. -/
theorem IsRegularTo.eq_one_of_withValue {K : Set (Λ × (M → V))} (h : (Q.level b t).IsRegularTo K 0)
    (hb : 𝒯.IsCondition b) (hz : (Q.withValue b).IsSolution ((l, t), A)) (hA : (l, A) ∈ K) {d : ℤ}
    (hd : (Q.withValue b).HasDimension ((l, t), A) d) (hd1 : d ≤ 1) :
    d = 1 ∧ (l, A) ∈ (Q.level b t).solutions K ∧ (Q.level b t).HasDimension (l, A) 0 := by
  obtain ⟨h1, h2⟩ := isSolution_withValue_iff.1 hz
  have h3 := mem_solutions_level.2 ⟨⟨h1, hA⟩, h2.symm⟩
  have h4 := ((hasDimension_withValue_iff hb h1.isField).1 hd).level h1.isField hb t
  obtain rfl : d = 1 := by linarith [h.nonneg h3 h4 (by linarith)]
  exact ⟨rfl, h3, h4⟩

/-- The same solutions are regular. -/
theorem isRegular_withValue_iff (hb : 𝒯.IsCondition b) (hA : 𝒯.IsField A) :
    (Q.withValue b).IsRegular ((l, t), A) ↔ Q.IsRegular (l, A) := by
  refine ⟨fun h => ?_, fun ⟨L, hL, hi⟩ => ?_⟩
  · obtain ⟨L, hL, -, -⟩ := (hasDimension_withValue_iff hb hA).1 h.hasDimension
    obtain ⟨m, hm⟩ := hL.exists_withValue hb hA
    obtain ⟨L', hL', hi⟩ := h
    exact ⟨L, hL, isInvertible_withValue_iff.1 (hL'.eq (hm t) ▸ hi)⟩
  · obtain ⟨m, hm⟩ := hL.exists_withValue hb hA
    exact ⟨_, hm t, isInvertible_withValue_iff.2 hi⟩

/-- **The number of solutions** with the further parameter. -/
theorem count_withValue (hb : 𝒯.IsCondition b) {K : Set (Λ × (M → V))}
    {K' : Set ((Λ × ℝ) × (M → V))}
    (hK : ∀ z, Q.IsSolution z → (((z.1, b z.1 z.2), z.2) ∈ K' ↔ z ∈ K)) {σ : Λ × (M → V) → ℤ}
    {σ' : (Λ × ℝ) × (M → V) → ℤ} {c : ℤ}
    (hσ : ∀ z ∈ Q.solutions K, ∀ w ∈ Q.solutions K, z.1 = w.1 → 𝒯.IsGaugeEquivalent z.2 w.2 →
      Q.IsRegular z → Q.IsRegular w ∧ σ z = σ w)
    (hσ' : ∀ z ∈ Q.solutions K, Q.IsRegular z → σ' ((z.1, b z.1 z.2), z.2) = c * σ z) :
    (Q.withValue b).count K' σ' = c * Q.count K σ := by
  have h0 (z : (Q.withValue b).solutions K') := isSolution_withValue_iff.1 z.2.1
  have h1 (z : (Q.withValue b).solutions K') : z.1 = ((z.1.1.1, b z.1.1.1 z.1.2), z.1.2) :=
    Prod.ext (Prod.ext rfl (h0 z).2) rfl
  let f : (Q.withValue b).solutions K' ≃ Q.solutions K :=
    { toFun z := ⟨(z.1.1.1, z.1.2), (h0 z).1, (hK _ (h0 z).1).1 (h1 z ▸ z.2.2)⟩
      invFun w := ⟨((w.1.1, b w.1.1 w.1.2), w.1.2), isSolution_withValue_iff.2 ⟨w.2.1, rfl⟩,
        (hK _ w.2.1).2 w.2.2⟩
      left_inv z := Subtype.ext (h1 z).symm
      right_inv _ := rfl }
  let e : Quotient ((Q.withValue b).setoid K') ≃ Quotient (Q.setoid K) :=
    Quotient.congr f fun z w => ⟨fun h => ⟨congrArg (fun l : Λ × ℝ => l.1) h.1, h.2⟩, fun h =>
      ⟨Prod.ext h.1 ((h0 z).2.trans (Eq.trans (by
        rw [hb.eq_of_isGaugeEquivalent _ (h0 z).1.isField h.2]
        exact congrArg (b · _) h.1) (h0 w).2.symm)), h.2⟩⟩
  rw [count, count, ← smul_eq_mul, smul_finsum, ← finsum_comp_equiv e]
  refine finsum_congr fun q => ?_
  have h2 : (Q.setoid K).r (e q).out (f q.out) := Quotient.exact (s := Q.setoid K)
    ((Quotient.out_eq (s := Q.setoid K) (e q)).trans (congrArg e q.out_eq.symm))
  have h3 : (Q.withValue b).IsRegular q.out.1 ↔ Q.IsRegular (f q.out).1 :=
    isRegular_withValue_iff hb (h0 _).1.isField
  by_cases h4 : Q.IsRegular (f q.out).1
  · obtain ⟨h5, h6⟩ := hσ _ (f q.out).2 _ (e q).out.2 h2.1.symm (𝒯.equivalence.symm h2.2) h4
    rw [if_pos (h3.2 h4), if_pos h5, ← h6, smul_eq_mul, ← hσ' _ (f q.out).2 h4]
    exact congrArg σ' (h1 _)
  · rw [if_neg (h3.not.2 h4), if_neg fun h5 => h4 (hσ _ (e q).out.2 _ (f q.out).2 h2.1 h2.2 h5).1,
      smul_zero]

end Problem

end FurtherProofs.InstantonKnot
