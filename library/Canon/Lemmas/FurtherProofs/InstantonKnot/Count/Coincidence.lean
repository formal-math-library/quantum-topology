/-
Problems of gauge theory which agree at fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple

/-!
# Problems which agree at fields

Only the terms at fields matter for the solutions of an equation of gauge theory, for its linearised
problems and for their signs.

## Main definitions

* `FurtherProofs.InstantonKnot.Orientation.IsMultiple e o o'`: orientations which agree up to a
  sign.
* `FurtherProofs.InstantonKnot.Problem.Coincides P P'`: the two problems agree at fields.

## Main results

* `FurtherProofs.InstantonKnot.Problem.Coincides.isRegularTo_iff`: regular solutions agree.
* `FurtherProofs.InstantonKnot.Problem.Coincides.number_eq`: the numbers of solutions agree.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.signs`: coherent signs agree.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Orientation

section

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D D' : Z → E →L[ℝ] F}

/-- An orientation of the same operators. -/
def congr (o : Orientation D) (h : ∀ z, D' z = D z) : Orientation D' where
  sign := o.sign
  sign_eq_one_or hS := o.sign_eq_one_or (hS.trans (h _))
  sign_eq_mul_relSign hS hS' := o.sign_eq_mul_relSign (hS.trans (h _)) (hS'.trans (h _))
  eventually_sign_eq hS hi := (o.eventually_sign_eq (hS.trans (h _)) hi).mono
    fun _ hx hS' => hx (hS'.trans (h _))

private theorem congr_rfl (o : Orientation D) : o = o.congr fun _ => rfl := rfl

/-- The orientation `o'` is the multiple of `o` by the sign `e`. -/
def IsMultiple (e : ℤˣ) (o o' : Orientation D) : Prop :=
  ∀ z ⦃p q : ℕ⦄ ⦃S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)⦄, corner S = D z → S.IsInvertible →
    o'.sign z S = e * o.sign z S

end

private theorem IsGlued.congr {ι E F Z E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D D' : Z → E →L[ℝ] F} {D₁ D₁' : Z₁ → E₁ →L[ℝ] F₁}
    {D₂ D₂' : Z₂ → E₂ →L[ℝ] F₂} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
    {χ : ι → Z₁ → Z₂ → ℤ} {o : Orientation D} {o₁ : Orientation D₁} {o₂ : Orientation D₂}
    {o' : Orientation D'} {o₁' : Orientation D₁'} {o₂' : Orientation D₂'}
    (ho : IsGlued l P χ (fun _ => o) o₁ o₂) {h : ∀ z, D' z = D z} (ho' : o' = o.congr h)
    {h₁ : ∀ z, D₁' z = D₁ z} (ho₁ : o₁' = o₁.congr h₁) {h₂ : ∀ z, D₂' z = D₂ z}
    (ho₂ : o₂' = o₂.congr h₂) : IsGlued l P χ (fun _ => o') o₁' o₂' := by
  obtain rfl : D' = D := funext h
  obtain rfl : D₁' = D₁ := funext h₁
  obtain rfl : D₂' = D₂ := funext h₂
  rw [ho', ho₁, ho₂]
  exact ho

end Orientation

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*}

/-- The problems have the same metrics and conditions, and the same terms at fields and at their
variations. -/
structure Coincides (P P' : Problem 𝒯 Λ Φ) : Prop where
  metric_eq : P'.metric = P.metric
  condition_eq : P'.condition = P.condition
  term_eq {A : M → V} {w : M → D} (l : Λ) : 𝒯.IsField A → 𝒯.bundle.IsSmooth w →
    P'.term l (A + fun x => 𝒯.inclusion (w x)) = P.term l (A + fun x => 𝒯.inclusion (w x))

namespace Coincides

variable {P P' : Problem 𝒯 Λ Φ} (h : P.Coincides P')
include h

theorem symm : P'.Coincides P :=
  ⟨h.metric_eq.symm, h.condition_eq.symm, fun l hA hw => (h.term_eq l hA hw).symm⟩

/-- The equations at the variations of a field. -/
private theorem equation_eq {A : M → V} {w : M → D} (l : Λ) (hA : 𝒯.IsField A)
    (hw : 𝒯.bundle.IsSmooth w) : P'.equation (l, A + fun x => 𝒯.inclusion (w x)) =
      P.equation (l, A + fun x => 𝒯.inclusion (w x)) :=
  funext fun x => congrArg₂ (· + ·) (by rw [h.metric_eq]) (congrFun (h.term_eq l hA hw) x)

variable [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {z : Λ × (M → V)} {K : Set (Λ × (M → V))} {k : ℤ}

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
theorem isSolution_iff : P'.IsSolution z ↔ P.IsSolution z := by
  have h1 (hz : 𝒯.IsField z.2) : P'.equation z = P.equation z := by
    have h1 := h.equation_eq (w := 0) z.1 hz MetricBundle.isSmooth_zero
    have h2 : (z.2 + fun x => 𝒯.inclusion ((0 : M → D) x)) = z.2 :=
      funext fun x => (congrArg _ (map_zero _)).trans (add_zero _)
    rwa [h2] at h1
  exact ⟨fun hz => ⟨hz.1, (h1 hz.1).symm.trans hz.2, h.condition_eq ▸ hz.3⟩,
    fun hz => ⟨hz.1, (h1 hz.1).trans hz.2, h.condition_eq ▸ hz.3⟩⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

theorem isLinearization_iff (hz : 𝒯.IsField z.2)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P'.IsLinearization z L ↔ P.IsLinearization z L := by
  refine forall₄_congr fun l J w hw => ?_
  have h1 (s : ℝ) : P'.sliceEquation z (s • (l, fun x => 𝒯.inclusion (w x))) =
      P.sliceEquation z (s • (l, fun x => 𝒯.inclusion (w x))) := by
    have h2 : z + s • (l, fun x => 𝒯.inclusion (w x)) =
        (z.1 + s • l, z.2 + fun x => 𝒯.inclusion (s • w x)) :=
      Prod.ext rfl (congrArg (z.2 + ·) (funext fun x => (map_smul _ _ _).symm))
    funext x
    rw [sliceEquation, sliceEquation, h2, h.equation_eq _ hz (hw.isSmooth.const_smul s),
      h.metric_eq]
  simp only [h1, h.condition_eq]

theorem linearization_eq (hz : 𝒯.IsField z.2) : P'.linearization z = P.linearization z := by
  by_cases hL : ∃ L, P.IsLinearization z L
  · obtain ⟨L, hL⟩ := hL
    exact ((h.isLinearization_iff hz).2 hL).linearization_eq.trans hL.linearization_eq.symm
  · have hL' : ¬∃ L, P'.IsLinearization z L := fun ⟨L, hL'⟩ =>
      hL ⟨L, (h.isLinearization_iff hz).1 hL'⟩
    rw [linearization, linearization, dif_neg hL, dif_neg hL']

theorem fieldOperator_eq : P'.fieldOperator z = P.fieldOperator z := by
  by_cases hz : 𝒯.IsField z.2
  · rw [fieldOperator, fieldOperator, if_pos hz, if_pos hz, h.linearization_eq hz]
  · rw [fieldOperator, fieldOperator, if_neg hz, if_neg hz]

theorem isRegularTo_iff : P'.IsRegularTo K k ↔ P.IsRegularTo K k := by
  refine forall_congr' fun z => ⟨fun h1 hz L hL => ?_, fun h1 hz L hL => ?_⟩
  · exact h1 ⟨h.isSolution_iff.2 hz.1, hz.2⟩ L ((h.isLinearization_iff hz.1.isField).2 hL)
  · exact h1 ⟨h.isSolution_iff.1 hz.1, hz.2⟩ L ((h.isLinearization_iff hz.1.isField).1 hL)

/-- **The numbers of solutions agree.** -/
theorem number_eq (sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ) :
    P'.number K sgn = P.number K sgn := by
  classical
  have h1 (S S' : Set (Λ × (M → V))) (hS : S = S') (r : Setoid S) (r' : Setoid S')
      (hr : ∀ a b ha hb ha' hb', r ⟨a, ha⟩ ⟨b, hb⟩ ↔ r' ⟨a, ha'⟩ ⟨b, hb'⟩)
      (f : Λ × (M → V) → ℤ) : ∑ᶠ c : Quotient r, f c.out.1 = ∑ᶠ c : Quotient r', f c.out.1 := by
    subst hS
    obtain rfl : r = r' := Setoid.ext fun a b => hr _ _ _ _ _ _
    rfl
  have h2 : P'.solutions K = P.solutions K := ext fun z => and_congr_left' h.isSolution_iff
  refine (finsum_congr fun c => ?_).trans (h1 _ _ h2 _ _ (fun _ _ _ _ _ _ => .rfl) fun z =>
    if P.IsRegular z then sgn z (P.linearization z) else 0)
  have hc := c.out.2.1.isField
  have h3 : P'.IsRegular c.out.1 ↔ P.IsRegular c.out.1 :=
    exists_congr fun L => and_congr_left' (h.isLinearization_iff hc)
  simp only [h3, h.linearization_eq hc]

/-- The orientations of the linearised equations agree. -/
def signs (o : P.Signs K) : P'.Signs K := o.congr fun _ => h.fieldOperator_eq

/-- **The numbers of solutions** for two orientations which agree up to a sign. -/
theorem number_eq_mul [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {K' : Set (Λ × (M → V))}
    {o : P.Signs K} {o' : P'.Signs K} {e : ℤˣ} (he : o'.IsMultiple e (h.signs o)) :
    P.number K' o.sgn = e * P'.number K' o'.sgn := by
  classical
  refine (h.number_eq _).symm.trans (Eq.trans (finsum_congr fun c => ?_) (number_smul o' e P'))
  by_cases hc : P'.IsRegular c.out.1
  · rw [if_pos hc, if_pos hc]
    obtain ⟨L, hL, hi⟩ := hc
    show o.sgn _ (P'.linearization _) = (e • o').sgn _ (P'.linearization _)
    rw [hL.linearization_eq, Signs.sgn, Signs.sgn]
    split_ifs with hz
    · exact he _ ((corner_bordered L).trans (hL.fieldOperator_eq c.out.2.1.isField).symm)
        (isInvertible_bordered hi)
    · rfl
  · rw [if_neg hc, if_neg hc]

end Coincides

end Problem

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ κ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P P' : Family F Λ}
  {o : ∀ x, P.Signs (W.withLimits x)} (h : (P.problem fun _ _ => ()).Coincides
    (P'.problem fun _ _ => ()))

/-- The signs near critical connections. -/
private theorem nearSigns_signs (U : Set Λ) (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W.nearSigns (fun x => h.signs (o x)) U B =
      (W.nearSigns o U B).congr fun _ => h.fieldOperator_eq := rfl

variable [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- **Coherent signs** agree. -/
theorem QuaternionBundle.Ends.IsCoherent.signs (ho : W.IsCoherent r d o₀ P o) :
    W.IsCoherent r d o₀ P' fun x => h.signs (o x) where
  isInvariant x g z z' hz hz' p q L hL :=
    ho.isInvariant x g z z' hz hz' (hL.trans h.fieldOperator_eq)
  incoming l B k C hk := by
    obtain ⟨U, hU, h1⟩ := ho.incoming l B C hk
    refine ⟨U, hU, ?_⟩
    exact h1.congr (nearSigns_signs h _ _) (nearSigns_signs h _ _) (Orientation.congr_rfl _)
  outgoing l B k C hk := by
    obtain ⟨U, hU, h1⟩ := ho.outgoing l B C hk
    refine ⟨U, hU, ?_⟩
    exact h1.congr (nearSigns_signs h _ _) (Orientation.congr_rfl _) (nearSigns_signs h _ _)

end FurtherProofs.InstantonKnot
