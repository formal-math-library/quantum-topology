/-
Signs of the constant equations of a cylinder with a further parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FurtherParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedSwap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Signs with a further parameter

The constant equations of a cylinder do not depend on parameters.  So signs for these equations are
signs for the equations with a further parameter, and they are coherent with those of the ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Signs.withParameter`: the signs.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsCoherent.withParameter`: they are coherent.
-/

open Set Filter Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The linearised equations do not depend on the further parameter. -/
theorem fieldOperator_family (l : Unit × ℝ) (v : ℝ × D.Slice → PairSpace) :
    ((D.family (Unit × ℝ)).problem fun _ _ => ()).fieldOperator (l, v) =
      ((D.family Unit).problem fun _ _ => ()).fieldOperator ((), v) :=
  Problem.AgreesNear.fieldOperator_eq (.of_forall fun _ => ⟨rfl, rfl, rfl⟩)

private theorem isSolution_forget {z : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)}
    (hz : ((D.family (Unit × ℝ)).problem fun _ _ => ()).IsSolution z) :
    ((D.family Unit).problem fun _ _ => ()).IsSolution ((), z.2) :=
  ⟨hz.isField, hz.equation_eq_zero, rfl⟩

/-- The solution without the further parameter. -/
private def forget {K : Set (ℝ × D.Slice → PairSpace)}
    (z : D.metric.cylinder.FieldSpace ((D.family (Unit × ℝ)).solutions K)) :
    D.metric.cylinder.FieldSpace ((D.family Unit).solutions K) :=
  ⟨((), z.1.2), isSolution_forget z.2.1, z.2.2⟩

private theorem continuous_forget {K : Set (ℝ × D.Slice → PairSpace)} :
    Continuous (forget (D := D) (K := K)) :=
  (LipschitzWith.of_edist_le fun z w => max_le_max_right _ (zero_le (a := edist z.1.1 w.1.1)) :
    LipschitzWith 1 (forget (D := D) (K := K))).continuous

/-- The signs for the equations with a further parameter. -/
def Signs.withParameter (o : D.Signs)
    (x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass) :
    (D.family (Unit × ℝ)).Signs (withLimits D.cylinder.toEnd x) :=
  have hf := continuous_forget (D := D) (K := withLimits D.cylinder.toEnd x)
  have hD := fieldOperator_family (D := D)
  { sign := fun z => (o x).sign (forget z)
    sign_eq_one_or := fun {z _ _ _} hS => (o x).sign_eq_one_or (hS.trans (hD z.1.1 z.1.2))
    sign_eq_mul_relSign := fun {z _ _ _ _ _ _} hS hS' => (o x).sign_eq_mul_relSign
      (hS.trans (hD z.1.1 z.1.2)) (hS'.trans (hD z.1.1 z.1.2))
    eventually_sign_eq := fun {z _ _ _} hS hi => (((o x).comap hf).eventually_sign_eq
      (hS.trans (hD z.1.1 z.1.2)) hi).mono fun y hy h => hy (h.trans (hD y.1.1.1 y.1.1.2)) }

/-- Gauge transformations keep the signs with a further parameter. -/
theorem Signs.isInvariant_withParameter {o : D.Signs}
    {x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass}
    (ho : (o x).IsInvariant) : (o.withParameter x).IsInvariant := by
  intro g z z' h _ _ L hL hi
  have h1 : z'.1.2 = turn g z.1.2 := congrArg Prod.snd h
  exact ho g (forget z) (forget z') (Prod.ext rfl h1)
    (hL.trans (fieldOperator_family z.1.1 z.1.2)) hi

/-- Orientations of the same operators with other parameters are glued, too. -/
private theorem exists_isGlued {ι E F E₁ F₁ E₂ F₂ Λ : Type*} {Z Z₁ Z₂ : Set Unit → Type*}
    {Y Y₁ Y₂ : Set Λ → Type*} [TopologicalSpace Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [∀ U, TopologicalSpace (Z U)]
    [∀ U, TopologicalSpace (Z₁ U)] [∀ U, TopologicalSpace (Z₂ U)] [∀ U, TopologicalSpace (Y U)]
    [∀ U, TopologicalSpace (Y₁ U)] [∀ U, TopologicalSpace (Y₂ U)] {A : ∀ U, Z U → E →L[ℝ] F}
    {A₁ : ∀ U, Z₁ U → E₁ →L[ℝ] F₁} {A₂ : ∀ U, Z₂ U → E₂ →L[ℝ] F₂} {B : ∀ U, Y U → E →L[ℝ] F}
    {B₁ : ∀ U, Y₁ U → E₁ →L[ℝ] F₁} {B₂ : ∀ U, Y₂ U → E₂ →L[ℝ] F₂}
    {o : ∀ U, Orientation (A U)} {o₁ : ∀ U, Orientation (A₁ U)} {o₂ : ∀ U, Orientation (A₂ U)}
    {o' : ∀ U, Orientation (B U)} {o₁' : ∀ U, Orientation (B₁ U)} {o₂' : ∀ U, Orientation (B₂ U)}
    {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ : ℤ} {m : Λ}
    (h : ∃ U ∈ nhds (), Orientation.IsGlued l P (fun _ _ _ => χ) (fun _ => o U) (o₁ U) (o₂ U))
    (f : ∀ U, () ∈ U → Y univ → Z U) (f₁ : ∀ U, () ∈ U → Y₁ univ → Z₁ U)
    (f₂ : ∀ U, () ∈ U → Y₂ univ → Z₂ U) (hA : ∀ U hU z, B univ z = A U (f U hU z))
    (hA₁ : ∀ U hU z, B₁ univ z = A₁ U (f₁ U hU z)) (hA₂ : ∀ U hU z, B₂ univ z = A₂ U (f₂ U hU z))
    (ho : ∀ U hU z {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      (o' univ).sign z S = (o U).sign (f U hU z) S)
    (ho₁ : ∀ U hU z {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)),
      (o₁' univ).sign z S = (o₁ U).sign (f₁ U hU z) S)
    (ho₂ : ∀ U hU z {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)),
      (o₂' univ).sign z S = (o₂ U).sign (f₂ U hU z) S) :
    ∃ U ∈ nhds m, Orientation.IsGlued l P (fun _ _ _ => χ) (fun _ => o' U) (o₁' U) (o₂' U) := by
  obtain ⟨U, hU, h⟩ := h
  have hU' := mem_of_mem_nhds hU
  exact ⟨univ, univ_mem, h.comap tendsto_id (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => hA U hU')
    (hA₁ U hU') (hA₂ U hU') (fun _ => ho U hU') (ho₁ U hU') (ho₂ U hU')⟩

/-- **The signs with a further parameter are coherent.** -/
theorem IsCoherent.withParameter {d : D.CriticalClass → ZMod 2} {o : D.Signs}
    (ho : IsCoherent d o) : D.cylinder.IsCoherent (fun _ => 0)
      (fun | .inl _ => d | .inr _ => d) (fun | .inl _ => o | .inr _ => o) (D.family (Unit × ℝ))
        o.withParameter where
  isInvariant x := Signs.isInvariant_withParameter (ho.isInvariant x)
  incoming _ B {_} C hk :=
    exists_isGlued (SpincBundle.Ends.IsCoherent.incoming ho () B C hk)
      (fun _ hU z => ⟨((), z.1.2), isSolution_forget z.2.1, hU, z.2.2.2⟩)
      (fun _ hU z => ⟨((), z.1.2), isSolution_forget z.2.1, hU, z.2.2.2⟩)
      (fun _ _ => id) (fun _ _ z => fieldOperator_family z.1.1 z.1.2)
      (fun _ _ z => fieldOperator_family z.1.1 z.1.2) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  outgoing _ B {_} C hk :=
    exists_isGlued (SpincBundle.Ends.IsCoherent.outgoing ho () B C hk)
      (fun _ hU z => ⟨((), z.1.2), isSolution_forget z.2.1, hU, z.2.2.2⟩) (fun _ _ => id)
      (fun _ hU z => ⟨((), z.1.2), isSolution_forget z.2.1, hU, z.2.2.2⟩)
      (fun _ _ z => fieldOperator_family z.1.1 z.1.2)
      (fun _ _ _ => rfl) (fun _ _ z => fieldOperator_family z.1.1 z.1.2)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

end FurtherProofs.MonopoleKnot.SliceDatum
