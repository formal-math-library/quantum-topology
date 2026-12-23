import Canon.Lemmas.LanglandsTheory.HeckeSteps.ColourFactor
import Canon.Lemmas.LanglandsTheory.HeckeSteps.ScalarFactor
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Operations of Hecke actions are composites of steps at one output

An output of an operation is kept when it has one input, with the same labels, clusters and kind,
and for the module also nothing that acts.  Every operation is a composite of operations all of
whose outputs but one are kept.

## Main definitions and results

* `LanglandsTheory.HeckeSteps.IsStep`: operations with at most one output that is not kept.
* `LanglandsTheory.HeckeSteps.multiplicativeClosure_steps`: they generate.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeSteps

variable {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y)

/-- A colour of the output with one input, which has the same labels, clusters and kind. -/
def IsKeptColour (b : Fin Y.points.index.card) : Prop :=
  ∃ a, (∀ a', f.points.index a' = some b ↔ a' = a) ∧
    (X.points.colour a).isHecke = (Y.points.colour b).isHecke ∧
    ∃ h, Function.Bijective (f.points.label a b h) ∧
      ∀ i i', (X.points.colour a).cluster i i' →
        (Y.points.colour b).cluster (f.points.label a b h i) (f.points.label a b h i')

/-- A scalar of the output with one input. -/
def IsKeptScalar (s : Fin Y.scalars.card) : Prop :=
  ∃ a, ∀ a', f.scalars a' = MarkedPos.elem s ↔ a' = a

/-- The module is kept: nothing acts and its labels are those of the input. -/
def IsKeptModule : Prop :=
  (∀ a, f.act a = none) ∧ (∀ a, f.scalars a ≠ MarkedPos.marked ()) ∧ Function.Bijective f.label

/-- An operation with at most one output that is not kept: the module, a colour or a scalar. -/
inductive IsStep : Prop
  | module (hc : ∀ b, IsKeptColour f b) (hs : ∀ s, IsKeptScalar f s)
  | colour (b₀ : Fin Y.points.index.card) (hc : ∀ b, b ≠ b₀ → IsKeptColour f b)
      (hs : ∀ s, IsKeptScalar f s) (hm : IsKeptModule f)
  | scalar (s₀ : Fin Y.scalars.card) (hc : ∀ b, IsKeptColour f b)
      (hs : ∀ s, s ≠ s₀ → IsKeptScalar f s) (hm : IsKeptModule f)

/-- The steps, as a class of operations. -/
def steps : MorphismProperty HeckeActionOperad.{w} := fun _ _ f => IsStep f

section Colour

variable (b : Fin Y.points.index.card)

/-- The first step of a factorisation at a colour is a step. -/
theorem isStep_first : IsStep (first f b) := by
  refine .colour ((middleEquiv f b).symm (composed f b)) (fun j hj => ?_)
    (fun s => ⟨s, fun s' => ?_⟩) ⟨fun _ => rfl, fun a h => ?_, Function.bijective_id⟩
  · have key : ∀ o : MiddleSet f b, o ≠ composed f b →
        ∃ a, (∀ a', toMiddle f b a' = o ↔ a' = a) ∧
          (X.points.colour a).isHecke = (colourOf b o.1).isHecke ∧
          ∃ h : (toMiddle f b a).1 = o.1, Function.Bijective (firstLabel f b a o.1 h) ∧
            ∀ i i', (X.points.colour a).cluster i i' →
              (colourOf b o.1).cluster (firstLabel f b a o.1 h i) (firstLabel f b a o.1 h i') := by
      rintro ⟨o, ho⟩ hne
      match o, ho with
      | none, _ => exact absurd rfl hne
      | some a, ho =>
        have ha : toMiddle f b a = ⟨some a, ho⟩ := by rw [toMiddle, dif_neg (ho a rfl)]
        exact ⟨a, fun a' => ⟨fun e => (toMiddle_eq_some f b (congrArg Subtype.val e)).1,
          fun e => e ▸ ha⟩, rfl, congrArg Subtype.val ha, Function.bijective_id, fun _ _ h => h⟩
    obtain ⟨a, ha, hk, h, hbij, hcl⟩ :=
      key (middleEquiv f b j) fun e => hj ((middleEquiv f b).eq_symm_apply.2 e)
    refine ⟨a, fun a' => ⟨fun e => (ha a').1 (toMiddle_of_firstIndex f b e), fun e => ?_⟩, hk,
      congrArg some ((middleEquiv f b).symm_apply_eq.2 ((ha a).2 rfl)), hbij, hcl⟩
    exact congrArg some ((middleEquiv f b).symm_apply_eq.2 ((ha a').2 e))
  · exact ⟨fun e => Sum.inr_injective (Option.some_injective _ e), fun e => e ▸ rfl⟩
  · exact nomatch Option.some_injective _ h

/-- In the second step the composed colour is kept. -/
theorem isKeptColour_second : IsKeptColour (second f b) b := by
  let j := (middleEquiv f b).symm (composed f b)
  have hj : middleEquiv f b j = composed f b := Equiv.apply_symm_apply _ _
  refine ⟨j, fun j' => ⟨fun e => ?_, fun e => ?_⟩, ?_, ?_⟩
  · refine (middleEquiv f b).eq_symm_apply.2 ((eq_composed_iff f b).2 ?_)
    change secondIndexOf f b (middleEquiv f b j').1 = some b at e
    rcases h : (middleEquiv f b j').1 with _ | a
    · rfl
    · rw [h] at e
      exact absurd e ((middleEquiv f b j').2 a h)
  · subst e
    change secondIndexOf f b (middleEquiv f b j).1 = some b
    rw [hj]
    rfl
  · change (colourOf b (middleEquiv f b j).1).isHecke = _
    rw [hj]
    rfl
  · have key : ∀ o, o = (none : Option (Fin X.points.index.card)) →
        ∃ h : secondIndexOf f b o = some b, Function.Bijective (secondLabelOf f b o b h) ∧
          ∀ i i', (colourOf b o).cluster i i' →
            (Y.points.colour b).cluster (secondLabelOf f b o b h i) (secondLabelOf f b o b h i') := by
      rintro _ rfl
      exact ⟨rfl, Function.bijective_id, fun _ _ h => h⟩
    exact key _ (congrArg Subtype.val hj)

/-- The colours kept by the operation are kept by the second step. -/
theorem IsKeptColour.second {c : Fin Y.points.index.card} (hc : IsKeptColour f c) :
    IsKeptColour (HeckeSteps.second f b) c := by
  by_cases hcb : c = b
  · exact hcb ▸ isKeptColour_second f b
  obtain ⟨a, ha, hk, hbij⟩ := hc
  let o : MiddleSet f b := ⟨some a, fun a' e h => hcb
    (Option.some_injective _ (((ha a').2 (Option.some_injective _ e).symm).symm.trans h))⟩
  let j := (middleEquiv f b).symm o
  have hj : middleEquiv f b j = o := Equiv.apply_symm_apply _ _
  refine ⟨j, fun j' => ⟨fun e => ?_, fun e => ?_⟩, ?_, ?_⟩
  · refine (middleEquiv f b).eq_symm_apply.2 (Subtype.ext ?_)
    change secondIndexOf f b (middleEquiv f b j').1 = some c at e
    rcases h : (middleEquiv f b j').1 with _ | a'
    · rw [h] at e
      exact absurd (Option.some_injective _ e).symm hcb
    · rw [h] at e
      exact congrArg some ((ha a').1 e)
  · subst e
    change secondIndexOf f b (middleEquiv f b j).1 = some c
    rw [hj]
    exact (ha a).2 rfl
  · change (colourOf b (middleEquiv f b j).1).isHecke = _
    rw [hj]
    exact hk
  · obtain ⟨h, hb, hcl⟩ := hbij
    have key : ∀ o, o = some a → ∃ h : secondIndexOf f b o = some c,
        Function.Bijective (secondLabelOf f b o c h) ∧ ∀ i i', (colourOf b o).cluster i i' →
          (Y.points.colour c).cluster (secondLabelOf f b o c h i) (secondLabelOf f b o c h i') := by
      rintro _ rfl
      exact ⟨h, hb, hcl⟩
    exact key _ (congrArg Subtype.val hj)

end Colour

section Scalar

variable (s : Fin Y.scalars.card)

/-- The first step of a factorisation at a scalar is a step. -/
theorem isStep_firstScalar : IsStep (firstScalar f s) := by
  refine .scalar ((scalarEquiv f s).symm ⟨none, fun _ h => nomatch h⟩)
    (fun b => ⟨b, fun a => ⟨fun e => Option.some_injective _ e, fun e => e ▸ rfl⟩, rfl, rfl,
      Function.bijective_id, fun _ _ h => h⟩)
    (fun j hj => ?_) ⟨fun _ => rfl, fun a h => ?_, Function.bijective_id⟩
  swap
  · exact Sum.inr_ne_inl (Option.some_injective _ h)
  rcases h : scalarEquiv f s j with ⟨_ | a, ho⟩
  · exact absurd ((scalarEquiv f s).eq_symm_apply.2 h) hj
  refine ⟨a, fun a' => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have e' : toScalar f s a' = ⟨some a, ho⟩ :=
      h ▸ (scalarEquiv f s).symm_apply_eq.1 (Sum.inr_injective (Option.some_injective _ e))
    by_cases ha : f.scalars a' = MarkedPos.elem s
    · rw [toScalar, dif_pos ha] at e'
      exact nomatch congrArg Subtype.val e'
    · rw [toScalar, dif_neg ha] at e'
      exact Option.some_injective _ (congrArg Subtype.val e')
  · subst e
    refine congrArg MarkedPos.elem ((scalarEquiv f s).symm_apply_eq.2 ?_)
    rw [h, toScalar, dif_neg (ho a' rfl)]

/-- In the second step the product is kept. -/
theorem isKeptScalar_secondScalar : IsKeptScalar (secondScalar f s) s := by
  refine ⟨(scalarEquiv f s).symm ⟨none, fun _ h => nomatch h⟩, fun j => ⟨fun e => ?_, fun e => ?_⟩⟩
  · refine (scalarEquiv f s).eq_symm_apply.2 (Subtype.ext ?_)
    change secondScalarOf f s (scalarEquiv f s j).1 = _ at e
    rcases h : (scalarEquiv f s j).1 with _ | a
    · rfl
    · rw [h] at e
      exact absurd e ((scalarEquiv f s j).2 a h)
  · subst e
    change secondScalarOf f s _ = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- The scalars kept by the operation are kept by the second step. -/
theorem IsKeptScalar.secondScalar {t : Fin Y.scalars.card} (ht : IsKeptScalar f t) :
    IsKeptScalar (HeckeSteps.secondScalar f s) t := by
  by_cases hts : t = s
  · exact hts ▸ isKeptScalar_secondScalar f s
  obtain ⟨a, ha⟩ := ht
  refine ⟨(scalarEquiv f s).symm ⟨some a, fun a' e h => hts (Sum.inr_injective
    (Option.some_injective _ (((ha a').2 (Option.some_injective _ e).symm).symm.trans h)))⟩,
    fun j => ⟨fun e => ?_, fun e => ?_⟩⟩
  · refine (scalarEquiv f s).eq_symm_apply.2 (Subtype.ext ?_)
    change secondScalarOf f s (scalarEquiv f s j).1 = _ at e
    rcases h : (scalarEquiv f s j).1 with _ | a'
    · rw [h] at e
      exact absurd (Sum.inr_injective (Option.some_injective _ e)).symm hts
    · rw [h] at e
      exact congrArg some ((ha a').1 e)
  · subst e
    change secondScalarOf f s _ = _
    rw [Equiv.apply_symm_apply]
    exact (ha a).2 rfl

end Scalar

open scoped Classical in
/-- The number of outputs other than the module that are not kept. -/
def unkeptCount : ℕ :=
  (Finset.univ.filter fun b => ¬ IsKeptColour f b).card +
    (Finset.univ.filter fun s => ¬ IsKeptScalar f s).card

open scoped Classical in
/-- **The steps generate all operations.** -/
theorem multiplicativeClosure_steps : steps.multiplicativeClosure f := by
  generalize hn : unkeptCount f = n
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    subst hn
    by_cases hc : ∀ b, IsKeptColour f b
    · by_cases hs : ∀ s, IsKeptScalar f s
      · exact .of f (IsStep.module hc hs)
      · obtain ⟨s, hs⟩ := not_forall.1 hs
        rw [← firstScalar_comp_secondScalar f s]
        refine MorphismProperty.comp_mem _ _ _ (.of _ (isStep_firstScalar f s))
          (ih _ ?_ (secondScalar f s) rfl)
        refine Nat.add_lt_add_of_le_of_lt
          (Finset.card_le_card fun b => by
            simp [show IsKeptColour (secondScalar f s) b from hc b]) (Finset.card_lt_card ?_)
        refine (Finset.ssubset_iff_of_subset fun t ht => ?_).2 ⟨s, by simp [hs],
          by simp [isKeptScalar_secondScalar f s]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact fun h => ht (IsKeptScalar.secondScalar f s h)
    · obtain ⟨b, hb⟩ := not_forall.1 hc
      rw [← first_comp_second f b]
      refine MorphismProperty.comp_mem _ _ _ (.of _ (isStep_first f b))
        (ih _ ?_ (second f b) rfl)
      refine Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card ?_)
        (Finset.card_le_card fun t ht => by exact ht)
      refine (Finset.ssubset_iff_of_subset fun t ht => ?_).2 ⟨b, by simp [hb],
        by simp [isKeptColour_second f b]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact fun h => ht (IsKeptColour.second f b h)

end LanglandsTheory.HeckeSteps
