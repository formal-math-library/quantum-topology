/-
Ambidextrous traces, trivalent-ambidextrous pairs and pairwise ambidextrous families.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.Key
import Canon.RelativeModular.Spherical.AmbidextrousTrace
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous

/-!
# Ambidextrous traces and trivalent-ambidextrous pairs

For a class `A` of simple objects of a pivotal category that is closed under duals and a function
`d` that is invariant under duality on `A`, the law `d V * ⟨tr_r^W f⟩ = d W * ⟨tr_l^V f⟩` for the
endomorphisms `f` of `V ⊗ W` says that `d V` is the value at the identity of an ambidextrous trace
on `A`, and implies that `(A, d)` is a trivalent-ambidextrous pair.

## Main results

* `ModifiedTrace.IsPairwiseAmbidextrous.exists_isAmbidextrousTrace`: the trace with given values.
* `FurtherTheory.IsAmbidextrousTrace.isPairwiseAmbidextrous`: the law, from the trace.
* `ModifiedTrace.IsPairwiseAmbidextrous.isTrivalentAmbidextrous`: the pair `(A, d)`.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {A : ObjectProperty C}
  {d : C → k}

attribute [local instance] leftDualPairing

namespace ModifiedTrace

/-- The law for two members of the family, in partial traces for the pivotal isomorphisms. -/
theorem IsPairwiseAmbidextrous.mul_eq_mul (h : IsPairwiseAmbidextrous k A d) {V W : C}
    (hV : A V) (hW : A W) (f : V ⊗ W ⟶ V ⊗ W) {a b : k}
    (ha : partialTracePlus pivotalNatIso f = a • 𝟙 V)
    (hb : partialTraceMinus pivotalNatIso f = b • 𝟙 W) : d V * a = d W * b := by
  rw [partialTracePlus_eq_ptrRight] at ha
  rw [partialTraceMinus_eq_ptrLeft] at hb
  rw [← (h.simple hV).endScalar_eq ha, ← (h.simple hW).endScalar_eq hb]
  exact h.ambidextrous hV hW f

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The dual of a multiple of the identity, turned round by the pivotal isomorphism. -/
theorem pivotalIso_conj_smul_id (V : C) (b : k) :
    (pivotalIso V).hom ≫ (b • 𝟙 (Vᘁ : C))ᘁ ≫ (pivotalIso V).inv = b • 𝟙 V := by
  have hb : (b • 𝟙 (Vᘁ : C))ᘁ = b • 𝟙 ((Vᘁ : C)ᘁ : C) := by
    rw [← rightAdjointMate_id]
    simp [rightAdjointMate]
  rw [hb, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- A pairwise ambidextrous family has an ambidextrous trace with the value `d V` at `𝟙 V`. -/
theorem IsPairwiseAmbidextrous.exists_isAmbidextrousTrace (h : IsPairwiseAmbidextrous k A d) :
    ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k, FurtherTheory.IsAmbidextrousTrace k A t ∧
      ∀ V, A V → t V (𝟙 V) = d V := by
  have hex (V : C) : ∃ t : (V ⟶ V) →ₗ[k] k, A V → t (𝟙 V) = d V := by
    by_cases hV : A V
    · have hb := (h.simple hV).bijective_algebraMap
      exact ⟨{
        toFun := fun f => d V * endScalar k f
        map_add' := fun f g => by rw [endScalar_add hb, mul_add]
        map_smul' := fun a f => by
          rw [endScalar_smul hb, mul_left_comm, RingHom.id_apply, smul_eq_mul] },
        fun _ => by simp [endScalar_id k (h.simple hV).id_ne_zero]⟩
    · exact ⟨0, fun h => absurd h hV⟩
  choose t ht using hex
  refine ⟨t, ⟨fun V W hV hW f => ?_, fun V W hV hW f => ?_⟩, ht⟩
  · obtain ⟨a, ha⟩ := (h.simple hW).2 (partialTracePlus pivotalNatIso f)
    obtain ⟨b, hb⟩ := (h.simple (h.dual_mem hV)).2 (partialTraceMinus pivotalNatIso f)
    dsimp only at ha hb
    rw [← ha, ← hb, pivotalIso_conj_smul_id, map_smul, map_smul, ht V hV, ht W hW, smul_eq_mul,
      smul_eq_mul, mul_comm, mul_comm a, h.mul_eq_mul hW (h.dual_mem hV) f ha.symm hb.symm,
      h.apply_dual hV]
  · obtain ⟨a, ha⟩ := (h.simple (h.dual_mem hV)).2 (partialTracePlus pivotalNatIso f)
    obtain ⟨b, hb⟩ := (h.simple hW).2 (partialTraceMinus pivotalNatIso f)
    dsimp only at ha hb
    rw [← ha, ← hb, pivotalIso_conj_smul_id, map_smul, map_smul, ht V hV, ht W hW, smul_eq_mul,
      smul_eq_mul, mul_comm, mul_comm b, ← h.mul_eq_mul (h.dual_mem hV) hW f ha.symm hb.symm,
      h.apply_dual hV]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Isomorphic members of a pairwise ambidextrous family have the same scalar. -/
theorem IsPairwiseAmbidextrous.apply_eq_of_iso (h : IsPairwiseAmbidextrous k A d) {V W : C}
    (hV : A V) (hW : A W) (e : V ≅ W) : d V = d W := by
  have hf := h.mul_eq_mul hV (h.dual_mem hW)
    (e.hom ▷ (Wᘁ : C) ≫ capCupRight W ≫ e.inv ▷ (Wᘁ : C)) (a := 1) (b := 1) ?_ ?_
  · rwa [mul_one, mul_one, h.apply_dual hW] at hf
  · rw [partialTracePlus_eq_ptrRight, ptrRight_natural, ptrRight_capCupRight]
    simp
  · rw [partialTraceMinus_eq_ptrLeft, ptrLeft_cyclic, Category.assoc, ← comp_whiskerRight,
      ptrLeft_capCupRight_whiskerRight]
    simp

/-- A pairwise ambidextrous family is a trivalent-ambidextrous pair. -/
theorem IsPairwiseAmbidextrous.isTrivalentAmbidextrous (h : IsPairwiseAmbidextrous k A d) :
    FurtherTheory.IsTrivalentAmbidextrous k A d where
  isSimple _ hV := h.simple hV
  rightDual_mem _ hV := h.dual_mem hV
  apply_rightDual _ hV := h.apply_dual hV
  apply_eq_of_iso _ _ hV hW e := h.apply_eq_of_iso hV hW e
  cut_eq_cut V W S hV hW hS f g a b c ha hb hc := by
    rw [partialTracePlus_eq_ptrRight] at ha
    rw [partialTraceMinus_eq_ptrLeft] at hb
    rw [← (h.simple hV).endScalar_eq ha, ← (h.simple hW).endScalar_eq hb,
      ← (h.simple hS).endScalar_eq hc]
    exact ⟨h.key_right hV hS f g, h.key_left hW hS f g⟩

end ModifiedTrace

namespace FurtherTheory

open ModifiedTrace

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Simple objects with an ambidextrous trace form a pairwise ambidextrous family with the values
of the trace at the identities, when these are invariant under duality. -/
theorem IsAmbidextrousTrace.isPairwiseAmbidextrous {t : ∀ V : C, (V ⟶ V) →ₗ[k] k}
    (ht : IsAmbidextrousTrace k A t) (hs : ∀ V, A V → ModifiedTrace.IsSimple k V)
    (hA : ∀ V, A V → A (Vᘁ : C)) (hd : ∀ V, A V → d V = t V (𝟙 V) ∧ d (Vᘁ : C) = d V) :
    IsPairwiseAmbidextrous k A d where
  simple {V} hV := hs V hV
  dual_mem {V} hV := hA V hV
  apply_dual {V} hV := (hd V hV).2
  ambidextrous {V W} hV hW f := by
    obtain ⟨a, ha⟩ := (hs V hV).2 (ptrRight W f)
    obtain ⟨b, hb⟩ := (hs W hW).2 (ptrLeft V f)
    dsimp only at ha hb
    have hl := ht.left (Wᘁ : C) V (hA W hW) hV
      (V ◁ (pivotalIso W).inv ≫ f ≫ V ◁ (pivotalIso W).hom)
    rw [partialTraceMinus_eq_ptrLeft, partialTracePlus_eq_ptrRight, ptrLeft_natural, ← hb,
      ptrRight_cyclic, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id, ← ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Iso.inv_hom_id, pivotalIso_conj_smul_id, map_smul, map_smul, ← (hd V hV).1,
      ← (hd _ (hA W hW)).1, (hd W hW).2, smul_eq_mul, smul_eq_mul] at hl
    change d V * endScalar k (ptrRight W f) = d W * endScalar k (ptrLeft V f)
    rw [(hs V hV).endScalar_eq ha.symm, (hs W hW).endScalar_eq hb.symm, mul_comm, ← hl, mul_comm]

end FurtherTheory
