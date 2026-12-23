/-
Decompositions of the unit and weak equivalences.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Extend

/-!
# Decompositions of the unit and weak equivalences

## Main results

* `FurtherProofs.MultifusionClassification.Framed.isDecomposed_iff`: weak equivalences preserve
  and reflect the decompositions of the unit into simple summands.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

section

variable {X Y : CentralCat.{w, u} k (Fin 1) E} {Ψ : X ⟶ Y}

/-- A weak equivalence is an isomorphism on the endomorphisms of the identity of the unit. -/
theorem exists_linearEquiv_pushed (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor) :
    ∃ f : (𝟙 (X.toGrayCat.unit 0) ⟶ 𝟙 (X.toGrayCat.unit 0)) ≃ₗ[k]
      (𝟙 (Y.toGrayCat.unit 0) ⟶ 𝟙 (Y.toGrayCat.unit 0)),
      (∀ a, f a = pushed Ψ a) ∧ (∀ a b, f (a ≫ b) = f a ≫ f b) ∧ f (𝟙 _) = 𝟙 _ := by
  have := isEquivalence_endMap hΨ 0
  let f : (𝟙 (X.toGrayCat.unit 0) ⟶ 𝟙 (X.toGrayCat.unit 0)) →ₗ[k]
      (𝟙 (Y.toGrayCat.unit 0) ⟶ 𝟙 (Y.toGrayCat.unit 0)) :=
    { toFun := pushed Ψ
      map_add' := fun a b => by
        refine (congrArg (_ ≫ · ≫ _) ((Ψ.functor.endMap 0).map_add (f := a) (g := b))).trans ?_
        rw [Preadditive.add_comp, Preadditive.comp_add]
        rfl
      map_smul' := fun r a => by
        refine (congrArg (_ ≫ · ≫ _) ((Ψ.functor.endMap 0).map_smul r a)).trans ?_
        rw [Linear.smul_comp, Linear.comp_smul]
        rfl }
  refine ⟨LinearEquiv.ofBijective f ((Iso.homCongr
    (Functor.Monoidal.εIso (Ψ.functor.endMap 0)).symm
      (Functor.Monoidal.εIso (Ψ.functor.endMap 0)).symm).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful (Ψ.functor.endMap 0)).map_bijective _ _)),
    fun _ => rfl, fun a b => ?_, ?_⟩
  · change pushed Ψ _ = pushed Ψ _ ≫ pushed Ψ _
    simp [pushed]
  · change pushed Ψ _ = _
    simp [pushed]

end

/-- **Weak equivalences preserve and reflect the decompositions of the unit.** -/
theorem Framed.isDecomposed_iff [Fintype ι] {X Y : Framed.{w, u} k ι E} (Φ : X ⟶ Y)
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor) :
    X.IsDecomposed ↔ Y.IsDecomposed := by
  obtain ⟨f, hf, hmul, hone⟩ := exists_linearEquiv_pushed hΦ
  have h (i : ι) : f (X.frame i) = Y.frame i := (hf _).trans (pushed_frame Φ i)
  constructor
  · intro hX
    refine ⟨fun i => ?_, fun {i j} hij => ?_, ?_, fun i a => ?_, fun i => ?_⟩
    · rw [← h, ← hmul, hX.idempotent]
    · rw [← h, ← h, ← hmul, hX.orthogonal hij, map_zero]
    · simp only [← h]
      rw [← map_sum, hX.sum_eq, hone]
    · obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨c, hc⟩ := hX.minimal i a
      exact ⟨c, by rw [← h, ← hmul, hc, map_smul]⟩
    · rw [← h]
      exact (map_ne_zero_iff f f.injective).2 (hX.ne_zero i)
  · intro hY
    refine ⟨fun i => ?_, fun {i j} hij => ?_, ?_, fun i a => ?_, fun i h0 => ?_⟩
    · exact f.injective (by rw [hmul, h, hY.idempotent])
    · exact f.injective (by rw [hmul, h, h, hY.orthogonal hij, map_zero])
    · exact f.injective (by rw [map_sum, hone, ← hY.sum_eq]; simp only [h])
    · obtain ⟨c, hc⟩ := hY.minimal i (f a)
      exact ⟨c, f.injective (by rw [hmul, h, hc, map_smul, h])⟩
    · exact hY.ne_zero i (by rw [← h, h0, map_zero])

end FurtherProofs.MultifusionClassification
