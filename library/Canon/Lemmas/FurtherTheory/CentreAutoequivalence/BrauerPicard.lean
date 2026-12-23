/-
The Brauer–Picard group of a fusion category is the group of braided autoequivalences of the centre.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Surjective
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.CentreAction
import Canon.TensorCat.Picard.BraidedAutGroup
import Canon.TensorCat.Picard.BrauerPicard

/-!
# The Brauer–Picard group and the centre

Let `C` be a fusion category over an algebraically closed field of characteristic zero. An
invertible bimodule category `M` turns one braided autoequivalence `α` of the centre of `C` into the
comparison `α z ⊙ₗ - ≅ - ⊙ᵣ z` of its two actions. Equivalent bimodule categories have the same `α`,
different ones different `α`, products have composites, and every `α` occurs.

* `FurtherTheory.CentreAutoequivalence.exists_mulEquiv_braidedAut`: the classes of objects of the
  Brauer–Picard categorical group form the group of braided autoequivalences of the centre.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

noncomputable section

namespace FurtherTheory.CentreAutoequivalence

section Cancel

universe v u v' u' v'' u''

/-- A fully faithful monoidal functor can be cancelled from a monoidal isomorphism. -/
theorem exists_iso_of_comp_iso {A : Type u} [Category.{v} A] [MonoidalCategory A]
    {B : Type u'} [Category.{v'} B] [MonoidalCategory B]
    {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
    {F G : A ⥤ B} [F.LaxMonoidal] [G.LaxMonoidal] (L : B ⥤ E) [L.Monoidal] [L.Full] [L.Faithful]
    (φ : F ⋙ L ≅ G ⋙ L) [NatTrans.IsMonoidal φ.hom] :
    ∃ ψ : F ≅ G, NatTrans.IsMonoidal ψ.hom := by
  refine ⟨Functor.fullyFaithfulCancelRight L φ, ⟨?_, fun X Y => ?_⟩⟩
  · apply L.map_injective
    have h := NatTrans.IsMonoidal.unit (τ := φ.hom)
    simp only [comp_ε, Category.assoc] at h
    rw [Functor.map_comp, Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
    exact (cancel_epi (ε L)).1 h
  · apply L.map_injective
    have h := NatTrans.IsMonoidal.tensor (τ := φ.hom) X Y
    simp only [comp_μ, Category.assoc] at h
    rw [Functor.map_comp, Functor.map_comp, Functor.fullyFaithfulCancelRight_hom_app,
      Functor.map_preimage, ← cancel_epi (μ L _ _), h, ← μ_natural_assoc]
    simp

end Cancel

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- Equivalent bimodule categories attach the same functors to the centre. -/
theorem exists_turning_of_isEquivalent {M N : FinBimodCat k C C} (h : M.IsEquivalent N)
    {α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier} [α.Monoidal] (φ : Turning M α)
    [NatTrans.IsMonoidal φ.hom] : ∃ ψ : Turning N α, NatTrans.IsMonoidal ψ.hom := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨θ, hθ⟩ := exists_turning_regular C
  obtain ⟨ψ, _⟩ := exists_monoidal_comp φ θ ((FinBimodCat.Composite.rightUnit M).postcomp F hF)
  have : NatTrans.IsMonoidal α.leftUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal α.leftUnitor.inv)
  exact exists_turning_of_iso (α := 𝟭 _ ⋙ α) α.leftUnitor.symm ψ

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- An invertible bimodule category attaches only one functor to the centre. -/
theorem exists_iso_of_turning {M : FinBimodCat k C C} (hM : M.IsInvertible)
    {α β : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier} [α.Monoidal] [β.Monoidal]
    (φ : Turning M α) [NatTrans.IsMonoidal φ.hom] (ψ : Turning M β) [NatTrans.IsMonoidal ψ.hom] :
    ∃ i : α ≅ β, NatTrans.IsMonoidal i.hom := by
  have : ((leftCentreModule M).functor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence :=
    hM.isEquivalence_leftCentreFunctor
  have : NatTrans.IsMonoidal (φ ≪≫ ψ.symm).hom :=
    (inferInstance : NatTrans.IsMonoidal (φ.hom ≫ ψ.inv))
  exact exists_iso_of_comp_iso _ (φ ≪≫ ψ.symm)

/-- **The Brauer–Picard group of a fusion category is the group of braided autoequivalences of its
centre** (Theorem 1.1 of Etingof, Nikshych and Ostrik): an object that names the bimodule category
`M` goes to the `α` with `α z ⊙ₗ - ≅ - ⊙ᵣ z` on `M`, monoidally in the central object `z`. -/
theorem exists_mulEquiv_braidedAut {P : Type u} [Category.{v} P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) :
    ∃ e : Skeleton P ≃* Skeleton (BraidedAutGroupoid k (DrinfeldCenter C.carrier)),
      ∀ (X : P) (α : BraidedAutGroupoid k (DrinfeldCenter C.carrier)),
        e (toSkeleton X) = toSkeleton α ↔
          ∃ φ : Turning ((brauerPicardClass k C).toBimod (d.obj X)) α.of.obj.toFunctor,
            NatTrans.IsMonoidal φ.hom := by
  let Aut := BraidedAutGroupoid k (DrinfeldCenter C.carrier)
  let hmon (α : Aut) : α.of.obj.toFunctor.Monoidal :=
    BraidedEquivalenceGroupoid.equivalenceFunctorMonoidal α
  let T (M : FinBimodCat k C C) (α : Aut) : Prop :=
    ∃ φ : Turning M α.of.obj.toFunctor, @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ φ.hom
      (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ (hmon α).toLaxMonoidal _) _
  have h₁ (M : FinBimodCat k C C) (hM : M.IsInvertible) : ∃ α, T M α := by
    obtain ⟨α, _, he, ha, hl, φ, hφ⟩ := CentreAction.exists_monoidal_centreAutoequivalence hM
    refine ⟨⟨⟨LaxMonoidalFunctor.of α, ⟨inferInstanceAs (IsIso (ε α)),
      fun X Y => inferInstanceAs (IsIso (μ α X Y))⟩, ⟨ha, hl⟩, he, fun X Y => ?_⟩⟩, φ, hφ⟩
    exact Functor.LaxBraided.braided (F := α) X Y
  have h₂ {M : FinBimodCat k C C} (hM : M.IsInvertible) {α β : Aut} (hα : T M α) (hβ : T M β) :
      toSkeleton α = toSkeleton β := by
    obtain ⟨φ, hφ⟩ := hα
    obtain ⟨ψ, hψ⟩ := hβ
    obtain ⟨i, hi⟩ := exists_iso_of_turning hM φ ψ
    exact congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk i hi)
  have h₃ {M N : FinBimodCat k C C} {α β : Aut} (hα : T M α) (h : M.IsEquivalent N)
      (i : α ≅ β) : T N β := by
    obtain ⟨φ, hφ⟩ := hα
    obtain ⟨ψ, hψ⟩ := exists_turning_of_isEquivalent h φ
    let j := asIso (BraidedEquivalenceGroupoid.natTrans i.inv)
    have : @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ j.hom (hmon β).toLaxMonoidal
        (hmon α).toLaxMonoidal := i.inv.iso.hom.hom.isMonoidal
    exact exists_turning_of_iso j ψ
  have h₄ {M N : FinBimodCat k C C} (hM : M.IsInvertible) (hN : N.IsInvertible) {α : Aut}
      (hMα : T M α) (hNα : T N α) : M.IsEquivalent N := by
    obtain ⟨φ, hφ⟩ := hMα
    obtain ⟨ψ, hψ⟩ := hNα
    exact isEquivalent_of_turning (hM.isSemisimple ‹_›) hM.exists_not_isZero_of_isFusion
      (hN.isSemisimple ‹_›) hM.isEquivalence_leftCentreFunctor
      hN.isEquivalence_leftCentreFunctor _ φ ψ
  have h₅ (α : Aut) : ∃ M : FinBimodCat k C C, M.IsInvertible ∧ T M α := by
    obtain ⟨-, ⟨_, _⟩, _, hβ⟩ := α.of.property
    let _ : α.of.obj.toFunctor.Braided := { hmon α with braided := hβ }
    exact exists_isInvertible_turning α.of.obj.toFunctor
  have h₆ {M N P : FinBimodCat k C C} (c : FinBimodCat.Composite M N P) {α β : Aut} (hα : T M α)
      (hβ : T N β) : T P (α ⊗ β) := by
    obtain ⟨φ, hφ⟩ := hα
    obtain ⟨ψ, hψ⟩ := hβ
    exact exists_monoidal_comp φ ψ c
  choose A hA using fun X : P => h₁ _ (d.obj X).2
  have hP {X Y : P} : toSkeleton X = toSkeleton Y ↔
      (d.obj X).1.IsEquivalent (d.obj Y).1 := by
    refine ⟨fun h => ?_, fun ⟨F, hF⟩ => ?_⟩
    · obtain ⟨i⟩ := _root_.Quotient.exact h
      exact ⟨d.map i.hom, (d.map_isEquiv i.hom).2⟩
    · obtain ⟨g, -⟩ := d.map_surjective F ⟨hF, hF⟩
      have := d.isCategoricalGroup.toIsGroupoid
      exact congr_toSkeleton_of_iso (asIso g)
  have hT {X : P} {α : Aut} : toSkeleton (A X) = toSkeleton α ↔ T (d.obj X).1 α := by
    refine ⟨fun h => ?_, fun h => h₂ (d.obj X).2 (hA X) h⟩
    obtain ⟨i⟩ := _root_.Quotient.exact h
    exact h₃ (hA X) (hP.1 rfl) i
  let f : Skeleton P → Skeleton Aut := _root_.Quotient.lift (fun X => toSkeleton (A X))
    fun X Y h => (hT.2 (h₃ (hA Y) (hP.1 (_root_.Quotient.sound h).symm) (Iso.refl _)))
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = a := _root_.Quotient.exists_rep a
      obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
      exact hP.2 (h₄ (d.obj X).2 (d.obj Y).2 (hT.1 h) (hA Y))
    · obtain ⟨α, rfl⟩ : ∃ α, toSkeleton α = a := _root_.Quotient.exists_rep a
      obtain ⟨M, hM, h⟩ := h₅ α
      obtain ⟨X, F, -, hF⟩ := d.exists_obj ⟨M, hM⟩
      exact ⟨toSkeleton X, h₂ hM (h₃ (hA X) ⟨F, hF⟩ (Iso.refl _)) h⟩
  refine ⟨{ Equiv.ofBijective f hf with map_mul' := fun a b => ?_ }, fun X α => hT⟩
  obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = a := _root_.Quotient.exists_rep a
  obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
  rw [← Skeleton.toSkeleton_tensorObj]
  exact (hT.2 (h₆ (d.tensor X Y) (hA X) (hA Y))).trans (Skeleton.toSkeleton_tensorObj _ _)

end FurtherTheory.CentreAutoequivalence
