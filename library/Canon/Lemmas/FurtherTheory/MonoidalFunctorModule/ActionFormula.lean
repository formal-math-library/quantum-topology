import Canon.Lemmas.FurtherTheory.ModuleAlong.MonoidHom
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction

/-!
# The actions through a monoidal functor

Through a monoidal functor `f : A ⟶ B` the monoidal infinity-category `A` acts on `B` from the left
by `(a, b) ↦ f a ⊗ b` and from the right by `(a, b) ↦ b ⊗ f a`, where the marked source identifies
the objects over the empty family with the underlying infinity-category of `B`.

## Main results

* `FurtherTheory.ModuleReversal.exists_left_formula`
* `FurtherTheory.ModuleReversal.exists_right_formula`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

namespace FurtherTheory.ModuleReversal

open ModuleAlong

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **From the left the action is `(a, b) ↦ f a ⊗ b`.** -/
theorem exists_left_formula (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
        deltaUnderlying 1 q),
      F ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 p).ι ≫ f ∧
        S ≫ (deltaUnderlying 1 q).ι =
          (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f)).ι ≫
            leftModuleOfFunctor.source q f ∧
        InfinityCat.IsEquivalence S ∧
        ∀ T T', IsActionFunctor p (leftModuleOfFunctor.toAlgebra q f) T → IsMonoidalProduct q T' →
          AreNaturallyEquivalent (T ≫ S) ((F ⊗ₘ S) ≫ T') :=
  ⟨fibreMap f hf.1 _, fibreSource hf.1 0, Subcomplex.lift_ι _ _, fibreSource_ι hf.1 0,
    isEquivalence_fibreSource_zero hp hq hf.1, fun _ _ hT hT' =>
      areNaturallyEquivalent_action hp hf hT hT'⟩

/-- The action of the reverse of `A` on the reverse of `B` from the left is `(a, b) ↦ b ⊗ f a`. -/
theorem exists_reversed_formula (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying (reversedMonoidal p)
        (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) : SSet.{u}) ⟶ deltaUnderlying 1 q),
      F ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ f ∧
        S ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying (reversedMonoidal p)
          (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f)).ι ≫
            leftModuleOfFunctor.source (reversedMonoidal q) f ∧
        InfinityCat.IsEquivalence S ∧ ∀ T T', IsActionFunctor (reversedMonoidal p)
          (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) T → IsMonoidalProduct q T' →
            AreNaturallyEquivalent (T ≫ S) (lift (snd _ _ ≫ S) (fst _ _ ≫ F) ≫ T') := by
  obtain ⟨F, S, hF, hS, hE, h⟩ := exists_left_formula hp.reversedMonoidal hq.reversedMonoidal
    (isMonoidalFunctor_reversed hf)
  obtain ⟨e, he⟩ : ∃ e : (deltaUnderlying 1 (reversedMonoidal q) : SSet.{u}) ≅
      (deltaUnderlying 1 q : SSet.{u}), e.hom ≫ (deltaUnderlying 1 q).ι =
        (deltaUnderlying 1 (reversedMonoidal q)).ι ≫ 𝟙 B :=
    exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal q)
      (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  rw [Category.comp_id] at he
  obtain ⟨_, _, -⟩ := id hE
  refine ⟨F ≫ e.hom, S ≫ e.hom, by rw [Category.assoc, he, hF], by rw [Category.assoc, he, hS],
    hE.comp (isEquivalence_of_isIso e.hom), fun T T' hT hT' => ?_⟩
  obtain ⟨e', he', hT''⟩ := hT'.exists_reversedMonoidal
  obtain rfl : e = e' := Iso.ext ((cancel_mono (deltaUnderlying 1 q).ι).1 (he.trans he'.symm))
  have h' := (h T _ hT hT'').comp_right e.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  have key : lift (snd _ _ ≫ S ≫ e.hom) (fst _ _ ≫ F ≫ e.hom) =
      (F ⊗ₘ S) ≫ (β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) := by
    ext1 <;> simp
  rw [key]
  simpa only [Category.assoc] using h'

/-- The formula for the action from the right, for a subcomplex of edges that is equal to the
action of the reverse on itself from the left. -/
theorem exists_right_formula_of_eq {R : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex}
    (hR : R = selfTensored (reversedMonoidal q)) (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying (reversedMonoidal p)
        (pullback.fst f (R.ι ≫ arrowEnd B 1)) : SSet.{u}) ⟶ deltaUnderlying 1 q),
      F ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ f ∧
        S ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying (reversedMonoidal p)
          (pullback.fst f (R.ι ≫ arrowEnd B 1))).ι ≫ pullback.snd _ _ ≫ R.ι ≫ arrowEnd B 0 ∧
        InfinityCat.IsEquivalence S ∧ ∀ T T', IsActionFunctor (reversedMonoidal p)
          (pullback.fst f (R.ι ≫ arrowEnd B 1)) T → IsMonoidalProduct q T' →
            AreNaturallyEquivalent (T ≫ S) (lift (snd _ _ ≫ S) (fst _ _ ≫ F) ≫ T') := by
  subst hR
  exact exists_reversed_formula hp hq hf

/-- **From the right the action is `(a, b) ↦ b ⊗ f a`.** -/
theorem exists_right_formula (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying (reversedMonoidal p)
        (rightModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q),
      F ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ f ∧
        S ≫ (deltaUnderlying 1 q).ι =
          (tensoredUnderlying (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f)).ι ≫
            rightModuleOfFunctor.source q f ∧
        InfinityCat.IsEquivalence S ∧
        ∀ T T', IsActionFunctor (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) T →
          IsMonoidalProduct q T' →
            AreNaturallyEquivalent (T ≫ S) (lift (snd _ _ ≫ S) (fst _ _ ≫ F) ≫ T') :=
  exists_right_formula_of_eq (rightSelfTensored_eq_selfTensored q) hp hq hf

end FurtherTheory.ModuleReversal
