/-
The functor from a braided category to the central endomorphisms is monoidal.
-/
import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dual

/-!
# Central functors are monoidal

A central functor from a braided category `E` to a linear Gray category is a functor from `E` to the
central endomorphisms. It is monoidal: the half-braidings are compatible with tensor products, and
therefore also with the unit.

* `FurtherProofs.MultifusionClassification.CentralFunctor.liftMonoidal`: the monoidal structure.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- An isomorphism of monoidal functors that respects the tensor product respects the unit. -/
theorem ε_comp_app_of_tensor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (h : F ≅ G)
    (hμ : μ F (𝟙_ C) (𝟙_ C) ≫ h.hom.app (𝟙_ C ⊗ 𝟙_ C) =
      (h.hom.app (𝟙_ C) ⊗ₘ h.hom.app (𝟙_ C)) ≫ μ G (𝟙_ C) (𝟙_ C)) :
    ε F ≫ h.hom.app (𝟙_ C) = ε G := by
  have h₁ := congrArg (· ≫ h.hom.app (𝟙_ C ⊗ 𝟙_ C)) (left_unitality_inv F (𝟙_ C))
  have h₂ := left_unitality_inv G (𝟙_ C)
  simp only [Category.assoc, hμ, NatTrans.naturality, ← h₂, MonoidalCategory.tensorHom_def] at h₁
  have h₃ : (ε F ≫ h.hom.app (𝟙_ C)) ▷ F.obj (𝟙_ C) = ε G ▷ F.obj (𝟙_ C) := by
    rw [← cancel_epi (λ_ (F.obj (𝟙_ C))).inv, ← cancel_mono (G.obj (𝟙_ C) ◁ h.hom.app (𝟙_ C)),
      ← cancel_mono (μ G (𝟙_ C) (𝟙_ C))]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc] at h₁
    simpa only [comp_whiskerRight, Category.assoc] using h₁
  have h₄ := congrArg (· ≫ G.obj (𝟙_ C) ◁ η F) h₃
  simp only [← whisker_exchange] at h₄
  exact (whiskerRight_iff _ _).1 ((cancel_epi _).1 h₄)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {E : Type u₁}
  [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  (J : D.CentralFunctor E)

namespace CentralFunctor

/-- The half-braiding of the unit is trivial. -/
theorem comm_ε {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (ε (J.fn i)) ≫ (J.halfBraiding (𝟙_ E) x).hom =
      eqToHom (CentralEnd.actRight_id x) ≫ (D.actLeft x).map (ε (J.fn j)) := by
  let h : J.fn i ⋙ D.actRight x ≅ J.fn j ⋙ D.actLeft x :=
    NatIso.ofComponents (fun e => J.halfBraiding e x) fun f => J.natural_hom f x
  have h' := ε_comp_app_of_tensor h ?_
  · simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at h'
    have e : ε (D.actRight x) = eqToHom (actRight_obj_id x).symm := rfl
    have e' : ε (D.actLeft x) = eqToHom (actLeft_obj_id x).symm := rfl
    rw [e, e'] at h'
    refine (cancel_epi (eqToHom (actRight_obj_id x).symm)).1 (h'.trans ?_)
    rw [eqToHom_trans_assoc]
  · simp only [Functor.LaxMonoidal.comp_μ, Category.assoc]
    refine (congrArg (μ (D.actRight x) _ _ ≫ ·) (J.monoidal (𝟙_ E) (𝟙_ E) x)).trans ?_
    have e : μ (D.actRight x) ((J.fn i).obj (𝟙_ E)) ((J.fn i).obj (𝟙_ E)) =
      eqToHom (D.actRight_comp x _ _).symm := rfl
    have e' : μ (D.actLeft x) ((J.fn j).obj (𝟙_ E)) ((J.fn j).obj (𝟙_ E)) =
      eqToHom (D.actLeft_comp x _ _).symm := rfl
    rw [e, e', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Category.assoc _ _ _).symm

/-- The functor to central endomorphisms is monoidal. -/
instance liftMonoidal : J.lift.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := CentralEnd.isoMk (fun i => Functor.Monoidal.εIso (J.fn i)) fun x => comm_ε J x
      μIso e e' := CentralEnd.isoMk (fun i => Functor.Monoidal.μIso (J.fn i) e e') fun {i j} x =>
        have h {p q r s t t' : x ⟶ x} (a : p ⟶ q) (b : q ⟶ r) (c : r ⟶ s) (d : s ⟶ t)
          (m : t ⟶ t') : a ≫ b ≫ c ≫ d ≫ m = (a ≫ b ≫ c ≫ d) ≫ m := by simp
        (J.monoidal e e' x).trans (h _ _ _ _ _)
      μIso_hom_natural_left f e := CentralEnd.hom_ext fun i => μ_natural_left (J.fn i) f e
      μIso_hom_natural_right e f := CentralEnd.hom_ext fun i => μ_natural_right (J.fn i) e f
      associativity e e' e'' := CentralEnd.hom_ext fun i => associativity (J.fn i) e e' e''
      left_unitality e := CentralEnd.hom_ext fun i => left_unitality (J.fn i) e
      right_unitality e := CentralEnd.hom_ext fun i => right_unitality (J.fn i) e }

end CentralFunctor

end FurtherProofs.MultifusionClassification
