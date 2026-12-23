import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Linear

/-!
# Equivalences among strict 2-functors

Composition laws for the strict 2-functors that are equivalences, and their invariance under
transformations whose components are equivalences.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

/-- The middle functor of three is an equivalence if the composites of neighbours are. -/
theorem isEquivalence_middle {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) [(F ⋙ G).IsEquivalence]
    [(G ⋙ H).IsEquivalence] : G.IsEquivalence := by
  let M := H ⋙ (G ⋙ H).inv
  let N := (F ⋙ G).inv ⋙ F
  have i : G ⋙ M ≅ 𝟭 B := (G ⋙ H).asEquivalence.unitIso.symm
  have j : N ⋙ G ≅ 𝟭 C := (F ⋙ G).asEquivalence.counitIso
  have e : N ≅ M := (Functor.rightUnitor N).symm ≪≫ Functor.isoWhiskerLeft N i.symm ≪≫
    (Functor.associator N G M).symm ≪≫ Functor.isoWhiskerRight j M ≪≫ Functor.leftUnitor M
  exact (CategoryTheory.Equivalence.mk G M i.symm
    (Functor.isoWhiskerRight e.symm G ≪≫ j)).isEquivalence_functor

/-- If a composite and its second factor are equivalences then so is the first factor. -/
theorem isEquivalence_of_comp_right {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (hg : Bicategory.IsEquivalence g) (h : Bicategory.IsEquivalence (f ≫ g)) :
    Bicategory.IsEquivalence f := by
  obtain ⟨g', hg', ⟨η⟩, -⟩ := hg.exists_inverse
  exact .of_iso (α_ f g g' ≪≫ whiskerLeftIso f η.symm ≪≫ ρ_ f) (h.comp hg')

variable {k : Type w} [Field k] {A B C D : LinearTwoCat.{w, u} k} {F : A → B} {G : B → C}
  {H : C → D}

theorem isEquivalence_iff {Φ : LinearTwoFun A B F} : Φ.IsEquivalence ↔
    (∀ a b, (Φ.map a b).IsEquivalence) ∧
      ∀ b : B, ∃ (a : A) (e : F a ⟶ b), Bicategory.IsEquivalence e := by
  refine and_congr_right fun _ => forall_congr' fun b => exists_congr fun a => ⟨fun ⟨e⟩ => ?_,
    fun ⟨e, he⟩ => ?_⟩
  · exact ⟨e.hom, (isEquivalence_iff_exists_equivalence _).2 ⟨e, ⟨Iso.refl _⟩⟩⟩
  · obtain ⟨e, -⟩ := (isEquivalence_iff_exists_equivalence _).1 he
    exact ⟨e⟩

/-- Strict 2-functors that are equivalences on 1-morphisms reflect equivalences. -/
theorem isEquivalence_of_map (Φ : LinearTwoFun A B F)
    (hΦ : ∀ a b, (Φ.map a b).IsEquivalence) {a b : A} {f : a ⟶ b}
    (h : Bicategory.IsEquivalence ((Φ.map a b).obj f)) : Bicategory.IsEquivalence f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  have := hΦ
  let i := (Φ.map b a).objObjPreimageIso g
  exact ⟨(Φ.map b a).objPreimage g,
    ⟨(Φ.map a a).preimageIso (eqToIso (Φ.map_id a) ≪≫ η ≪≫ whiskerLeftIso _ i.symm ≪≫
      eqToIso (Φ.map_comp _ _).symm)⟩,
    ⟨(Φ.map b b).preimageIso (eqToIso (Φ.map_comp _ _) ≪≫ whiskerRightIso i _ ≪≫ ε ≪≫
      eqToIso (Φ.map_id b).symm)⟩⟩

/-- Strict 2-functors that are equivalences on 1-morphisms reflect equivalence of objects. -/
theorem exists_isEquivalence_of_map (Φ : LinearTwoFun A B F)
    (hΦ : ∀ a b, (Φ.map a b).IsEquivalence) {a b : A} {f : F a ⟶ F b}
    (h : Bicategory.IsEquivalence f) : ∃ g : a ⟶ b, Bicategory.IsEquivalence g :=
  have := hΦ a b
  ⟨(Φ.map a b).objPreimage f,
    isEquivalence_of_map Φ hΦ (.of_iso ((Φ.map a b).objObjPreimageIso f).symm h)⟩

theorem isEquivalence_id (B : LinearTwoCat.{w, u} k) : (LinearTwoFun.id B).IsEquivalence :=
  ⟨fun x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence,
    fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩⟩

theorem isEquivalence_comp {Φ : LinearTwoFun A B F} {Ψ : LinearTwoFun B C G} (h : Φ.IsEquivalence)
    (h' : Ψ.IsEquivalence) : (Φ.comp Ψ).IsEquivalence := by
  rw [isEquivalence_iff] at h h' ⊢
  refine ⟨fun a b => ?_, fun c => ?_⟩
  · have := h.1 a b
    have := h'.1 (F a) (F b)
    exact inferInstanceAs (Φ.map a b ⋙ Ψ.map (F a) (F b)).IsEquivalence
  · obtain ⟨b, e, he⟩ := h'.2 c
    obtain ⟨a, f, hf⟩ := h.2 b
    exact ⟨a, (Ψ.map _ _).obj f ≫ e, (isEquivalence_map Ψ hf).comp he⟩

theorem isEquivalence_of_comp {Φ : LinearTwoFun A B F} {Ψ : LinearTwoFun B C G}
    (h : (Φ.comp Ψ).IsEquivalence) (h' : Ψ.IsEquivalence) : Φ.IsEquivalence := by
  rw [isEquivalence_iff] at h h' ⊢
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · have := h'.1 (F a) (F b)
    have : (Φ.map a b ⋙ Ψ.map (F a) (F b)).IsEquivalence := h.1 a b
    exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (Ψ.map (F a) (F b))
  · obtain ⟨a, e, he⟩ := h.2 (G b)
    exact ⟨a, exists_isEquivalence_of_map Ψ h'.1 he⟩

/-- The first of three strict 2-functors is an equivalence if the composites of neighbours are. -/
theorem isEquivalence_first {Φ : LinearTwoFun A B F} {Ψ : LinearTwoFun B C G}
    {Θ : LinearTwoFun C D H} (h : (Φ.comp Ψ).IsEquivalence) (h' : (Ψ.comp Θ).IsEquivalence) :
    Φ.IsEquivalence := by
  rw [isEquivalence_iff] at h h' ⊢
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · have : (Φ.map a b ⋙ Ψ.map (F a) (F b)).IsEquivalence := h.1 a b
    have : (Ψ.map (F a) (F b) ⋙ Θ.map _ _).IsEquivalence := h'.1 (F a) (F b)
    have := isEquivalence_middle (Φ.map a b) (Ψ.map (F a) (F b)) (Θ.map _ _)
    exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (Ψ.map (F a) (F b))
  · obtain ⟨a, e, he⟩ := h.2 (G b)
    exact ⟨a, exists_isEquivalence_of_map (Ψ.comp Θ) h'.1 (isEquivalence_map Θ he)⟩

/-- Strict 2-functors that are joined by equivalences are equivalences together. -/
theorem isEquivalence_of_transformation {F' : A → B} {Φ : LinearTwoFun A B F}
    {Ψ : LinearTwoFun A B F'} (e : ∀ a, F a ⟶ F' a) (he : ∀ a, Bicategory.IsEquivalence (e a))
    (n : ∀ a b, Φ.map a b ⋙ postcomp _ (e b) ≅ Ψ.map a b ⋙ precomp _ (e a)) :
    Φ.IsEquivalence ↔ Ψ.IsEquivalence := by
  rw [isEquivalence_iff, isEquivalence_iff]
  refine and_congr (forall₂_congr fun a b => ?_) (forall_congr' fun b => exists_congr fun a => ?_)
  · have h₁ := isEquivalence_postcomp (he b) (F a)
    have h₂ := isEquivalence_precomp (he a) (F' b)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := CategoryTheory.Functor.isEquivalence_of_iso (n a b)
      exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (precomp (F' b) (e a))
    · have := CategoryTheory.Functor.isEquivalence_of_iso (n a b).symm
      exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (postcomp (F a) (e b))
  · obtain ⟨e', he', -⟩ := (he a).exists_inverse
    exact ⟨fun ⟨f, hf⟩ => ⟨e' ≫ f, he'.comp hf⟩, fun ⟨f, hf⟩ => ⟨e a ≫ f, (he a).comp hf⟩⟩

end FurtherProofs.CoherentSections
