import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.Bicategory.Presemisimple.Simple
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# Finite semisimple 2-categories are presemisimple

An object of a finite semisimple 2-category with simple identity 1-morphism is simple, and over
an algebraically closed field a simple object has a simple identity, being one of the summands
that split its identity. So every object is a direct sum of finitely many simple objects.

## Main results

* `HigherFusion.Suspension.presemisimple`: a finite semisimple 2-category is presemisimple
  (Douglas–Reutter, Proposition 1.4.5).
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace HigherFusion.Suspension

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

variable (k) in
include k in
/-- The inclusion of a summand is fully faithful. -/
theorem isFullyFaithful_ι {X : B} (D : SimpleSummands X) (i : Fin D.n) :
    IsFullyFaithful (D.ι i) := by
  intro a
  have := precomp_additive k X (D.ι i)
  let R : Retract (𝟙 (D.obj i)) (D.ι i ≫ D.ρ i) := Retract.ofIso (D.unit i).symm
  have hid : D.ι i ◁ ((D.retract i).r ≫ (D.retract i).i) = 𝟙 (D.ι i ≫ 𝟙 X) := by
    let G := precomp X (D.ι i)
    have h1 : G.map (∑ j, D.ptIso.inv ≫ D.bicone.π j ≫ D.bicone.ι j ≫ D.ptIso.hom) =
        G.map (D.ptIso.inv ≫ D.bicone.π i ≫ D.bicone.ι i ≫ D.ptIso.hom) := by
      rw [G.map_sum]
      refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
      have hz : IsZero (G.obj (D.ρ j ≫ D.ι j)) :=
        (isZero_comp_left k (D.orth i j hj.symm) (D.ι j)).of_iso (α_ _ _ _).symm
      rw [G.map_comp, G.map_comp, hz.eq_zero_of_tgt (G.map (D.bicone.π j)), zero_comp,
        comp_zero]
    rw [← Preadditive.comp_sum] at h1
    simp only [← Category.assoc (D.bicone.π _), ← Preadditive.sum_comp,
      IsBilimit.total D.isBilimit, Category.id_comp, Iso.inv_hom_id, G.map_id] at h1
    simp only [G, SimpleSummands.retract, Category.assoc] at h1 ⊢
    exact h1.symm
  refine ⟨⟨fun {g g'} θ => ?_⟩, ⟨fun {g g' t t'} h => eq_of_whiskerRight_retract R h⟩⟩
  change g ≫ D.ι i ⟶ g' ≫ D.ι i at θ
  let e (g : a ⟶ D.obj i) : g ≅ (g ≫ D.ι i) ≫ D.ρ i :=
    (ρ_ g).symm ≪≫ whiskerLeftIso g (D.unit i).symm ≪≫ (α_ g _ _).symm
  let t : g ⟶ g' := (e g).hom ≫ θ ▷ D.ρ i ≫ (e g').inv
  refine ⟨t, ?_⟩
  change t ▷ D.ι i = θ
  have hnat : (e g).hom ≫ (t ▷ D.ι i) ▷ D.ρ i = t ≫ (e g').hom := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  have hρ : (t ▷ D.ι i) ▷ D.ρ i = θ ▷ D.ρ i := by
    rw [← cancel_epi (e g).hom, hnat]
    simp [t]
  have hP : (t ▷ D.ι i) ▷ (D.ρ i ≫ D.ι i) = θ ▷ (D.ρ i ≫ D.ι i) := by
    rw [whiskerRight_comp, whiskerRight_comp, hρ]
  have key : ∀ s : g ≫ D.ι i ⟶ g' ≫ D.ι i, s = (ρ_ _).inv ≫ (g ≫ D.ι i) ◁ (D.retract i).r ≫
      s ▷ (D.ρ i ≫ D.ι i) ≫ (g' ≫ D.ι i) ◁ (D.retract i).i ≫ (ρ_ _).hom := fun s => by
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc]
    rw [comp_whiskerLeft g' (D.ι i), hid]
    simp
  rw [key (t ▷ D.ι i), key θ, hP]

variable (hB : IsFiniteSemisimpleTwoCategory B k)
include hB

/-- An object with simple identity 1-morphism is simple. -/
theorem isSimple_of_simple_id {c : B} [Simple (𝟙 c)] : IsSimple c := by
  have := hB.hasFiniteDirectSums
  rw [isSimple_iff_isEquivalence]
  refine ⟨fun h => Simple.not_isZero (𝟙 c) (h.isZero _), fun A f hf => ?_⟩
  by_cases hA : IsZeroObject A
  · exact Or.inl hA
  right
  obtain ⟨g, ⟨adj⟩⟩ := (hB.hasAdjoints f).1
  have := (hf A).1
  have := (hf A).2
  obtain ⟨ν, hν⟩ := (postcomp A f).map_surjective
    ((α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom ≫ (λ_ f).inv : (f ≫ g) ≫ f ⟶ 𝟙 A ≫ f)
  change ν ▷ f = _ at hν
  have h₁ : adj.unit ≫ ν = 𝟙 _ := (postcomp A f).map_injective (by
    change (adj.unit ≫ ν) ▷ f = 𝟙 (𝟙 A) ▷ f
    rw [comp_whiskerRight, hν]
    calc _ = leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom ≫ (λ_ f).inv := by bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory)
  have h₂ : ν ≫ adj.unit = 𝟙 _ := by
    calc ν ≫ adj.unit = 𝟙 _ ⊗≫ (ν ▷ 𝟙 A ≫ 𝟙 A ◁ adj.unit) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((f ≫ g) ◁ adj.unit) ⊗≫ (ν ▷ f) ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by rw [hν]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  have : IsIso adj.unit := ⟨ν, h₁, h₂⟩
  have hf0 : ¬IsZero f := fun h => hA <|
    (IsLocallyAdditive.isZeroObject_iff_isZero_id A).2 <|
      have := postcomp_additive k A f
      (IsZero.iff_id_eq_zero _).2 <| (postcomp A f).map_injective <|
        (h.of_iso (λ_ f)).eq_of_src _ _
  have hε := counit_ne_zero (k := k) adj hf0
  have := (hB.isFiniteSemisimple c c).1
  obtain ⟨s, hs⟩ := exists_section_of_simple hε
  have hiso : IsIso (f ◁ adj.counit) := by
    have h := adj.left_triangle
    simp only [leftZigzag, bicategoricalComp] at h
    have : IsIso (adj.unit ▷ f) := inferInstance
    have hf' : f ◁ adj.counit =
        (α_ f g f).inv ≫ inv (adj.unit ▷ f) ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
      rw [← h]
      simp
    rw [hf']
    infer_instance
  have hes : adj.counit ≫ s = 𝟙 (g ≫ f) := eq_of_whiskerLeft_eq_of_section s adj.counit hs (by
    rw [Bicategory.whiskerLeft_id, ← cancel_mono (f ◁ adj.counit), Category.id_comp,
      ← Bicategory.whiskerLeft_comp, Category.assoc, hs, Category.comp_id])
  exact ⟨g, ⟨asIso adj.unit⟩, ⟨⟨adj.counit, s, hes, hs⟩⟩⟩

variable [IsAlgClosed k]

/-- **A finite semisimple 2-category is presemisimple.** -/
theorem presemisimple : Presemisimple k B := by
  have := hB.hasFiniteDirectSums
  have hls : IsLocallySemisimple B :=
    { isSemisimpleCategory := fun a b => (hB.isFiniteSemisimple a b).1 }
  refine Presemisimple.mk_of_isLocallySemisimple hls
    (fun f => let ⟨_, ⟨A⟩⟩ := (hB.hasAdjoints f).1; IsLeftAdjoint.mk A)
    (fun f => let ⟨_, ⟨A⟩⟩ := (hB.hasAdjoints f).2; IsRightAdjoint.mk A) (fun X => ?_)
    fun {X} hX => ?_
  · obtain ⟨D⟩ := exists_simpleSummands hB X
    exact ⟨D.n, D.obj, fun i => haveI := D.simple i; isSimple_of_simple_id hB, D.ι, D.ρ,
      fun i => ⟨D.unit i⟩, D.orth, D.bicone, ⟨D.isBilimit⟩, ⟨D.ptIso⟩⟩
  · obtain ⟨D⟩ := exists_simpleSummands hB X
    obtain ⟨i⟩ : Nonempty (Fin D.n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hX.not_isZero_id ((isZero_pt_of_isBilimit_of_isEmpty D.isBilimit).of_iso D.ptIso.symm)
    have := D.simple i
    rcases ((isSimple_iff_isEquivalence X).1 hX).2 _ (D.ι i) (isFullyFaithful_ι k D i) with
      h | h
    · exact absurd (h.isZero _) (Simple.not_isZero (𝟙 (D.obj i)))
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
    let E : Bicategory.Equivalence (D.obj i) X := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
    have := (E.postcompEquivalence (D.obj i)).isEquivalence_functor
    let E' : Bicategory.Equivalence X (D.obj i) :=
      Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
    have := (E'.precompEquivalence X).isEquivalence_functor
    have h1 := simple_obj (E.postcompEquivalence (D.obj i)).functor (𝟙 (D.obj i))
    have : Simple (D.ι i) := @Simple.of_iso _ _ _ _ _ h1 (λ_ (D.ι i)).symm
    exact @Simple.of_iso _ _ _ _ _ (simple_obj (E'.precompEquivalence X).functor (D.ι i)) ε.symm

end HigherFusion.Suspension
