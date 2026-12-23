import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.Bicategory.DirectSum.Family
import Canon.Lemmas.HigherFusion.FusionTwo.SuperWords
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext

/-!
# Witt equivalences are indecomposable

Let `x` be a morphism of a linear Gray category with a central functor from `E`.  If `x` is a Witt
equivalence, only scalars commute with all endomorphisms of `x`.  So a direct sum of two nonzero
objects with nothing in between is none, although the endomorphisms of the units may be
nondegenerate.

## Main results

* `HigherFusion.CentralCat.IsWittEquivalence.exists_eq_smul`: the central endomorphisms of the
  identity of a Witt equivalence are scalars.
* `HigherFusion.CentralCat.exists_isMultifusion_not_isWittEquivalence`: a nonzero morphism with
  multifusion endomorphisms between objects with nondegenerate units that is no Witt equivalence.
-/

universe w v v₁ u u₁

open CategoryTheory Limits TensorCat

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B]
  {x a b : B} {p : x ⟶ a} {i : a ⟶ x} {p' : x ⟶ b} {i' : b ⟶ x}

/-- Endomorphisms of the identity that factor through objects `a` and `b` without nonzero
1-morphisms from `a` to `b` annihilate each other around every 1-morphism. -/
theorem whisker_comp_eq_zero (q : 𝟙 x ⟶ p ≫ i) (r : p ≫ i ⟶ 𝟙 x) (q' : 𝟙 x ⟶ p' ≫ i')
    (r' : p' ≫ i' ⟶ 𝟙 x) (h : ∀ f : a ⟶ b, IsZero f) (f : x ⟶ x) :
    ((q ≫ r) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ (q' ≫ r') = 0 := by
  have hz : IsZero (((p ≫ i) ≫ f) ≫ p' ≫ i') :=
    (isZero_comp_of_right p (isZero_comp_of_left (h (i ≫ f ≫ p')) i')).of_iso
      ((α_ _ _ _) ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso p
        (whiskerLeftIso i (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm))
  let s : (p ≫ i) ≫ f ⟶ f := r ▷ f ≫ (λ_ f).hom
  have e : s ≫ (ρ_ f).inv ≫ f ◁ q' = 0 := by
    rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← whisker_exchange,
      hz.eq_of_tgt (((p ≫ i) ≫ f) ◁ q') 0, zero_comp, comp_zero]
  calc ((q ≫ r) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ (q' ≫ r')
      = q ▷ f ≫ (s ≫ (ρ_ f).inv ≫ f ◁ q') ≫ f ◁ r' := by simp [s]
    _ = 0 := by rw [e, zero_comp, comp_zero]

/-- The projection of the identity to a summand commutes with all 1-morphisms when there are only
zero 1-morphisms between the summands. -/
theorem whiskerRight_eq_whiskerLeft (q : 𝟙 x ⟶ p ≫ i) (r : p ≫ i ⟶ 𝟙 x) (q' : 𝟙 x ⟶ p' ≫ i')
    (r' : p' ≫ i' ⟶ 𝟙 x) (h : ∀ f : a ⟶ b, IsZero f) (h' : ∀ f : b ⟶ a, IsZero f)
    (hs : q ≫ r + q' ≫ r' = 𝟙 (𝟙 x)) (f : x ⟶ x) :
    (q ≫ r) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ (q ≫ r) := by
  have e₁ := whisker_comp_eq_zero q r q' r' h f
  have e₂ := whisker_comp_eq_zero q' r' q r h' f
  have e₃ : f ◁ (q ≫ r) + f ◁ (q' ≫ r') = 𝟙 _ := by
    rw [← IsLocallyAdditive.whiskerLeft_add, hs, whiskerLeft_id]
  have e₄ : (q ≫ r) ▷ f + (q' ≫ r') ▷ f = 𝟙 _ := by
    rw [← IsLocallyAdditive.add_whiskerRight, hs, id_whiskerRight]
  calc (q ≫ r) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv
      = ((q ≫ r) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) ≫ (f ◁ (q ≫ r) + f ◁ (q' ≫ r')) := by
        rw [e₃, Category.comp_id]
    _ = ((q ≫ r) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ (q ≫ r) := by
        rw [Preadditive.comp_add, e₁, add_zero]
    _ = (((q ≫ r) ▷ f + (q' ≫ r') ▷ f) ≫ (λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ (q ≫ r) := by
        rw [Preadditive.add_comp, Preadditive.add_comp, e₂, add_zero]
    _ = _ := by rw [e₄, Category.id_comp]

end CategoryTheory.Bicategory

namespace HigherFusion.CentralCat

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E} {i j : ι}
  {x : X.toGrayCat.hom i j}

section

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The endomorphisms of the identity of a Witt equivalence `x` that commute with all endomorphisms
of `x` are scalars. -/
theorem IsWittEquivalence.exists_eq_smul (h : X.IsWittEquivalence x)
    (hE : ∀ g : 𝟙_ E ⟶ 𝟙_ E, ∃ c : k, g = c • 𝟙 _) (θ : 𝟙_ (x ⟶ x) ⟶ 𝟙_ (x ⟶ x))
    (hθ : ∀ f : x ⟶ x, θ ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ θ) :
    ∃ c : k, θ = c • 𝟙 _ := by
  let L := X.toGrayCat.centralLeft x
  let T := X.central.fn j ⋙ L
  let θ' : 𝟙_ (DrinfeldCenter (x ⟶ x)) ⟶ 𝟙_ _ := DrinfeldCenter.homMk θ hθ
  have hT : T.Full := h.isWittEquivalenceOver.fullyFaithful.1
  obtain ⟨h₁, h₂⟩ := h.isNondegenerateOver_right.linear
  obtain ⟨h₃, h₄⟩ := h.isWittEquivalenceOver.linear_left
  obtain ⟨c, hc⟩ := hE (T.preimage (η T ≫ θ' ≫ ε T))
  refine ⟨c, ?_⟩
  have e₁ : T.map (T.preimage (η T ≫ θ' ≫ ε T)) = η T ≫ θ' ≫ ε T := T.map_preimage _
  have e₂ : (T ⋙ DrinfeldCenter.forget (x ⟶ x)).map (c • 𝟙 (𝟙_ E)) = c • 𝟙 _ := by
    have : (T ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive :=
      inferInstanceAs (X.central.fn j ⋙ L ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive
    have : (T ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k :=
      inferInstanceAs ((X.central.fn j ⋙ L ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [hc] at e₁
  have e₃ : (DrinfeldCenter.forget (x ⟶ x)).map (η T ≫ θ' ≫ ε T) = c • 𝟙 _ :=
    (congrArg _ e₁.symm).trans e₂
  have e₄ : θ' = ε T ≫ (η T ≫ θ' ≫ ε T) ≫ η T := by
    rw [Category.assoc, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id,
      Functor.Monoidal.ε_η_assoc]
  have e₅ := congrArg (DrinfeldCenter.forget (x ⟶ x)).map e₄
  rw [Functor.map_comp, Functor.map_comp, e₃, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    ← Functor.map_comp, Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id] at e₅
  exact e₅

end

open FurtherProofs.MultifusionClassification in
/-- Weak equivalences preserve the nondegeneracy of the endomorphisms of the units. -/
theorem isNondegenerateOver_of_isWeakEquivalence (Φ : X ⟶ Y)
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
    (h : IsNondegenerateOver k (X.central.fn i)) : IsNondegenerateOver k (Y.central.fn i) := by
  have he := isEquivalence_endMap hΦ i
  obtain ⟨_, _⟩ := (Φ.functor.fn i i).linear (X.toGrayCat.unit i) (X.toGrayCat.unit i)
  obtain ⟨_, _⟩ := h.fullyFaithful
  have := h.isMultifusion
  let e : X.central.fn i ⋙ Φ.functor.endMap i ≅ Y.central.fn i := Φ.compat.iso i
  refine ⟨IsTensorEquivalent.isMultifusion (C := X.toGrayCat.EndUnit i) ⟨Φ.functor.endMap i,
    inferInstance, ⟨inferInstanceAs (_ ⋙ LinearTwoCat.castEnd _).Additive,
      inferInstanceAs ((_ ⋙ LinearTwoCat.castEnd _).Linear k), inferInstance, inferInstance,
      inferInstance⟩, he⟩, Y.central.linear i, ⟨.of_iso e, .of_iso e⟩, ?_⟩
  ext z
  let j := (Φ.functor.endMap i).objObjPreimageIso z
  refine Iff.trans ⟨fun ⟨a, ⟨f⟩⟩ => ?_, fun ⟨a, ⟨f⟩⟩ => ?_⟩ ((congrFun h.essImage_eq _).to_iff.trans
    ⟨fun hz => (mugerCenter _).prop_of_iso j (mugerCenter_map_of_essSurj _ hz),
      fun hz => mugerCenter_of_map _ ((mugerCenter _).prop_of_iso j.symm hz)⟩)
  · exact ⟨a, ⟨(Φ.functor.endMap i).preimageIso (e.app a ≪≫ f ≪≫ j.symm)⟩⟩
  · exact ⟨a, ⟨e.symm.app a ≪≫ (Φ.functor.endMap i).mapIso f ≪≫ j⟩⟩

open FurtherProofs.MultifusionClassification Bicategory in
/-- **A sum that is no Witt equivalence.**  Complete two labelled copies of the delooping of super
vector spaces.  The direct sum of the two labels has multifusion endomorphisms, and the unit has
nondegenerate ones, but the sum is no Witt equivalence. -/
theorem exists_isMultifusion_not_isWittEquivalence (k : Type 1) [Field k] [IsAlgClosed k]
    [CharZero k] : ∃ (X : CentralCat.{1, 1} k (Fin 1) (SuperVec k).1) (x : X.toGrayCat.hom 0 0),
      IsNondegenerateOver k (X.central.fn 0) ∧ IsMultifusion k (x ⟶ x) ∧ ¬ IsZero (𝟙 x) ∧
        ¬ X.IsWittEquivalence x := by
  let M := ULift.{1} (Multiplicative (ZMod 2))
  let X := Delooping.superCopies k (Fin 1) M
  have hX : IsNondegenerateOver k (X.central.fn 0) :=
    { isMultifusion := (Delooping.isFusion_endUnit_superCopies k _ M 0).toIsMultifusion
      linear := X.central.linear 0
      fullyFaithful := ⟨(Delooping.mugerCenter_eq_superCopies k _ M 0).1,
        (Delooping.mugerCenter_eq_superCopies k _ M 0).2.1⟩
      essImage_eq := (Delooping.mugerCenter_eq_superCopies k _ M 0).2.2 }
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion.{1} k (SuperVec k).1
  let l (t : Fin 2) : X.toGrayCat.hom 0 0 := ⟨⟨Multiplicative.ofAdd t⟩, rfl⟩
  obtain ⟨h₁, h₂⟩ := hη X ⟨fun _ _ => Delooping.Copy.isFiniteSemisimple _ _,
    fun f => Delooping.Copy.hasAdjoints f, Delooping.hasDuals_copies _, 2, l, fun y =>
      ⟨1, fun _ => y.val.down.toAdd, fun _ => 𝟙 y, fun _ => 𝟙 y, fun _ => (λ_ (𝟙 y)).inv,
        fun _ => (λ_ (𝟙 y)).hom, (Fin.sum_univ_one _).trans (λ_ (𝟙 y)).inv_hom_id⟩⟩
  have h := h₂.isFiniteSemisimpleTwoCategory
  have := h.hasFiniteDirectSums
  let Φ := (η.app X).functor.fn 0 0
  let y (t : Fin 2) : (K.obj X).toGrayCat.hom 0 0 := (η.app X).functor.obj 0 0 (l t)
  have hy (s t : Fin 2) (hst : s ≠ t) (f : y s ⟶ y t) : IsZero f := by
    have := h₁.isEquivalence 0 0 (l s) (l t)
    have := (Φ.linear (l s) (l t)).1
    let g : l s ⟶ l t := (Φ.map (l s) (l t)).objPreimage f
    have hg : IsZero g := (Delooping.Copy.isZero_iff g).2 (g.isZero fun e =>
      hst (congrArg (fun m : M => m.down.toAdd) e))
    exact (Functor.map_isZero (Φ.map (l s) (l t)) hg).of_iso
      ((Φ.map (l s) (l t)).objObjPreimageIso f).symm
  have hy' (t : Fin 2) : ¬ IsZero (𝟙 (y t)) := fun hz => by
    have := h₁.isEquivalence 0 0 (l t) (l t)
    exact Delooping.not_isZero_id_copies M (l t)
      (isZero_of_isZero_map Φ ((congrArg IsZero (Φ.map_id (l t))).mpr hz))
  obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (y 0) (y 1)
  have h0 : ¬ IsZero (S.π₁ ≫ S.ι₁) := fun hz => hy' 0 ((isZero_comp_of_right S.ι₁
    (isZero_comp_of_left hz S.π₁)).of_iso ((λ_ _).symm ≪≫ whiskerRightIso S.ιπ₁.symm _ ≪≫
      whiskerLeftIso _ S.ιπ₁.symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm))
  have h1 : ¬ IsZero (S.π₂ ≫ S.ι₂) := fun hz => hy' 1 ((isZero_comp_of_right S.ι₂
    (isZero_comp_of_left hz S.π₂)).of_iso ((λ_ _).symm ≪≫ whiskerRightIso S.ιπ₂.symm _ ≪≫
      whiskerLeftIso _ S.ιπ₂.symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm))
  refine ⟨K.obj X, S.pt, isNondegenerateOver_of_isWeakEquivalence (η.app X) h₁ hX,
    isMultifusion_end (h.isFiniteSemisimple _ _) fun f => h.hasAdjoints f, fun hz => h0
      ((isZero_comp_of_right S.π₁ (isZero_comp_of_right S.ι₁ hz)).of_iso
        (whiskerLeftIso _ (ρ_ _).symm)), fun H => ?_⟩
  let q : 𝟙 S.pt ⟶ S.π₁ ≫ S.ι₁ := S.biconeIso.inv ≫ S.bicone.fst
  let r : S.π₁ ≫ S.ι₁ ⟶ 𝟙 S.pt := S.bicone.inl ≫ S.biconeIso.hom
  let q' : 𝟙 S.pt ⟶ S.π₂ ≫ S.ι₂ := S.biconeIso.inv ≫ S.bicone.snd
  let r' : S.π₂ ≫ S.ι₂ ⟶ 𝟙 S.pt := S.bicone.inr ≫ S.biconeIso.hom
  have hs : q ≫ r + q' ≫ r' = 𝟙 (𝟙 S.pt) := by
    have e : S.biconeIso.inv ≫ (S.bicone.fst ≫ S.bicone.inl + S.bicone.snd ≫ S.bicone.inr) ≫
        S.biconeIso.hom = 𝟙 _ := by
      rw [IsBilimit.binary_total S.isBilimit, Category.id_comp, Iso.inv_hom_id]
    simpa [q, r, q', r'] using e
  obtain ⟨c, hc⟩ := H.exists_eq_smul (fun g => by
    obtain ⟨c, hc⟩ := (SuperVec.isFusion k).unit_end.2 g
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩) (q ≫ r)
    (whiskerRight_eq_whiskerLeft q r q' r' (hy 0 1 (by decide)) (hy 1 0 (by decide)) hs)
  have e₁ : r ≫ q = 𝟙 _ := by simp [r, q]
  have e₂ : r' ≫ q = 0 := by simp [r', q]
  have e₃ : r' ≫ q' = 𝟙 _ := by simp [r', q']
  have e₄ : c • r' = 0 := by
    have : r' ≫ q ≫ r = c • r' := by
      rw [hc]
      exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (c • ·) (Category.comp_id _))
    rw [← this, ← Category.assoc, e₂, zero_comp]
  rcases smul_eq_zero.1 e₄ with rfl | hr
  · have : r = r ≫ q ≫ r := by rw [← Category.assoc, e₁, Category.id_comp]
    refine h0 ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e₁, this, hc]
    simp
  · exact h1 ((IsZero.iff_id_eq_zero _).2 (by rw [← e₃, hr, zero_comp]))

end HigherFusion.CentralCat
