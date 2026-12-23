/-
Linear bicategories in which every object is a sum of members of a simple family.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ShapeLift

/-!
# Simple families and graded 2-vector spaces

If every object of a linear bicategory with direct sums is a sum of members of a simple family,
indexed by a set `G`, then the bicategory is equivalent to the one of `G`-graded 2-vector spaces.

## Main results

* `HigherFusion.exists_legs_of_hasFiniteDirectSums`: every finite sum of members exists.
* `HigherFusion.Chart.isLinearBiequivalence_shapeFunctor`: the functor of charts is an equivalence
  of linear 2-categories.
* `HigherFusion.areLinearlyBiequivalent_of_isSimpleFamily`: the equivalence.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits Bicategory

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {X : G → D}

/-- The sum of a member and an object with legs has one leg more. -/
theorem Legs.nonempty_option {ι : Type} [Fintype ι] {deg : Option ι → G} {a : D}
    (L : Legs X (⟨ι, fun x => deg (some x)⟩ : GradedTwoVect k G) a)
    (S : BinaryDirectSum (X (deg none)) a) :
    Nonempty (Legs X (⟨Option ι, deg⟩ : GradedTwoVect k G) S.pt) := by
  obtain ⟨p, i, hpi⟩ := L.total
  refine ⟨{
    leg := fun | none => S.ι₁ | some x => L.leg x ≫ S.ι₂
    proj := fun | none => S.π₁ | some x => S.π₂ ≫ L.proj x
    unit := fun
      | none => ⟨S.ιπ₁⟩
      | some x => ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso S.ιπ₂ _ ≪≫ λ_ _) ≪≫ (L.unit x).some⟩
    orth := fun
      | none, none, h => absurd rfl h
      | none, some y, _ => (isZero_comp_left k S.isZero_ι₁_π₂ (L.proj y)).of_iso (α_ _ _ _).symm
      | some x, none, _ => (isZero_comp_right k (L.leg x) S.isZero_ι₂_π₁).of_iso (α_ _ _ _)
      | some x, some y, h => (L.orth x y fun e => h (congrArg some e)).of_iso
          (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso S.ιπ₂ _ ≪≫ λ_ _))
    total := ⟨fun
      | none => S.biconeIso.inv ≫ S.bicone.fst
      | some x => S.biconeIso.inv ≫ S.bicone.snd ≫
          S.π₂ ◁ ((λ_ S.ι₂).inv ≫ p x ▷ S.ι₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv, fun
      | none => S.bicone.inl ≫ S.biconeIso.hom
      | some x => (α_ _ _ _).hom ≫
          S.π₂ ◁ ((α_ _ _ _).inv ≫ i x ▷ S.ι₂ ≫ (λ_ S.ι₂).hom) ≫ S.bicone.inr ≫ S.biconeIso.hom,
      ?_⟩ }⟩
  have hx : ∀ x, (S.biconeIso.inv ≫ S.bicone.snd ≫
      S.π₂ ◁ ((λ_ S.ι₂).inv ≫ p x ▷ S.ι₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
      (α_ _ _ _).hom ≫ S.π₂ ◁ ((α_ _ _ _).inv ≫ i x ▷ S.ι₂ ≫ (λ_ S.ι₂).hom) ≫ S.bicone.inr ≫
        S.biconeIso.hom =
      (S.biconeIso.inv ≫ S.bicone.snd ≫ S.π₂ ◁ (λ_ S.ι₂).inv) ≫ S.π₂ ◁ (p x ≫ i x) ▷ S.ι₂ ≫
        S.π₂ ◁ (λ_ S.ι₂).hom ≫ S.bicone.inr ≫ S.biconeIso.hom := fun x => by simp
  change ∑ x : Option ι, _ = _
  rw [Fintype.sum_option]
  dsimp only
  rw [Finset.sum_congr rfl fun x _ => hx x]
  simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_finsetSum k,
    ← finsetSum_whiskerRight k]
  have ht := congrArg (fun t => S.biconeIso.inv ≫ t ≫ S.biconeIso.hom)
    (IsBilimit.binary_total S.isBilimit)
  simpa [show ∑ x, p x ≫ i x = 𝟙 (𝟙 a) from hpi] using ht

omit [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] in
/-- Legs over a shape are legs over each with the same summands. -/
theorem Legs.nonempty_of_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {deg : κ → G}
    {a : D} (L : Legs X (⟨ι, fun x => deg (e x)⟩ : GradedTwoVect k G) a) :
    Nonempty (Legs X (⟨κ, deg⟩ : GradedTwoVect k G) a) := by
  obtain ⟨p, i, hpi⟩ := L.total
  let l : ∀ y, X (deg y) ⟶ a := e.piCongrLeft (fun y => X (deg y) ⟶ a) L.leg
  let r : ∀ y, a ⟶ X (deg y) := e.piCongrLeft (fun y => a ⟶ X (deg y)) L.proj
  have hl : ∀ x, l (e x) = L.leg x := e.piCongrLeft_apply_apply _ _
  have hr : ∀ x, r (e x) = L.proj x := e.piCongrLeft_apply_apply _ _
  have key : ∀ y, ∃ (P : 𝟙 a ⟶ r y ≫ l y) (I : r y ≫ l y ⟶ 𝟙 a),
      P ≫ I = p (e.symm y) ≫ i (e.symm y) := fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hl, hr, e.symm_apply_apply]
    exact ⟨p x, i x, rfl⟩
  choose P I hPI using key
  refine ⟨⟨l, r, fun y => ?_, fun y z h => ?_, P, I, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    dsimp only
    rw [hl, hr]
    exact L.unit x
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [hl, hr]
    exact L.orth x w fun h' => h (congrArg e h')
  · change ∑ y : κ, _ = _
    rw [Finset.sum_congr rfl fun y _ => hPI y]
    exact (Equiv.sum_comp e.symm fun x => p x ≫ i x).trans hpi

/-- In a linear bicategory with direct sums every finite sum of members exists. -/
theorem exists_legs_of_hasFiniteDirectSums [HasFiniteDirectSums D] (A : GradedTwoVect k G) :
    ∃ a : D, Nonempty (Legs X A a) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ deg : ι → G, ∃ a : D,
    Nonempty (Legs X (⟨ι, deg⟩ : GradedTwoVect k G) a)) (fun α β _ e ih deg => ?_) (fun deg => ?_)
    (fun ι _ ih deg => ?_) A.ι A.deg
  · let := Fintype.ofEquiv β e.symm
    obtain ⟨a, ⟨L⟩⟩ := ih fun x => deg (e x)
    exact ⟨a, L.nonempty_of_equiv e⟩
  · obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := D)
    exact ⟨Z, ⟨nofun, nofun, nofun, nofun, nofun, nofun, hZ.eq_of_src _ _⟩⟩
  · obtain ⟨a, ⟨L⟩⟩ := ih fun x => deg (some x)
    obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (X (deg none)) a
    exact ⟨S.pt, L.nonempty_option S⟩

namespace Chart

variable [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] (hX : IsSimpleFamily k X)

section Cell

variable {A B : Chart k X} (p q : A ⟶ B)

/-- The 2-morphism of a sum of natural transformations is the sum of theirs. -/
theorem Cell.ofShape_add (ξ ξ' : p.shape ⟶ q.shape) :
    Cell.hom (Cell.ofShape hX p q (ξ + ξ')) =
      Cell.hom (Cell.ofShape hX p q ξ) + Cell.hom (Cell.ofShape hX p q ξ') :=
  congrArg Cell.hom <| Cell.ext_shape (η := Cell.ofShape hX p q (ξ + ξ')) (θ :=
    ⟨Cell.hom (Cell.ofShape hX p q ξ) + Cell.hom (Cell.ofShape hX p q ξ'), ξ + ξ', fun g u => by
    rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_add (k := k),
      Preadditive.add_comp, Functor.map_add, Preadditive.comp_add]
    exact congrArg₂ (· + ·) ((Cell.ofShape hX p q ξ).over g u)
      ((Cell.ofShape hX p q ξ').over g u)⟩) rfl

/-- The 2-morphism of a multiple of a natural transformation is that multiple of its own. -/
theorem Cell.ofShape_smul (r : k) (ξ : p.shape ⟶ q.shape) :
    Cell.hom (Cell.ofShape hX p q (r • ξ)) = r • Cell.hom (Cell.ofShape hX p q ξ) :=
  congrArg Cell.hom <| Cell.ext_shape (η := Cell.ofShape hX p q (r • ξ)) (θ :=
    ⟨r • Cell.hom (Cell.ofShape hX p q ξ), r • ξ, fun g u => by
    rw [LocallyLinear.whiskerLeft_smul (k := k), LocallyLinear.whiskerLeft_smul (k := k),
      Linear.smul_comp]
    have : (B.eval g).Linear k := inferInstanceAs ((realisation _).Linear k)
    rw [Functor.map_smul, Linear.comp_smul]
    exact congrArg (r • ·) ((Cell.ofShape hX p q ξ).over g u)⟩) rfl

end Cell

/-- If every object is a sum of members, the functor of charts is an equivalence of linear
2-categories. -/
theorem isLinearBiequivalence_shapeFunctor {o : GradedTwoVect k G → D} (L : ∀ A, Legs X A (o A))
    (h : ∀ a : D, ∃ A : GradedTwoVect k G, Nonempty (Legs X A a)) :
    IsLinearBiequivalence k (projectFunctor (shapeFunctor hX L)) where
  isLinear :=
    { additive := fun A B => ⟨fun {f g ξ ξ'} => Cell.ofShape_add hX
        ((shapeFunctor hX L).map f) ((shapeFunctor hX L).map g) ξ ξ'⟩
      linear := fun A B =>
        { map_smul := fun {f g} ξ r => Cell.ofShape_smul hX
            ((shapeFunctor hX L).map f) ((shapeFunctor hX L).map g) r ξ } }
  isEquivalence := by
    refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun a => ?_) fun A B => ?_
    · obtain ⟨A, ⟨L'⟩⟩ := h a
      exact ⟨A, _, isEquivalence_shapeLift (A := ⟨A, o A, L A⟩) (B := ⟨A, a, L'⟩)
        (φ := 𝟙 A) hX (ψ := 𝟙 A) (λ_ _).symm (λ_ _)⟩
    · exact
        { faithful := ⟨fun {f g ξ ξ'} h => congrArg Cell.shape
            (Cell.ext_hom hX
              (η := (shapeFunctor hX L).map₂ ξ) (θ := (shapeFunctor hX L).map₂ ξ') h)⟩
          full := ⟨fun {f g} η => by
            obtain ⟨θ, hθ⟩ := Cell.exists_of_hom hX
              ((shapeFunctor hX L).map f) ((shapeFunctor hX L).map g) η
            exact ⟨θ.shape, (congrArg Cell.hom (Cell.ext_shape
              (η := (shapeFunctor hX L).map₂ θ.shape) (θ := θ) rfl)).trans hθ⟩⟩
          essSurj := ⟨fun f => by
            obtain ⟨p, rfl⟩ := exists_lift (A := ⟨A, o A, L A⟩) (B := ⟨B, o B, L B⟩) f hX
            exact ⟨p.shape, ⟨homIso (Cell.isoOfShape hX
              ((shapeFunctor hX L).map p.shape) p (Iso.refl p.shape))⟩⟩⟩ }

end Chart

/-- **Linear bicategories with a simple family.** A linear bicategory with direct sums in which
every object is a sum of members of a simple family is equivalent to graded 2-vector spaces. -/
theorem areLinearlyBiequivalent_of_isSimpleFamily [HasFiniteDirectSums D] (hX : IsSimpleFamily k X)
    (h : ∀ a : D, ∃ A : GradedTwoVect k G, Nonempty (Legs X A a)) :
    AreLinearlyBiequivalent k (GradedTwoVect k G) D := by
  choose o L using exists_legs_of_hasFiniteDirectSums (k := k) (X := X)
  exact ⟨_, Chart.isLinearBiequivalence_shapeFunctor hX (fun A => (L A).some) h⟩

end HigherFusion

end
