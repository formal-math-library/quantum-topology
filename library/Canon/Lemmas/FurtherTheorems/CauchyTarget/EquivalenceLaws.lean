/-
The cells of a braided linear category satisfy the laws of a braided pseudomonoid.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ObjectLaws

/-!
# The laws for the cells of a braided category

When cells on an object `A` of `2Vect_k` make a braided monoidal category of the category `A`, they
satisfy the laws of a braided pseudomonoid: each law is an equation on objects, and the equivalence
carries the equation of the same name to it.

* `laws_of_isBraidedEquivalenceOf`: the pentagon, the triangle and the two hexagons.
* `twistLaws_of_isBraidedEquivalenceOf`: the balance and the unit equation for a twist.
-/

universe u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k) {A : TwoVect.{u, u, u + 1} k}
  {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
  {C : Type u₁} [Category.{v₁} C]

/-- The objects in the image of an equivalence generate. -/
theorem generatesSummands_equivalence (E : C ≌ Ob A) :
    GeneratesSummands fun X : C => E.functor.obj X :=
  fun Z => ⟨1, fun _ => E.inverse.obj Z, fun _ => E.counitInv.app Z, fun _ => E.counit.app Z,
    by simp⟩

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {E : C ≌ Ob A}

/-- Cells which make a braided monoidal category of `A` satisfy the laws of a braided
pseudomonoid. -/
theorem laws_of_isBraidedEquivalenceOf (h : IsBraidedEquivalenceOf V m e α l r c E) :
    Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α ∧
      Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r ∧
      BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c ∧
      BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c := by
  obtain ⟨_, _, τ, ε, nat, assoc, left, right, braid⟩ := h
  have hE := generatesSummands_equivalence E
  rw [pentagonLaw_iff V hE, triangleLaw_iff V hE, hexagonLaw_iff V hE, hexagonLaw'_iff V hE]
  have nL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ mulHom V m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← nat, tensorHom_id]
  have nR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ mulHom V m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← nat, id_tensorHom]
  have assoc' : ∀ X Y Z : C, E.functor.map (α_ X Y Z).inv ≫ (τ (X ⊗ Y) Z).hom ≫
      mulHom V m (τ X Y).hom (𝟙 (E.functor.obj Z)) = (τ X (Y ⊗ Z)).hom ≫
        mulHom V m (𝟙 (E.functor.obj X)) (τ Y Z).hom ≫ (assocObj V m α _ _ _).inv :=
    fun X Y Z => by
      rw [← cancel_epi (E.functor.map (α_ X Y Z).hom), ← E.functor.map_comp_assoc,
        reassoc_of% (assoc X Y Z)]
      simp
  have hbL : ∀ (X Y : C) (W : Ob A), mulHom V m (τ X Y).hom (𝟙 W) ≫
      mulHom V m (braidObj V m c _ _).hom (𝟙 W) =
        mulHom V m (E.functor.map (β_ X Y).hom) (𝟙 W) ≫ mulHom V m (τ Y X).hom (𝟙 W) :=
    fun X Y W => by simp only [← mulHom_comp_id, braid]
  have hbR : ∀ (X Y : C) (W : Ob A), mulHom V m (𝟙 W) (τ X Y).hom ≫
      mulHom V m (𝟙 W) (braidObj V m c _ _).hom =
        mulHom V m (𝟙 W) (E.functor.map (β_ X Y).hom) ≫ mulHom V m (𝟙 W) (τ Y X).hom :=
    fun X Y W => by simp only [← mulHom_id_comp, braid]
  refine ⟨fun X Y Z T => Iso.ext ?_, fun X Y => Iso.ext ?_, fun X Y Z => Iso.ext ?_,
    fun X Y Z => Iso.ext ?_⟩
  · have h1 : ∀ (X Y Z : C) (W : Ob A), mulHom V m (τ (X ⊗ Y) Z).hom (𝟙 W) ≫
        mulHom V m (mulHom V m (τ X Y).hom (𝟙 _)) (𝟙 W) ≫
          mulHom V m (assocObj V m α _ _ _).hom (𝟙 W) =
        mulHom V m (E.functor.map (α_ X Y Z).hom) (𝟙 W) ≫ mulHom V m (τ X (Y ⊗ Z)).hom (𝟙 W) ≫
          mulHom V m (mulHom V m (𝟙 _) (τ Y Z).hom) (𝟙 W) := fun X Y Z W => by
      simp only [← mulHom_comp_id, assoc]
    have h2 : ∀ (X Y Z : C) (W : Ob A), mulHom V m (𝟙 W) (τ (X ⊗ Y) Z).hom ≫
        mulHom V m (𝟙 W) (mulHom V m (τ X Y).hom (𝟙 _)) ≫
          mulHom V m (𝟙 W) (assocObj V m α _ _ _).hom =
        mulHom V m (𝟙 W) (E.functor.map (α_ X Y Z).hom) ≫ mulHom V m (𝟙 W) (τ X (Y ⊗ Z)).hom ≫
          mulHom V m (𝟙 W) (mulHom V m (𝟙 _) (τ Y Z).hom) := fun X Y Z W => by
      simp only [← mulHom_id_comp, assoc]
    have h3 : mulHom V m (𝟙 (E.functor.obj (X ⊗ Y))) (τ Z T).hom ≫
        mulHom V m (τ X Y).hom (𝟙 _) = mulHom V m (τ X Y).hom (𝟙 _) ≫
          mulHom V m (mulHom V m (𝟙 (E.functor.obj X)) (𝟙 (E.functor.obj Y))) (τ Z T).hom := by
      rw [mulHom_id, ← mulHom_eq_right_left, ← mulHom_eq_left_right]
    rw [← cancel_epi (τ ((X ⊗ Y) ⊗ Z) T ≪≫ mulIso V m (τ (X ⊗ Y) Z ≪≫
      mulIso V m (τ X Y) (Iso.refl _)) (Iso.refl _)).hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, mulIso_hom, Iso.refl_hom, mulHom_comp_id,
      Category.assoc]
    change _ ≫ _ ≫ _ ≫ mulHom V m (assocObj V m α _ _ _).hom (𝟙 _) ≫ _ ≫
      mulHom V m (𝟙 _) (assocObj V m α _ _ _).hom = _
    rw [reassoc_of% h1, reassoc_of% nL, reassoc_of% assocObj_natural V m α (𝟙 _) (τ Y Z).hom (𝟙 _),
      ← reassoc_of% (assoc X (Y ⊗ Z) T), h2, reassoc_of% nR,
      reassoc_of% assocObj_natural V m α (τ X Y).hom (𝟙 _) (𝟙 _), mulHom_id,
      ← reassoc_of% (assoc (X ⊗ Y) Z T), reassoc_of% h3, assocObj_natural,
      ← reassoc_of% (assoc X Y (Z ⊗ T))]
    simp only [← E.functor.map_comp_assoc, MonoidalCategory.pentagon]
  · rw [← cancel_epi (τ (X ⊗ 𝟙_ C) Y ≪≫ mulIso V m (τ X (𝟙_ C) ≪≫
      mulIso V m (Iso.refl _) ε) (Iso.refl _)).hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, mulIso_hom, Iso.refl_hom, mulHom_comp_id,
      Category.assoc]
    change _ ≫ _ ≫ _ ≫ _ ≫ mulHom V m (𝟙 _) (leftUnitObj V m e l _).hom =
      _ ≫ _ ≫ _ ≫ mulHom V m (rightUnitObj V m e r _).hom (𝟙 _)
    rw [reassoc_of% assocObj_natural V m α (𝟙 _) ε.hom (𝟙 _), ← reassoc_of% (assoc X (𝟙_ C) Y)]
    simp only [← mulHom_id_comp, ← mulHom_comp_id, ← left, ← right, nL, nR,
      ← E.functor.map_comp_assoc, MonoidalCategory.triangle]
  · rw [← cancel_epi (τ (X ⊗ Y) Z ≪≫ mulIso V m (τ X Y) (Iso.refl _)).hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, mulIso_hom, Iso.refl_hom, Category.assoc]
    change _ = _ ≫ _ ≫ mulHom V m (braidObj V m c _ _).hom (𝟙 _) ≫ _ ≫
      mulHom V m (𝟙 _) (braidObj V m c _ _).hom
    rw [← reassoc_of% (assoc X Y Z), reassoc_of% braidObj_natural V m c (𝟙 _) (τ Y Z).hom,
      ← reassoc_of% braid, ← assoc Y Z X, reassoc_of% hbL, reassoc_of% nL,
      ← reassoc_of% (assoc Y X Z), hbR, reassoc_of% nR]
    simp only [← E.functor.map_comp_assoc, BraidedCategory.hexagon_forward]
  · rw [← cancel_epi (τ X (Y ⊗ Z) ≪≫ mulIso V m (Iso.refl _) (τ Y Z)).hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, mulIso_hom, Iso.refl_hom, Category.assoc,
      Iso.symm_hom]
    change _ = _ ≫ _ ≫ mulHom V m (𝟙 _) (braidObj V m c _ _).hom ≫ _ ≫
      mulHom V m (braidObj V m c _ _).hom (𝟙 _)
    rw [← reassoc_of% (assoc' X Y Z), reassoc_of% braidObj_natural V m c (τ X Y).hom (𝟙 _),
      ← reassoc_of% braid, ← assoc' Z X Y, reassoc_of% hbR, reassoc_of% nR,
      ← reassoc_of% (assoc' X Z Y), hbL, reassoc_of% nL]
    simp only [← E.functor.map_comp_assoc, BraidedCategory.hexagon_reverse]

/-- A 2-cell which is the twist of a balanced category made by the cells satisfies the balance
equation and the unit equation of a balanced pseudomonoid. -/
theorem twistLaws_of_isBraidedEquivalenceOf (h : IsBraidedEquivalenceOf V m e α l r c E)
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {t : 𝟙 A ≅ 𝟙 A}
    (ht : ∀ X, E.functor.map (θ.hom.app X) = (appIso t (E.functor.obj X)).hom) :
    BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis m c t ∧
      BalancedPseudomonoid.TwistUnitLaw e t := by
  obtain ⟨_, _, τ, ε, nat, assoc, left, right, braid⟩ := h
  have ht' : ∀ X, cellApp t.hom (E.functor.obj X) = E.functor.map (θ.hom.app X) :=
    fun X => (ht X).symm
  rw [balanceLaw_iff V (generatesSummands_equivalence E), twistUnitLaw_iff]
  have hn : ∀ {x y : Ob A} (f : x ⟶ y), f ≫ cellApp t.hom y = cellApp t.hom x ≫ f :=
    cellApp_naturality t.hom
  refine ⟨fun X Y => ?_, ?_⟩
  · rw [← cancel_epi (τ X Y).hom, ← reassoc_of% braid, ← reassoc_of% braid, ht', ht', ← nat,
      ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc, Category.assoc, ← hθ X Y, ← ht']
    exact hn _
  · have h1 : θ.hom.app (𝟙_ C) = 𝟙 ((𝟭 C).obj (𝟙_ C)) :=
      BalancedCategory.twist_unit_of_tensor (fun X => θ.app X) (fun f => θ.hom.naturality f) hθ
    have h2 := hn ε.hom
    rw [ht', h1, E.functor.map_id] at h2
    exact (cancel_epi ε.hom).1 (h2.trans ((Category.id_comp _).trans (Category.comp_id _).symm))

end FurtherTheorems.CauchyTarget
