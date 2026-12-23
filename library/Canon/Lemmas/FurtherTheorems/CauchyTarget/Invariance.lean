/-
The category of given cells is unique up to braided equivalence.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ObjectNaturality
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.ModularCat

/-!
# Invariance and uniqueness of the category of given cells

Let `m`, `e`, `α`, `l`, `r`, `c` be cells on an object `A` of `2Vect_k` of the shapes of those of a
braided pseudomonoid.

* `isBraidedEquivalenceOf_of_comp`, `isBraidedEquivalenceOf_of_iso`: the relation
  `IsBraidedEquivalenceOf` is invariant under braided monoidal functors and under isomorphisms.
* `nonempty_braided_trans_symm`: two braided monoidal categories with this relation to the same
  cells are braided monoidally equivalent.
* `exists_carriesTwistAndRoots_of_isEquivalent`, `isEquivalent_of_carriesTwistAndRoots`: the modular
  categories with roots made of the same cells are one equivalence class.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory TensorCat HandleCalculus.CompletedTensor
open CategoryTheory.Functor (Monoidal LaxMonoidal OplaxMonoidal CoreMonoidal)

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k) {A : TwoVect.{u, u, u + 1} k}
  {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {E : C ≌ Ob A}
  {C' : Type u₂} [Category.{v₂} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C']

/-- Invariance: if `E : C ≌ Ob A` is a braided monoidal equivalence for the structure which the
cells give to `A`, and `G : C' ⥤ C` is a `k`-linear braided monoidal functor, then every
equivalence `E'` with functor `G ⋙ E` is a braided monoidal equivalence for this structure. -/
theorem isBraidedEquivalenceOf_of_comp (G : C' ⥤ C) [G.Braided] [G.Additive] [G.Linear k]
    {E' : C' ≌ Ob A} (hE' : E'.functor = G ⋙ E.functor)
    (h : IsBraidedEquivalenceOf V m e α l r c E) : IsBraidedEquivalenceOf V m e α l r c E' := by
  obtain ⟨hadd, hlin, τ, u₀, hnat, hassoc, hleft, hright, hbraid⟩ := h
  obtain ⟨F', inv, un, cu, tri⟩ := E'
  dsimp only at hE'
  subst hE'
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ mulHom V m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ mulHom V m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  refine ⟨inferInstanceAs (G ⋙ E.functor).Additive,
    inferInstanceAs ((G ⋙ E.functor).Linear k),
    fun X Y => E.functor.mapIso (Monoidal.μIso G X Y).symm ≪≫ τ _ _,
    E.functor.mapIso (Monoidal.εIso G).symm ≪≫ u₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y Y' f g
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Category.assoc]
    rw [← hnat, ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc,
      OplaxMonoidal.δ_natural]
  · intro X Y W
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Category.assoc, mulHom_id_comp, mulHom_comp_id]
    have key := congrArg E.functor.map (OplaxMonoidal.associativity G X Y W)
    simp only [Functor.map_comp] at key
    rw [reassoc_of% hnatR, reassoc_of% hnatL, ← hassoc, reassoc_of% key]
  · intro X
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Monoidal.εIso_inv, Category.assoc, mulHom_comp_id]
    rw [reassoc_of% hnatL, ← hleft, ← E.functor.map_comp,
      ← E.functor.map_comp, OplaxMonoidal.left_unitality_hom]
  · intro X
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Monoidal.εIso_inv, Category.assoc, mulHom_id_comp]
    rw [reassoc_of% hnatR, ← hright, ← E.functor.map_comp,
      ← E.functor.map_comp, OplaxMonoidal.right_unitality_hom]
  · intro X Y
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Monoidal.μIso_inv, Category.assoc]
    rw [← hbraid, ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc]
    congr 2
    rw [← cancel_epi (LaxMonoidal.μ G X Y), ← Category.assoc, Functor.LaxBraided.braided,
      Category.assoc, Monoidal.μ_δ, Category.comp_id, Monoidal.μ_δ_assoc]

/-- Invariance under isomorphism: if `E : C ≌ Ob A` is a braided monoidal equivalence for the
structure which the cells give to `A`, then so is every equivalence whose functor is isomorphic
to the functor of `E`. -/
theorem isBraidedEquivalenceOf_of_iso {E' : C ≌ Ob A} (φ : E.functor ≅ E'.functor)
    (h : IsBraidedEquivalenceOf V m e α l r c E) : IsBraidedEquivalenceOf V m e α l r c E' := by
  obtain ⟨hadd, hlin, τ, u₀, hnat, hassoc, hleft, hright, hbraid⟩ := h
  refine ⟨CategoryTheory.Functor.additive_of_iso φ, CategoryTheory.Functor.linear_of_iso k φ,
    fun X Y => (φ.app (X ⊗ Y)).symm ≪≫ τ X Y ≪≫ mulIso V m (φ.app X) (φ.app Y),
    (φ.app (𝟙_ C)).symm ≪≫ u₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y Y' f g
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [← mulHom_comp, ← φ.hom.naturality, ← φ.hom.naturality, mulHom_comp, ← reassoc_of% hnat,
      φ.inv.naturality_assoc]
  · intro X Y W
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [← mulHom_comp, mulHom_comp']
    simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [mulHom_split_right, mulHom_split_left, Category.assoc, assocObj_natural,
      ← reassoc_of% hassoc, φ.inv.naturality_assoc]
  · intro X
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [mulHom_comp']
    simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [mulHom_eq_left_right, Category.assoc, leftUnitObj_natural, ← reassoc_of% hleft,
      ← φ.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro X
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [mulHom_comp']
    simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [mulHom_eq_right_left, Category.assoc, rightUnitObj_natural, ← reassoc_of% hright,
      ← φ.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro X Y
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [braidObj_natural, ← reassoc_of% hbraid, φ.inv.naturality_assoc]

/-- Uniqueness: if `E : C ≌ Ob A` and an equivalence `E'` with functor `G ⋙ E` both are braided
monoidal equivalences for the structure which the cells give to `A`, then the functor
`G : C' ⥤ C` has the structure of a braided monoidal functor.  So the cells fix the tensor
product, the unit object, the associativity and unit isomorphisms and the braiding of `C`. -/
theorem nonempty_braided_of_comp (G : C' ⥤ C) {E' : C' ≌ Ob A}
    (hE' : E'.functor = G ⋙ E.functor) (h : IsBraidedEquivalenceOf V m e α l r c E)
    (h' : IsBraidedEquivalenceOf V m e α l r c E') : Nonempty G.Braided := by
  obtain ⟨hadd, hlin, τ, u₀, hnat, hassoc, hleft, hright, hbraid⟩ := h
  obtain ⟨F', inv, un, cu, tri⟩ := E'
  dsimp only at hE'
  subst hE'
  obtain ⟨-, -, τ', u₀', hnat', hassoc', hleft', hright', hbraid'⟩ := h'
  dsimp only [Functor.comp_obj, Functor.comp_map] at τ' u₀' hnat' hassoc' hleft' hright' hbraid'
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ mulHom V m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ mulHom V m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  have hnatR' : ∀ (X : C') {Y Y' : C'} (g : Y ⟶ Y'),
      (τ' X Y).hom ≫ mulHom V m (𝟙 (E.functor.obj (G.obj X))) (E.functor.map (G.map g)) =
        E.functor.map (G.map (X ◁ g)) ≫ (τ' X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← G.map_id, ← hnat', id_tensorHom]
  have hnatL' : ∀ {X X' : C'} (f : X ⟶ X') (Y : C'),
      (τ' X Y).hom ≫ mulHom V m (E.functor.map (G.map f)) (𝟙 (E.functor.obj (G.obj Y))) =
        E.functor.map (G.map (f ▷ Y)) ≫ (τ' X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← G.map_id, ← hnat', tensorHom_id]
  let δ : ∀ X Y : C', G.obj (X ⊗ Y) ≅ G.obj X ⊗ G.obj Y := fun X Y =>
    E.functor.preimageIso (τ' X Y ≪≫ (τ (G.obj X) (G.obj Y)).symm)
  let η : G.obj (𝟙_ C') ≅ 𝟙_ C := E.functor.preimageIso (u₀' ≪≫ u₀.symm)
  have hδ : ∀ X Y : C', E.functor.map (δ X Y).hom = (τ' X Y).hom ≫ (τ _ _).inv := fun X Y => by
    simp [δ]
  have hη : E.functor.map η.hom = u₀'.hom ≫ u₀.inv := by simp [η]
  have natL : ∀ {X Y : C'} (f : X ⟶ Y) (X' : C'),
      (δ X X').hom ≫ G.map f ▷ G.obj X' = G.map (f ▷ X') ≫ (δ Y X').hom := fun {X Y} f X' => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hnatL, Iso.inv_hom_id_assoc, hnatL']
  have natR : ∀ {X Y : C'} (X' : C') (f : X ⟶ Y),
      (δ X' X).hom ≫ G.obj X' ◁ G.map f = G.map (X' ◁ f) ≫ (δ X' Y).hom := fun {X Y} X' f => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hnatR, Iso.inv_hom_id_assoc, hnatR']
  have assoc : ∀ X Y Z : C', (δ (X ⊗ Y) Z).hom ≫ (δ X Y).hom ▷ G.obj Z ≫
      (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom =
        G.map (α_ X Y Z).hom ≫ (δ X (Y ⊗ Z)).hom ≫ G.obj X ◁ (δ Y Z).hom := fun X Y Z => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom, ← cancel_mono (mulIso V m (Iso.refl _) (τ _ _)).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, mulIso_hom, Iso.refl_hom]
    rw [hassoc, ← reassoc_of% hnatL, Iso.inv_hom_id_assoc, hδ, ← reassoc_of% hnatR,
      Iso.inv_hom_id_assoc, hδ, ← mulHom_comp_id_assoc, ← mulHom_id_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hassoc']
  have left : ∀ X : C', (λ_ (G.obj X)).inv =
      G.map (λ_ X).inv ≫ (δ (𝟙_ C') X).hom ≫ η.hom ▷ G.obj X := fun X => by
    rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]
    apply E.functor.map_injective
    simp only [Functor.map_comp, hδ, Category.assoc, Functor.mapIso_hom]
    rw [hleft, ← reassoc_of% hnatL, Iso.inv_hom_id_assoc, hη, ← mulHom_comp_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hleft']
  have right : ∀ X : C', (ρ_ (G.obj X)).inv =
      G.map (ρ_ X).inv ≫ (δ X (𝟙_ C')).hom ≫ G.obj X ◁ η.hom := fun X => by
    rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]
    apply E.functor.map_injective
    simp only [Functor.map_comp, hδ, Category.assoc, Functor.mapIso_hom]
    rw [hright, ← reassoc_of% hnatR, Iso.inv_hom_id_assoc, hη, ← mulHom_id_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hright']
  have braid : ∀ X Y : C', G.map (β_ X Y).hom ≫ (δ Y X).hom =
      (δ X Y).hom ≫ (β_ (G.obj X) (G.obj Y)).hom := fun X Y => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hbraid, Iso.inv_hom_id_assoc, hbraid']
  let core : G.CoreMonoidal := CoreMonoidal.mk' η.symm (fun X Y => (δ X Y).symm) natL natR
    assoc left right
  exact ⟨{ core.toMonoidal with
    braided := fun X Y => by
      change (δ X Y).inv ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ (δ Y X).inv
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, braid] }⟩

/-- The isomorphism from the functor of `E'` to the functor of `(E'.trans E.symm).trans E`. -/
def transSymmTransIso (E : C ≌ Ob A) (E' : C' ≌ Ob A) :
    E'.functor ≅ ((E'.trans E.symm).trans E).functor :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft E'.functor E.counitIso.symm ≪≫
    (Functor.associator _ _ _).symm

/-- Uniqueness: two braided monoidal `k`-linear categories which are equivalent, by braided
monoidal equivalences `E` and `E'`, to the category `A` with the structure given by the cells
are braided monoidally equivalent: the equivalence `E'` followed by the inverse of `E` has the
structure of a braided monoidal functor. -/
theorem nonempty_braided_trans_symm {E' : C' ≌ Ob A}
    (h : IsBraidedEquivalenceOf V m e α l r c E) (h' : IsBraidedEquivalenceOf V m e α l r c E') :
    Nonempty (E'.trans E.symm).functor.Braided :=
  nonempty_braided_of_comp V (E'.trans E.symm).functor (E' := (E'.trans E.symm).trans E) rfl h
    (isBraidedEquivalenceOf_of_iso V (transSymmTransIso E E') h')

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [BraidedCategory C'] in
/-- Uniqueness of the twist: if `E : C ≌ Ob A` carries a twist `θ` of `C` to the components of a
2-cell `t` on the identity of `A`, and an equivalence `E'` with functor `G ⋙ E` carries a twist
`θ'` of `C'` to them, then `G` carries `θ'` to `θ`. -/
theorem map_twist_of_comp (G : C' ⥤ C) {E' : C' ≌ Ob A} (hE' : E'.functor = G ⋙ E.functor)
    (t : 𝟙 A ≅ 𝟙 A) {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'}
    (h : ∀ X : C, E.functor.map (θ.hom.app X) = (appIso t (E.functor.obj X)).hom)
    (h' : ∀ X : C', E'.functor.map (θ'.hom.app X) = (appIso t (E'.functor.obj X)).hom)
    (X : C') : G.map (θ'.hom.app X) = θ.hom.app (G.obj X) := by
  obtain ⟨F', inv, un, cu, tri⟩ := E'
  dsimp only at hE'
  subst hE'
  exact E.functor.map_injective ((h' X).trans (h (G.obj X)).symm)

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- If an equivalence carries a twist `θ` to the components of a 2-cell `t` on the identity of
`A`, then so does every equivalence with an isomorphic functor. -/
theorem twist_of_iso {E' : C ≌ Ob A} (φ : E.functor ≅ E'.functor) (t : 𝟙 A ≅ 𝟙 A)
    {θ : 𝟭 C ≅ 𝟭 C}
    (h : ∀ X : C, E.functor.map (θ.hom.app X) = (appIso t (E.functor.obj X)).hom) (X : C) :
    E'.functor.map (θ.hom.app X) = (appIso t (E'.functor.obj X)).hom := by
  have hφ := φ.hom.naturality (θ.hom.app X)
  rw [h] at hφ
  exact (cancel_epi (φ.hom.app X)).1
    (hφ.symm.trans (cellApp_naturality t.hom (φ.hom.app X)).symm)

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [BraidedCategory C'] in
/-- A 2-cell on the identity acts on isomorphic objects by the same scalar. -/
theorem appIso_eq_smul_of_iso (t : 𝟙 A ≅ 𝟙 A) {x y : Ob A} (i : x ≅ y) {a : k}
    (h : (appIso t y).hom = a • 𝟙 y) : (appIso t x).hom = a • 𝟙 x := by
  have h' : i.hom ≫ (a • 𝟙 y) = (a • 𝟙 x) ≫ i.hom := by simp
  exact (cancel_mono i.hom).1
    ((cellApp_naturality t.hom i.hom).symm.trans ((congrArg (i.hom ≫ ·) h).trans h'))

section TwistAndRoots

variable {V} [IsAlgClosed k] {t w : 𝟙 A ≅ 𝟙 A}

/-- Invariance: if a modular category with roots is made of some cells, then every equivalent one is
made of them. -/
theorem exists_carriesTwistAndRoots_of_isEquivalent {Q : AnomalyRootedModularCat.{u, v₁, u₁} k}
    {Q' : AnomalyRootedModularCat.{u, v₂, u₂} k} (hQ : Q'.IsEquivalent Q) {E : Q.carrier ≌ Ob A}
    (hE : IsBraidedEquivalenceOf V m e α l r c E) (h : CarriesTwistAndRoots E t w) :
    ∃ E' : Q'.carrier ≌ Ob A, IsBraidedEquivalenceOf V m e α l r c E' ∧
      CarriesTwistAndRoots E' t w := by
  obtain ⟨F, _, hF, _, hθ, hroot⟩ := hQ
  have := hF.additive
  have := hF.linear
  refine ⟨F.asEquivalence.trans E, isBraidedEquivalenceOf_of_comp V F rfl hE, fun X => ?_,
    fun s' => ?_⟩
  · exact (congrArg E.functor.map (hθ X)).trans (h.1 (F.obj X))
  · let i := (UnitFactor.mapIso F s').symm
    refine appIso_eq_smul_of_iso w (E.functor.mapIso i) ?_
    rw [hroot s' (UnitFactor.map F s') ⟨i⟩]
    exact h.2 (UnitFactor.map F s')

/-- Uniqueness: two modular categories with roots made of the same cells are equivalent, by a
braided equivalence which preserves the twists and the roots. -/
theorem isEquivalent_of_carriesTwistAndRoots {Q : AnomalyRootedModularCat.{u, v₁, u₁} k}
    {Q' : AnomalyRootedModularCat.{u, v₂, u₂} k} {E : Q.carrier ≌ Ob A} {E' : Q'.carrier ≌ Ob A}
    (hE : IsBraidedEquivalenceOf V m e α l r c E) (h : CarriesTwistAndRoots E t w)
    (hE' : IsBraidedEquivalenceOf V m e α l r c E') (h' : CarriesTwistAndRoots E' t w) :
    Q'.IsEquivalent Q := by
  obtain ⟨hB⟩ := nonempty_braided_trans_symm V hE hE'
  obtain ⟨_, _, -⟩ := id hE
  obtain ⟨_, _, -⟩ := id hE'
  let G := E'.trans E.symm
  have : G.functor.Additive := inferInstanceAs (E'.functor ⋙ E.inverse).Additive
  have : G.functor.Linear k := inferInstanceAs ((E'.functor ⋙ E.inverse).Linear k)
  have h1 : ∀ s : UnitFactor Q.carrier, 𝟙 (E.functor.obj (s.subobject : Q.carrier)) ≠ 0 := by
    intro s hs
    have := s.simple
    exact id_nonzero (s.subobject : Q.carrier) (E.functor.map_injective (by simp [hs]))
  refine ⟨G.functor, hB, IsTensorFunctor.of_isEquivalence G.functor, G.isEquivalence_functor,
    map_twist_of_comp G.functor (E' := G.trans E) rfl t h.1
      (twist_of_iso (transSymmTransIso E E') t h'.1), fun s' s ⟨i⟩ => ?_⟩
  have h2 := appIso_eq_smul_of_iso w
    (E.functor.mapIso i.symm ≪≫ E.counitIso.app (E'.functor.obj s'.subobject)) (h'.2 s')
  have h3 : (Q'.root s' - Q.root s) • 𝟙 (E.functor.obj (s.subobject : Q.carrier)) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h2.symm.trans (h.2 s)
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (h1 s))

end TwistAndRoots

end FurtherTheorems.CauchyTarget
