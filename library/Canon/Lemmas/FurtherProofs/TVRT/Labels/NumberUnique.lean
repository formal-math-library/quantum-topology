import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.RelativeComposite
import Canon.Lemmas.HigherCat.LoopTransport
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Functor

/-!
# The number of an endomorphism in `Cat_ℂ`

In a presented `Cat_ℂ` an endomorphism of the identity of the identity of an object is read as a
number: at the label of a category `A` the number `z` is the label of `z` times the identity of
the identity functor of `A`. Other objects are compared with labels along paths. The number does
not depend on the category nor on the path, as long as the category is not zero: the ends of a
path of objects are joined by an arrow, and the loops at the two ends, composed with this arrow,
agree.

## Main definitions and results

* `FurtherProofs.TVRT.Conjugate α β`: an isomorphism carries the endomorphism `α` to `β`.
* `FurtherProofs.TVRT.IsHorizontal α β γ`: `γ` is a horizontal composite of `α` and `β`.
* `FurtherProofs.TVRT.exists_isHorizontal_of_path`: loops at the ends of a path, composed with an
  arrow, agree.
* `FurtherProofs.TVRT.eq_or_isZero_of_isTransport`: the number of an endomorphism is unique,
  unless the category that labels the object is zero.
* `FurtherProofs.TVRT.eq_of_isTransport_of_isUnitObj`: at a unit object it is unique.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherFusion (compSpaceMapTo compSpaceMapTo_comp_sides)
open FurtherTheory.FusionLoops.FusionFieldTheory.Core
open FurtherTheory.FusionLoops.HigherCat (isEquivalentObj_iff_of_isCompleteNFoldSegal)

universe u v v' w w'

noncomputable section

namespace FurtherProofs.TVRT

/-! ### Conjugate endomorphisms -/

section Conjugate

variable {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D]

/-- An isomorphism carries the endomorphism `α` to `β`. -/
def Conjugate {p q : C} (α : p ⟶ p) (β : q ⟶ q) : Prop :=
  ∃ i : p ≅ q, α ≫ i.hom = i.hom ≫ β

/-- An endomorphism is conjugate to itself. -/
theorem Conjugate.refl {p : C} (α : p ⟶ p) : Conjugate α α :=
  ⟨.refl _, by simp⟩

/-- Conjugacy is symmetric. -/
theorem Conjugate.symm {p q : C} {α : p ⟶ p} {β : q ⟶ q} (h : Conjugate α β) : Conjugate β α := by
  obtain ⟨i, h⟩ := h
  exact ⟨i.symm, by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]⟩

/-- Conjugacy is transitive. -/
theorem Conjugate.trans {p q r : C} {α : p ⟶ p} {β : q ⟶ q} {γ : r ⟶ r} (h : Conjugate α β)
    (h' : Conjugate β γ) : Conjugate α γ := by
  obtain ⟨i, h⟩ := h
  obtain ⟨j, h'⟩ := h'
  exact ⟨i ≪≫ j, by rw [Iso.trans_hom, reassoc_of% h, h', Category.assoc]⟩

/-- Functors preserve conjugacy. -/
theorem Conjugate.map {p q : C} {α : p ⟶ p} {β : q ⟶ q} (h : Conjugate α β) (F : C ⥤ D) :
    Conjugate (F.map α) (F.map β) := by
  obtain ⟨i, h⟩ := h
  exact ⟨F.mapIso i, by rw [Functor.mapIso_hom, ← F.map_comp, h, F.map_comp]⟩

/-- Fully faithful functors reflect conjugacy. -/
theorem Conjugate.of_map {p q : C} {α : p ⟶ p} {β : q ⟶ q} (F : C ⥤ D) [F.Full] [F.Faithful]
    (h : Conjugate (F.map α) (F.map β)) : Conjugate α β := by
  obtain ⟨i, h⟩ := h
  exact ⟨F.preimageIso i, F.map_injective (by simpa using h)⟩

/-- Equal functors have conjugate values. -/
theorem Conjugate.of_eq {F G : C ⥤ D} (h : F = G) {p : C} (α : p ⟶ p) :
    Conjugate (F.map α) (G.map α) := by
  subst h
  exact .refl _

/-- Identities of isomorphic objects are conjugate. -/
theorem Conjugate.id {p q : C} (i : p ≅ q) : Conjugate (𝟙 p) (𝟙 q) :=
  ⟨i, by simp⟩

/-- An object has only one endomorphism if and only if its image does. -/
theorem subsingleton_end_iff (F : C ⥤ D) [F.Full] [F.Faithful] {p : C} {q : D} (i : F.obj p ≅ q) :
    Subsingleton (p ⟶ p) ↔ Subsingleton (q ⟶ q) :=
  (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.subsingleton_congr.trans
    i.conj.toEquiv.subsingleton_congr

end Conjugate

/-! ### Horizontal composites of 2-morphisms -/

section Horizontal

variable {X : NUpleSimplicialSpace.{u} 2} {x y z : X.Obj}

/-- The class `γ` is a horizontal composite of `α` and `β`, up to isomorphisms. -/
def IsHorizontal {f : hoCat (X.homSpace x y)} {g : hoCat (X.homSpace y z)}
    {h : hoCat (X.homSpace x z)} (α : f ⟶ f) (β : g ⟶ g) (γ : h ⟶ h) : Prop :=
  ∃ (t : hoCat (X.compSpace x y z)) (u : t ⟶ t),
    Conjugate ((hoCat.map (X.compFirst x y z)).map u) α ∧
      Conjugate ((hoCat.map (X.compSecond x y z)).map u) β ∧
        Conjugate ((hoCat.map (X.compComposite x y z)).map u) γ

variable {f f' : hoCat (X.homSpace x y)} {g g' : hoCat (X.homSpace y z)}
  {h h' : hoCat (X.homSpace x z)} {α : f ⟶ f} {α' : f' ⟶ f'} {β : g ⟶ g} {β' : g' ⟶ g'}
  {γ : h ⟶ h} {γ' : h' ⟶ h'}

/-- Horizontal composites depend on conjugacy classes only. -/
theorem IsHorizontal.congr (H : IsHorizontal α β γ) (hα : Conjugate α α') (hβ : Conjugate β β')
    (hγ : Conjugate γ γ') : IsHorizontal α' β' γ' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := H
  exact ⟨t, u, h₁.trans hα, h₂.trans hβ, h₃.trans hγ⟩

/-- In a complete 2-fold Segal space horizontal composites exist. -/
theorem exists_isHorizontal (hX : IsCompleteNFoldSegal X) (α : f ⟶ f) (β : g ⟶ g) :
    ∃ (h : hoCat (X.homSpace x z)) (γ : h ⟶ h), IsHorizontal α β γ := by
  have := isEquivalence_witnessPair x y z hX
  let W := witnessPair x y z
  let i := W.objObjPreimageIso (f, g)
  let φ : (f, g) ⟶ (f, g) := (α, β)
  let u := W.preimage (i.hom ≫ φ ≫ i.inv)
  have hu : W.map u ≫ i.hom = i.hom ≫ φ := by
    rw [W.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have c : Conjugate (W.map u) φ := ⟨i, hu⟩
  exact ⟨_, (hoCat.map (X.compComposite x y z)).map u, _, u, c.map (CategoryTheory.Prod.fst _ _),
    c.map (CategoryTheory.Prod.snd _ _), .refl _⟩

/-- In a complete 2-fold Segal space horizontal composites are unique up to conjugacy. -/
theorem IsHorizontal.unique (hX : IsCompleteNFoldSegal X) (H : IsHorizontal α β γ)
    (H' : IsHorizontal α β γ') : Conjugate γ γ' := by
  have := isEquivalence_witnessPair x y z hX
  let W := witnessPair x y z
  obtain ⟨t, u, ⟨i₁, h₁⟩, ⟨i₂, h₂⟩, h₃⟩ := H
  obtain ⟨t', u', ⟨i₁', h₁'⟩, ⟨i₂', h₂'⟩, h₃'⟩ := H'
  let φ : (f, g) ⟶ (f, g) := (α, β)
  have k : Conjugate (W.map u) φ := ⟨Iso.prod i₁ i₂, Prod.ext h₁ h₂⟩
  have k' : Conjugate (W.map u') φ := ⟨Iso.prod i₁' i₂', Prod.ext h₁' h₂'⟩
  exact h₃.symm.trans (((Conjugate.of_map W (k.trans k'.symm)).map _).trans h₃')

/-- Maps preserve horizontal composites. -/
theorem IsHorizontal.map {Y : NUpleSimplicialSpace.{u} 2} (φ : X ⟶ Y) {x' y' z' : Y.Obj}
    (hx : objMap φ x = x') (hy : objMap φ y = y') (hz : objMap φ z = z')
    (H : IsHorizontal α β γ) :
    IsHorizontal ((hoCat.map (homSpaceMapOfEq φ hx hy)).map α)
      ((hoCat.map (homSpaceMapOfEq φ hy hz)).map β)
      ((hoCat.map (homSpaceMapOfEq φ hx hz)).map γ) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := H
  obtain ⟨s₁, s₂, s₃⟩ := compSpaceMapTo_comp_sides φ hx hy hz
  have e₁ := congrArg hoCat.map s₁
  have e₂ := congrArg hoCat.map s₂
  have e₃ := congrArg hoCat.map s₃
  rw [hoCat.map_comp, hoCat.map_comp] at e₁ e₂ e₃
  exact ⟨_, (hoCat.map (compSpaceMapTo φ hx hy hz)).map u,
    (Conjugate.of_eq e₁ u).trans (h₁.map (hoCat.map (homSpaceMapOfEq φ hx hy))),
    (Conjugate.of_eq e₂ u).trans (h₂.map (hoCat.map (homSpaceMapOfEq φ hy hz))),
    (Conjugate.of_eq e₃ u).trans (h₃.map (hoCat.map (homSpaceMapOfEq φ hx hz)))⟩

end Horizontal

/-! ### Loops at the ends of a path -/

section Path

variable {X : NUpleSimplicialSpace.{u} 2}

/-- **Loops carried along a path commute with an arrow of this path.** -/
theorem exists_isHorizontal_of_path (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
    {δ : (pathUple X).Obj} (h₀ : objMap (pathUple.ev X 0) δ = a)
    (h₁ : objMap (pathUple.ev X 1) δ = b) {ε : hoCat ((pathUple X).homSpace δ δ)} (L : ε ⟶ ε)
    {f : hoCat (X.homSpace a a)} {α : f ⟶ f} {g : hoCat (X.homSpace b b)} {β : g ⟶ g}
    (hα : Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) h₀ h₀)).map L) α)
    (hβ : Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev X 1) h₁ h₁)).map L) β)
    {e h : hoCat (X.homSpace b b)} {γ : h ⟶ h} (w₁ : IsHorizontal β (𝟙 e) γ)
    (w₂ : IsHorizontal (𝟙 e) β γ) :
    ∃ (F k : hoCat (X.homSpace a b)) (κ : k ⟶ k), IsHorizontal α (𝟙 F) κ ∧
      IsHorizontal (𝟙 F) β κ ∧ (Subsingleton (F ⟶ F) → Subsingleton (e ⟶ e)) := by
  let P := pathUple X
  have hP : IsCompleteNFoldSegal P := isCompleteNFoldSegal_pathUple hX
  let c : P.Obj := objMap (pathUple.const X) b
  have hc : ∀ i, objMap (pathUple.ev X i) c = b := fun i =>
    congrArg (fun φ => objMap φ b) (pathUple.const_ev X i)
  let E₀ := hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) h₀ (hc 0))
  let E₁ := hoCat.map (homSpaceMapOfEq (pathUple.ev X 1) h₁ (hc 1))
  have : E₀.IsEquivalence := isEquivalence_map_homSpaceMapOfEq hP hX
    (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0) _ _
  have : E₁.IsEquivalence := isEquivalence_map_homSpaceMapOfEq hP hX
    (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 1) _ _
  let G := E₁.objPreimage e
  let iG : E₁.obj G ≅ e := E₁.objObjPreimageIso e
  let K := hoCat.map (homSpaceMapOfEq (pathUple.const X) (rfl : _ = c) (rfl : _ = c))
  have hK : ∀ i, Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev X i) (hc i) (hc i))).map
      (K.map β)) β := fun i => by
    have e₁ : K ⋙ hoCat.map (homSpaceMapOfEq (pathUple.ev X i) (hc i) (hc i)) = 𝟭 _ := by
      have e₂ := homSpaceMapOfEq_comp (pathUple.const X) (pathUple.ev X i) (rfl : _ = c)
        (rfl : _ = c) (hc i) (hc i) (hc i) (hc i)
      have e₃ : homSpaceMapOfEq (pathUple.const X ≫ pathUple.ev X i) (hc i) (hc i) = 𝟙 _ := by
        have := pathUple.const_ev X i
        generalize_proofs q
        revert q
        rw [this]
        exact fun q => homSpaceMapOfEq_id b b q q
      rw [← hoCat.map_comp, ← e₂, e₃, hoCat.map_id]
    exact Conjugate.of_eq e₁ β
  obtain ⟨k₁, γ₁, H₁⟩ := exists_isHorizontal hP L (𝟙 G)
  obtain ⟨k₂, γ₂, H₂⟩ := exists_isHorizontal hP (𝟙 G) (K.map β)
  have i₁ : Conjugate (E₁.map (𝟙 G)) (𝟙 e) := by
    rw [E₁.map_id]
    exact .id iG
  have a₁ : IsHorizontal β (𝟙 e) (E₁.map γ₁) :=
    (H₁.map (pathUple.ev X 1) h₁ h₁ (hc 1)).congr hβ i₁ (.refl _)
  have a₂ : IsHorizontal (𝟙 e) β (E₁.map γ₂) :=
    (H₂.map (pathUple.ev X 1) h₁ (hc 1) (hc 1)).congr i₁ (hK 1) (.refl _)
  have hγ : Conjugate γ₁ γ₂ := .of_map E₁ ((a₁.unique hX w₁).trans (w₂.unique hX a₂))
  have i₀ : Conjugate (E₀.map (𝟙 G)) (𝟙 (E₀.obj G)) := by
    rw [E₀.map_id]
    exact .refl _
  refine ⟨E₀.obj G, _, E₀.map γ₁, (H₁.map (pathUple.ev X 0) h₀ h₀ (hc 0)).congr hα i₀ (.refl _),
    (H₂.map (pathUple.ev X 0) h₀ (hc 0) (hc 0)).congr i₀ (hK 0) (hγ.symm.map E₀), fun hs => ?_⟩
  exact (subsingleton_end_iff E₁ iG).1 ((subsingleton_end_iff E₀ (.refl _)).2 hs)

end Path

/-! ### The number of a loop -/

section Number

open HigherFusion Bicategory Limits

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- Labels of horizontal composites. -/
theorem isHorizontal_label {A B C : CatCObj} {F : A ⟶ B} {G : B ⟶ C} (η : F ⟶ F) (θ : G ⟶ G) :
    IsHorizontal ((labelFunctor P A B).map η) ((labelFunctor P B C).map θ)
      ((labelFunctor P A C).map ((η ▷ G) ≫ (F ◁ θ))) := by
  obtain ⟨t, a, b, c, h⟩ := P.isCatC.composition A B C
  obtain ⟨u, h₁, h₂, h₃⟩ := h (p := (F, G)) (q := (F, G)) η θ
  exact ⟨_, u, ⟨a _, h₁⟩, ⟨b _, h₂⟩, ⟨c _, h₃⟩⟩

/-- Whiskered scalars of a functor that is not zero determine each other. -/
theorem eq_or_isZero_of_conjugate {A B : CatCObj} (F : A ⟶ B) {z w : ℂ} {η : 𝟙 A ⟶ 𝟙 A}
    {θ : 𝟙 B ⟶ 𝟙 B} (hη : ∀ V, η.app V = z • 𝟙 ((𝟙 A : A ⟶ A).functor.obj V))
    (hθ : ∀ V, θ.app V = w • 𝟙 ((𝟙 B : B ⟶ B).functor.obj V))
    (h : Conjugate ((η ▷ F) ≫ (𝟙 A ◁ 𝟙 F)) ((𝟙 F ▷ 𝟙 B) ≫ (F ◁ θ))) :
    z = w ∨ ∀ V, IsZero (F.functor.obj V) := by
  obtain ⟨j, hj⟩ := h
  refine or_iff_not_imp_left.2 fun hzw V => (IsZero.iff_id_eq_zero _).2 ?_
  have e₁ : NatTrans.app ((η ▷ F) ≫ (𝟙 A ◁ 𝟙 F)) V = z • 𝟙 (F.functor.obj V) :=
    (Category.comp_id (F.functor.map (η.app V))).trans ((congrArg F.functor.map (hη V)).trans
      ((F.functor.map_smul z (𝟙 V)).trans (congrArg (z • ·) (F.functor.map_id V))))
  have e₂ : NatTrans.app ((𝟙 F ▷ 𝟙 B) ≫ (F ◁ θ)) V = w • 𝟙 (F.functor.obj V) :=
    (Category.id_comp (θ.app (F.functor.obj V))).trans (hθ _)
  let i : F.functor.obj V ≅ F.functor.obj V :=
    { hom := j.hom.app V
      inv := j.inv.app V
      hom_inv_id := congrArg (fun t => NatTrans.app t V) j.hom_inv_id
      inv_hom_id := congrArg (fun t => NatTrans.app t V) j.inv_hom_id }
  have e₃ : (z • 𝟙 (F.functor.obj V)) ≫ i.hom = i.hom ≫ (w • 𝟙 (F.functor.obj V)) := by
    rw [← e₁, ← e₂]
    exact congrArg (fun t => NatTrans.app t V) hj
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero_iff_right (sub_ne_zero.2 hzw)] at e₃
  rw [← i.hom_inv_id, e₃, zero_comp]

/-- A map on loops, read in the homotopy categories. -/
theorem conjugate_homMk_objMap {m : ℕ} {X Y : NUpleSimplicialSpace.{u} (m + 1)} (φ : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap φ x = y) (L : (X.homSpace x x).Obj) :
    Conjugate ((hoCat.map φ).map (hoCat.homMk L))
      (hoCat.homMk (objMap (homSpaceMapOfEq φ h h) L)) := by
  subst h
  rw [hoCat.map_map_homMk, homSpaceMapOfEq_rfl]
  exact .refl _

/-- The twofold looping of a twofold space is a space of arrows between identity arrows. -/
theorem iteratedLooping_two {X : NUpleSimplicialSpace.{u} 2} (x : X.Obj) :
    iteratedLooping (n := 0) 2 X x = (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) :=
  rfl

/-- The map of twofold loopings is the map of arrows between identity arrows. -/
theorem iteratedLoopingMap_two {X Y : NUpleSimplicialSpace.{u} 2} (φ : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap φ x = y) :
    iteratedLoopingMap (n := 0) 2 φ h = homSpaceMapOfEq (homSpaceMapOfEq φ h h)
      (objMap_homSpaceMapOfEq_idHom φ h) (objMap_homSpaceMapOfEq_idHom φ h) :=
  rfl

/-- The image of an endomorphism of an identity arrow, read in the homotopy categories. -/
theorem conjugate_homMk_of_isEquivalentObj {X Y : NUpleSimplicialSpace.{u} 2} (φ : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap φ x = y)
    (L : ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).Obj)
    {ℓ : ((Y.homSpace y y).homSpace (Y.idHom y) (Y.idHom y)).Obj}
    (e : IsEquivalentObj _ (objMap (homSpaceMapOfEq (homSpaceMapOfEq φ h h)
      (objMap_homSpaceMapOfEq_idHom φ h) (objMap_homSpaceMapOfEq_idHom φ h)) L) ℓ) :
    Conjugate ((hoCat.map (homSpaceMapOfEq φ h h)).map (hoCat.homMk L)) (hoCat.homMk ℓ) := by
  rw [← hoCat.homMk_eq_of_isEquivalentObj e]
  exact conjugate_homMk_objMap _ _ _

/-- The image of a twofold loop, read in the homotopy categories. -/
theorem conjugate_of_isEquivalentObj {X Y : NUpleSimplicialSpace.{u} 2} (φ : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap φ x = y) (L : (iteratedLooping (n := 0) 2 X x).Obj)
    {ℓ : (iteratedLooping (n := 0) 2 Y y).Obj}
    (e : IsEquivalentObj _ (objMap (iteratedLoopingMap (n := 0) 2 φ h) L) ℓ) :
    Conjugate ((hoCat.map (homSpaceMapOfEq φ h h)).map (hoCat.homMk L :)) (hoCat.homMk ℓ :) := by
  dsimp only [iteratedLooping_two, iteratedLoopingMap_two] at L ℓ e
  exact conjugate_homMk_of_isEquivalentObj φ h L e

/-- A path that carries a twofold loop to another gives an endomorphism over the path whose ends are
conjugate to the two loops. -/
theorem exists_conjugate_of_isTransport {X : NUpleSimplicialSpace.{u} 2} {x y : X.Obj}
    {ℓ : (iteratedLooping (n := 0) 2 X x).Obj} {ℓ' : (iteratedLooping (n := 0) 2 X y).Obj}
    (t : IsTransport (n := 0) 2 ℓ ℓ') :
    ∃ (δ : (pathUple X).Obj) (h₀ : objMap (pathUple.ev X 0) δ = x)
      (h₁ : objMap (pathUple.ev X 1) δ = y)
      (L : hoCat.mk ((pathUple X).idHom δ) ⟶ hoCat.mk ((pathUple X).idHom δ)),
      Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) h₀ h₀)).map L) (hoCat.homMk ℓ :) ∧
        Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev X 1) h₁ h₁)).map L)
          (hoCat.homMk ℓ' :) := by
  obtain ⟨δ, h₀, h₁, L, e₀, e₁⟩ := t
  exact ⟨δ, h₀, h₁, (hoCat.homMk L :), conjugate_of_isEquivalentObj (pathUple.ev X 0) h₀ L e₀,
    conjugate_of_isEquivalentObj (pathUple.ev X 1) h₁ L e₁⟩

/-- Scalars at the ends of a path of objects that come from one loop of paths are equal, unless the
category at the second end is zero. -/
theorem eq_or_isZero_of_path {A B : CatCObj} {δ : (pathUple (K.obj (1 : ℕ))).Obj}
    (h₀ : objMap (pathUple.ev (K.obj (1 : ℕ)) 0) δ = P.obj A)
    (h₁ : objMap (pathUple.ev (K.obj (1 : ℕ)) 1) δ = P.obj B)
    {ε : hoCat ((pathUple (K.obj (1 : ℕ))).homSpace δ δ)} (L : ε ⟶ ε) {z w : ℂ} {η : 𝟙 A ⟶ 𝟙 A}
    {θ : 𝟙 B ⟶ 𝟙 B} (hη : ∀ V, η.app V = z • 𝟙 ((𝟙 A : A ⟶ A).functor.obj V))
    (hθ : ∀ V, θ.app V = w • 𝟙 ((𝟙 B : B ⟶ B).functor.obj V))
    (c₀ : Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev (K.obj (1 : ℕ)) 0) h₀ h₀)).map L)
      ((labelFunctor P A A).map η))
    (c₁ : Conjugate ((hoCat.map (homSpaceMapOfEq (pathUple.ev (K.obj (1 : ℕ)) 1) h₁ h₁)).map L)
      ((labelFunctor P B B).map θ)) :
    z = w ∨ ∀ V : B, IsZero V := by
  have hX : IsCompleteNFoldSegal (K.obj (1 : ℕ)) := P.monoidal.2 (1 : ℕ)
  have := isEquivalence_labelFunctor P A B
  have := isEquivalence_labelFunctor P B B
  have w₁ := isHorizontal_label P θ (𝟙 (𝟙 B))
  have w₂ := isHorizontal_label P (𝟙 (𝟙 B)) θ
  have e : (𝟙 (𝟙 B) ▷ 𝟙 B) ≫ (𝟙 B ◁ θ) = (θ ▷ 𝟙 B) ≫ (𝟙 B ◁ 𝟙 (𝟙 B)) := by
    simp [unitors_equal]
  rw [(labelFunctor P B B).map_id] at w₁ w₂
  rw [e] at w₂
  obtain ⟨F, k, κ, k₁, k₂, hs⟩ := exists_isHorizontal_of_path hX h₀ h₁ L c₀ c₁ w₁ w₂
  let F₀ := (labelFunctor P A B).objPreimage F
  let i : (labelFunctor P A B).obj F₀ ≅ F := (labelFunctor P A B).objObjPreimageIso F
  have l₁ := isHorizontal_label P η (𝟙 F₀)
  have l₂ := isHorizontal_label P (𝟙 F₀) θ
  rw [(labelFunctor P A B).map_id] at l₁ l₂
  have key := Conjugate.of_map (labelFunctor P A B)
    (((l₁.congr (.refl _) (.id i) (.refl _)).unique hX k₁).trans
      (k₂.unique hX (l₂.congr (.id i) (.refl _) (.refl _))))
  refine (eq_or_isZero_of_conjugate F₀ hη hθ key).imp_right fun h V => ?_
  have hF : Subsingleton (F₀ ⟶ F₀) :=
    ⟨fun s t => NatTrans.ext (funext fun V => (h V).eq_of_src _ _)⟩
  have hB := (subsingleton_end_iff (labelFunctor P B B) (.refl _)).2
    (hs ((subsingleton_end_iff (labelFunctor P A B) i).1 hF))
  exact (IsZero.iff_id_eq_zero V).2 (congrArg (fun t => NatTrans.app t V)
    (hB.elim (𝟙 (𝟙 B)) (0 : 𝟭 B.carrier ⟶ 𝟭 B.carrier)))

/-- **The number of a loop is unique**: if a path carries a loop labelled by `z` at the object of
`A` to one labelled by `w` at the object of `B`, then `z = w`, unless `B` is zero. -/
theorem eq_or_isZero_of_isTransport {A B : CatCObj}
    {ℓ : (iteratedLooping (n := 0) 2 (K.obj (1 : ℕ)) (P.obj A)).Obj}
    {ℓ' : (iteratedLooping (n := 0) 2 (K.obj (1 : ℕ)) (P.obj B)).Obj}
    (t : IsTransport (n := 0) 2 ℓ ℓ') {z w : ℂ} {η : 𝟙 A ⟶ 𝟙 A} {θ : 𝟙 B ⟶ 𝟙 B}
    (hη : ∀ V, η.app V = z • 𝟙 ((𝟙 A : A ⟶ A).functor.obj V))
    (hθ : ∀ V, θ.app V = w • 𝟙 ((𝟙 B : B ⟶ B).functor.obj V))
    {i : hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj A)) ≅ hoCat.mk (P.one (𝟙 A))}
    (hi : hoCat.homMk ℓ ≫ i.hom = i.hom ≫ hoCat.homMk (P.two η))
    {j : hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj B)) ≅ hoCat.mk (P.one (𝟙 B))}
    (hj : hoCat.homMk ℓ' ≫ j.hom = j.hom ≫ hoCat.homMk (P.two θ)) :
    z = w ∨ ∀ V : B, IsZero V := by
  obtain ⟨δ, h₀, h₁, L, c₀, c₁⟩ := exists_conjugate_of_isTransport t
  exact eq_or_isZero_of_path P h₀ h₁ L hη hθ (c₀.trans ⟨i, hi⟩) (c₁.trans ⟨j, hj⟩)

/-- A category equivalent to that of vector spaces is not zero. -/
theorem not_forall_isZero {B : CatCObj} (e : Bicategory.Equivalence catCVect B) :
    ¬ ∀ V : B, IsZero V := fun h => by
  let X : FGModuleCat.{0} ℂ := FGModuleCat.of ℂ ℂ
  have h₀ : IsZero (e.inv.functor.obj (e.hom.functor.obj X)) := e.inv.functor.map_isZero (h _)
  have h₁ : IsZero X := h₀.of_iso
    { hom := NatTrans.app e.unit.hom X
      inv := NatTrans.app e.unit.inv X
      hom_inv_id := congrArg (fun t => NatTrans.app t X) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun t => NatTrans.app t X) e.unit.inv_hom_id }
  exact one_ne_zero (α := ℂ)
    (congrArg (fun f : X ⟶ X => f.hom.hom (1 : ℂ)) (h₁.eq_of_src (𝟙 X) 0))

/-- The ends of transported loops lie in one component. -/
theorem π₀_mk_eq_of_isTransport {X : NUpleSimplicialSpace.{1} 2} {x y : X.Obj}
    {ℓ : (iteratedLooping (n := 0) 2 X x).Obj} {ℓ' : (iteratedLooping (n := 0) 2 X y).Obj}
    (t : IsTransport (n := 0) 2 ℓ ℓ') : SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨δ, rfl, rfl, -⟩ := t
  let Z := X.obj (op (zeroIndex 2))
  let d : (pathSpace Z) _⦋0⦌ := δ
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i =>
    (SSet.yonedaEquiv_symm_comp d _).trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

/-- **The number of an endomorphism at a unit object is unique.** -/
theorem eq_of_isTransport_of_isUnitObj {x : (K.obj (1 : ℕ)).Obj} (hx : TensorCat.IsUnitObj K x)
    {ℓ : (iteratedLooping (n := 0) 2 (K.obj (1 : ℕ)) x).Obj} {A B : CatCObj}
    {ℓ₁ : (iteratedLooping (n := 0) 2 (K.obj (1 : ℕ)) (P.obj A)).Obj}
    {ℓ₂ : (iteratedLooping (n := 0) 2 (K.obj (1 : ℕ)) (P.obj B)).Obj}
    (t₁ : IsTransport (n := 0) 2 ℓ ℓ₁) (t₂ : IsTransport (n := 0) 2 ℓ ℓ₂)
    {z w : ℂ} {η : 𝟙 A ⟶ 𝟙 A} {θ : 𝟙 B ⟶ 𝟙 B}
    (hη : ∀ V, η.app V = z • 𝟙 ((𝟙 A : A ⟶ A).functor.obj V))
    (hθ : ∀ V, θ.app V = w • 𝟙 ((𝟙 B : B ⟶ B).functor.obj V))
    {i : hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj A)) ≅ hoCat.mk (P.one (𝟙 A))}
    (hi : hoCat.homMk ℓ₁ ≫ i.hom = i.hom ≫ hoCat.homMk (P.two η))
    {j : hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj B)) ≅ hoCat.mk (P.one (𝟙 B))}
    (hj : hoCat.homMk ℓ₂ ≫ j.hom = j.hom ≫ hoCat.homMk (P.two θ)) : z = w := by
  have hK := P.monoidal.2 (1 : ℕ)
  have kX : ∀ M, SSet.KanComplex ((K.obj (1 : ℕ)).obj M) := fun M => hK.2.1 M.unop
  refine (eq_or_isZero_of_isTransport P ((t₁.symm kX).trans kX t₂) hη hθ hi hj).resolve_right
    fun h => ?_
  obtain ⟨-, v, hv⟩ := P.isCatC.product.2.1
  obtain ⟨-, e, he⟩ := hx
  have hve := congrArg (SSet.mapπ₀ ((K.map (SegalGamma.unitHom (1 : ℕ))).app _))
    (P.monoidal.1.π₀_mk_obj_zero_eq v e)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hve
  obtain ⟨f⟩ := P.isCatC.obj_equiv_iff.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).2
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 hv).symm.trans (hve.trans
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 he).trans
        (π₀_mk_eq_of_isTransport t₂)))))
  exact not_forall_isZero f h

end Number

end FurtherProofs.TVRT
