import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Functors

/-!
# Vertical squares of equivalences

A transformation of strict 2-functors with equivalences as components is a 2-functor to the
equivalences.  A square between equivalences is *vertical* when its sides are identities.  Such
squares compose, have inverses, can be tensored, and may be exchanged with every other square next
to them.

## Main definitions

* `FurtherNotions.PathGray.transFun`: a transformation as a 2-functor to the equivalences.
* `FurtherNotions.PathGray.IsVertical`: the sides of a square are identities.

## Main results

* `FurtherNotions.PathGray.IsVertical.exists_inv`: vertical squares have inverses.
* `FurtherNotions.PathGray.IsVertical.rightHom_comp_leftHom`: vertical squares may be exchanged with
  squares next to them.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification
open ShortProofs.WeakEquivalence (toPseudofunctor)

variable {k : Type w} [Field k]

section Trans

variable {B C : LinearTwoCat.{w, u} k} {f g : B → C} {F : LinearTwoFun B C f}
  {G : LinearTwoFun B C g} (θ : Pseudofunctor.StrongTrans (toPseudofunctor F) (toPseudofunctor G))
  (h : ∀ x, IsEquivalence (θ.app x))

/-- The component of a transformation at an object, as an equivalence. -/
@[simps]
def transObj (x : B) : Path C := ⟨f x, g x, θ.app x, h x⟩

/-- A transformation of strict 2-functors with equivalences as components, as a 2-functor to the
equivalences. -/
def transFun : LinearTwoFun B (pathTwoCat C) (transObj θ h) where
  map x y :=
    { obj := fun p => ⟨(F.map x y).obj p, (G.map x y).obj p, θ.naturality p⟩
      map := fun η => Path.Hom.homMk ((F.map x y).map η) ((G.map x y).map η)
        (θ.naturality_naturality η)
      map_id := fun _ => Path.Hom.hom_ext ((F.map x y).map_id _) ((G.map x y).map_id _)
      map_comp := fun _ _ => Path.Hom.hom_ext ((F.map x y).map_comp _ _)
        ((G.map x y).map_comp _ _) }
  linear x y := by
    have h₁ := F.linear x y
    have h₂ := G.linear x y
    have := h₁.1
    have := h₁.2
    have := h₂.1
    have := h₂.2
    exact ⟨⟨Path.Hom.hom_ext (F.map x y).map_add (G.map x y).map_add⟩,
      ⟨fun η r => Path.Hom.hom_ext ((F.map x y).map_smul _ _) ((G.map x y).map_smul _ _)⟩⟩
  map_id x := Path.Hom.ext_legsComm (θ.naturality_id x).symm (F.map_id x) (G.map_id x) rfl rfl
  map_comp p q := Path.Hom.ext_legsComm (θ.naturality_comp p q).symm (F.map_comp p q)
    (G.map_comp p q) rfl rfl
  map_whiskerLeft p _ _ η := eq_conj _ _ (cell_map_whiskerLeft F p η) (cell_map_whiskerLeft G p η)
  map_whiskerRight η q := eq_conj _ _ (cell_map_whiskerRight F η q) (cell_map_whiskerRight G η q)

end Trans

section Vertical

variable {B : LinearTwoCat.{w, u} k} {x y z : Path B}

/-- A square between identities pasted with its inverse. -/
theorem legsComm_inv_right {B : Type*} [Bicategory B] [Strict B] {a b : B} {f g : a ⟶ b}
    (i : 𝟙 a ≫ g ≅ f ≫ 𝟙 b) :
    LegsComm (sqVPaste i (λ_ f ≪≫ (ρ_ f).symm ≪≫ i.symm ≪≫ λ_ g ≪≫ (ρ_ g).symm))
      (λ_ f ≪≫ (ρ_ f).symm) (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom := by
  apply eq_of_cell
  simp [sqVPaste, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  rw [← cell_comp_eq, i.inv_hom_id]
  simp

/-- The inverse of a square between identities pasted with it. -/
theorem legsComm_inv_left {B : Type*} [Bicategory B] [Strict B] {a b : B} {f g : a ⟶ b}
    (i : 𝟙 a ≫ g ≅ f ≫ 𝟙 b) :
    LegsComm (sqVPaste (λ_ f ≪≫ (ρ_ f).symm ≪≫ i.symm ≪≫ λ_ g ≪≫ (ρ_ g).symm) i)
      (λ_ g ≪≫ (ρ_ g).symm) (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom := by
  apply eq_of_cell
  simp [sqVPaste, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  rw [← cell_comp_eq, i.hom_inv_id]
  simp

/-- A square is *vertical* when its sides are identities. -/
def IsVertical (a : x ⟶ y) : Prop :=
  arr (Path.Hom.src a) = idArr x.src ∧ arr (Path.Hom.tgt a) = idArr x.tgt

/-- A composite with an identity is the other factor. -/
theorem arr_comp_of_eq_id {B : Type*} [Bicategory B] [Strict B] {a b c : B} {p : a ⟶ b} {q : b ⟶ c}
    (h : arr p = idArr a) : arr (p ≫ q) = arr q := by
  cases h; exact congrArg arr (Strict.id_comp q)

theorem IsVertical.comp {a : x ⟶ y} {b : y ⟶ z} (ha : IsVertical a) (hb : IsVertical b) :
    IsVertical (a ≫ b) :=
  ⟨(arr_comp_of_eq_id ha.1).trans (hb.1.trans (congrArg (fun p => idArr p.right) ha.1)),
    (arr_comp_of_eq_id ha.2).trans (hb.2.trans (congrArg (fun p => idArr p.right) ha.2))⟩

theorem IsVertical.exists_inv {a : x ⟶ y} (ha : IsVertical a) :
    ∃ b : y ⟶ x, IsVertical b ∧ a ≫ b = 𝟙 x ∧ b ≫ a = 𝟙 y := by
  obtain ⟨x₀, x₁, f, hf⟩ := x
  obtain ⟨y₀, y₁, g, hg⟩ := y
  obtain ⟨s, t, i⟩ := a
  obtain ⟨h₁, h₂⟩ := ha
  cases h₁
  cases h₂
  refine ⟨⟨𝟙 x₀, 𝟙 x₁, λ_ f ≪≫ (ρ_ f).symm ≪≫ i.symm ≪≫ λ_ g ≪≫ (ρ_ g).symm⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact Path.Hom.ext_legsComm (σ := (λ_ (𝟙 x₀)).hom) (τ := (λ_ (𝟙 x₁)).hom)
      (legsComm_inv_right i) (Strict.id_comp _) (Strict.id_comp _)
      (congrArg Iso.hom (Strict.leftUnitor_eqToIso _))
      (congrArg Iso.hom (Strict.leftUnitor_eqToIso _))
  · exact Path.Hom.ext_legsComm (σ := (λ_ (𝟙 x₀)).hom) (τ := (λ_ (𝟙 x₁)).hom)
      (legsComm_inv_left i) (Strict.id_comp _) (Strict.id_comp _)
      (congrArg Iso.hom (Strict.leftUnitor_eqToIso _))
      (congrArg Iso.hom (Strict.leftUnitor_eqToIso _))

/-- The inverse of a vertical square. -/
noncomputable def IsVertical.inv {a : x ⟶ y} (ha : IsVertical a) : y ⟶ x := ha.exists_inv.choose

theorem IsVertical.inv_vertical {a : x ⟶ y} (ha : IsVertical a) : IsVertical ha.inv :=
  ha.exists_inv.choose_spec.1

theorem IsVertical.comp_inv {a : x ⟶ y} (ha : IsVertical a) : a ≫ ha.inv = 𝟙 x :=
  ha.exists_inv.choose_spec.2.1

theorem IsVertical.inv_comp {a : x ⟶ y} (ha : IsVertical a) : ha.inv ≫ a = 𝟙 y :=
  ha.exists_inv.choose_spec.2.2

/-- Whiskering with identities changes nothing. -/
theorem cell_whiskerRight_whiskerLeft {B : LinearTwoCat.{w, u} k} {a b c d : B} {p : a ⟶ b}
    {q : c ⟶ d} {r r' : b ⟶ c} (hp : arr p = idArr a) (hq : arr q = idArr c) (η : r ⟶ r') :
    cell ((p ◁ η) ▷ q) = cell η := by
  rw [cell_whiskerRight_eq, cell_whiskerLeft_eq, hp, hq, lwhisker_id, rwhisker_id]

/-- A 2-morphism without its ends that is an identity is a transport. -/
theorem exists_eq_eqToHom {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} {η : f ⟶ g}
    {p : Quiver.Total B} (h : cell η = idCell p) : ∃ e : f = g, η = eqToHom e := by
  obtain ⟨_, _, _⟩ := p
  cases h
  exact ⟨rfl, rfl⟩

end Vertical

section Gray

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}

/-- Tensoring a vertical square on the left. -/
theorem IsVertical.left (c : Path (D.hom i j)) {x y : Path (D.hom j l)} {a : x ⟶ y}
    (ha : IsVertical a) : IsVertical (leftHom c a) :=
  ⟨(congrArg (leftArr D c.src) ha.1).trans (leftArr_id D _ _),
    (congrArg (leftArr D c.tgt) ha.2).trans (leftArr_id D _ _)⟩

/-- Tensoring a vertical square on the right. -/
theorem IsVertical.right (c : Path (D.hom j l)) {x y : Path (D.hom i j)} {a : x ⟶ y}
    (ha : IsVertical a) : IsVertical (rightHom c a) :=
  ⟨(congrArg (rightArr D c.src) ha.1).trans (rightArr_id D _ _),
    (congrArg (rightArr D c.tgt) ha.2).trans (rightArr_id D _ _)⟩

/-- The interchange with an identity is a transport. -/
theorem exists_interchange_eq_left {a a' : D.hom i j} {b b' : D.hom j l} {f : a ⟶ a'}
    (hf : arr f = idArr a) (g : b ⟶ b') : ∃ e, (D.interchange f g).hom = eqToHom e :=
  exists_eq_eqToHom ((congrArg (cross D · (arr g)) hf).trans (cross_id_left D a g))

/-- The interchange with an identity is a transport. -/
theorem exists_interchange_eq_right {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') {g : b ⟶ b'}
    (hg : arr g = idArr b) : ∃ e, (D.interchange f g).hom = eqToHom e :=
  exists_eq_eqToHom ((congrArg (cross D (arr f) ·) hg).trans (cross_id_right D f b))

/-- Squares side by side may be exchanged when the first one is vertical. -/
theorem IsVertical.rightHom_comp_leftHom {x x' : Path (D.hom i j)} {y y' : Path (D.hom j l)}
    {a : x ⟶ x'} (ha : IsVertical a) (b : y ⟶ y') :
    rightHom y a ≫ leftHom x' b = leftHom x b ≫ rightHom y' a := by
  obtain ⟨e, he⟩ := exists_interchange_eq_left ha.1 b.src
  obtain ⟨e', he'⟩ := exists_interchange_eq_left ha.2 b.tgt
  exact Path.Hom.ext_legsComm (interchangePath a b).hom.2 e e' he he'

/-- Squares side by side may be exchanged when the second one is vertical. -/
theorem IsVertical.rightHom_comp_leftHom' {x x' : Path (D.hom i j)} {y y' : Path (D.hom j l)}
    (a : x ⟶ x') {b : y ⟶ y'} (hb : IsVertical b) :
    rightHom y a ≫ leftHom x' b = leftHom x b ≫ rightHom y' a := by
  obtain ⟨e, he⟩ := exists_interchange_eq_right a.src hb.1
  obtain ⟨e', he'⟩ := exists_interchange_eq_right a.tgt hb.2
  exact Path.Hom.ext_legsComm (interchangePath a b).hom.2 e e' he he'

end Gray

end FurtherNotions.PathGray
