/-
Monads split by adjunctions with split counits, and their images.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Finite
import Canon.Lemmas.CategoryTheory.Bicategory.AdjunctionMonad

/-!
# Splittings of monads and their images

A 2-morphism `m : t ≫ t ⟶ t` is split through an object `c` when an adjunction with `c` whose
counit has a section has `t` as monad, `m` being the multiplication. The unit needs no condition:
it is determined by the multiplication. Such splittings pass along pseudofunctors, componentwise
to products and back along transformations at equivalences, and two splittings of one monad in a
linear bicategory with finite semisimple hom categories give equivalent objects.

## Main definitions and results

* `HigherFusion.SplitsThrough`: splittings.
* `HigherFusion.SplitsThrough.map`, `HigherFusion.SplitsThrough.prod`,
  `HigherFusion.SplitsThrough.of_natural`: how they pass to images.
* `HigherFusion.SplitsThrough.nonempty_equivalence`: uniqueness of the object.
* `HigherFusion.mapMonad`, `HigherFusion.mapSection`: the image of a separable monad.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The image of a multiplication under a pseudofunctor. -/
def mapMul (F : B ⥤ᵖ C) {a : B} {t : a ⟶ a} (m : t ≫ t ⟶ t) :
    F.map t ≫ F.map t ⟶ F.map t :=
  (F.mapComp t t).inv ≫ F.map₂ m

/-- Through `c` there is an adjunction with split counit whose monad is `t`, with `m` as
multiplication. -/
def SplitsThrough {a : B} (t : a ⟶ a) (m : t ≫ t ⟶ t) (c : B) : Prop :=
  ∃ (l : a ⟶ c) (r : c ⟶ a) (adj : Bicategory.Adjunction l r),
    (∃ s : 𝟙 c ⟶ r ≫ l, s ≫ adj.counit = 𝟙 (𝟙 c)) ∧
      ∃ ψ : l ≫ r ≅ t, adjunctionMul adj ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ t ◁ ψ.hom ≫ m

section Map

/-- The image of an inverse associator. -/
theorem map₂_associator_inv' (F : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv = (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫
        (F.mapComp (f ≫ g) h).inv := by
  rw [F.mapComp_assoc_left_inv]
  simp

variable (F : B ⥤ᵖ C) {a c : B} {l : a ⟶ c} {r : c ⟶ a} (adj : Bicategory.Adjunction l r)

/-- The image of an adjunction. -/
def mapAdjunction : Bicategory.Adjunction (F.map l) (F.map r) where
  unit := (F.mapId a).inv ≫ F.map₂ adj.unit ≫ (F.mapComp l r).hom
  counit := (F.mapComp r l).inv ≫ F.map₂ adj.counit ≫ (F.mapId c).hom
  left_triangle := by
    have h : adj.unit ▷ l ≫ (α_ l r l).hom ≫ l ◁ adj.counit ≫ (ρ_ l).hom = (λ_ l).hom := by
      calc _ = leftZigzag adj.unit adj.counit ≫ (ρ_ l).hom := by rw [leftZigzag]; bicategory
        _ = _ := by rw [adj.left_triangle]; simp
    have h' := congrArg F.map₂ h
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
      F.map₂_associator, F.map₂_left_unitor, F.map₂_right_unitor, Category.assoc,
      Iso.inv_hom_id_assoc, cancel_epi] at h'
    calc _ = ((F.mapId a).inv ≫ F.map₂ adj.unit ≫ (F.mapComp l r).hom) ▷ F.map l ≫
          (α_ _ _ _).hom ≫ F.map l ◁ ((F.mapComp r l).inv ≫ F.map₂ adj.counit ≫
            (F.mapId c).hom) := by rw [leftZigzag]; bicategory
      _ = _ := by
        simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
          ← cancel_mono (ρ_ (F.map l)).hom, Iso.inv_hom_id, Category.comp_id, h',
          inv_hom_whiskerRight_assoc]
  right_triangle := by
    have h : r ◁ adj.unit ≫ (α_ r l r).inv ≫ adj.counit ▷ r ≫ (λ_ r).hom = (ρ_ r).hom := by
      calc _ = rightZigzag adj.unit adj.counit ≫ (λ_ r).hom := by rw [rightZigzag]; bicategory
        _ = _ := by rw [adj.right_triangle]; simp
    have h' := congrArg F.map₂ h
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
      F.map₂_left_unitor, F.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% map₂_associator_inv' F r l r, cancel_epi] at h'
    calc _ = F.map r ◁ ((F.mapId a).inv ≫ F.map₂ adj.unit ≫ (F.mapComp l r).hom) ≫
          (α_ _ _ _).inv ≫ ((F.mapComp r l).inv ≫ F.map₂ adj.counit ≫
            (F.mapId c).hom) ▷ F.map r := by rw [rightZigzag]; bicategory
      _ = _ := by
        simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
          ← cancel_mono (λ_ (F.map r)).hom, Iso.inv_hom_id, Category.comp_id, h',
          whiskerLeft_inv_hom_assoc]

/-- The monad of the image of an adjunction has the image multiplication. -/
theorem map_adjunctionMul :
    adjunctionMul (mapAdjunction F adj) =
      (F.mapComp l r).inv ▷ (F.map l ≫ F.map r) ≫ F.map (l ≫ r) ◁ (F.mapComp l r).inv ≫
        mapMul F (adjunctionMul adj) ≫ (F.mapComp l r).hom := by
  rw [← whisker_exchange_assoc, mapMul]
  simp [adjunctionMul, mapAdjunction, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator, F.map₂_left_unitor, map₂_associator_inv']

end Map

variable (F : B ⥤ᵖ C)

/-- Splittings pass along pseudofunctors. -/
theorem SplitsThrough.map {a c : B} {t : a ⟶ a} {m : t ≫ t ⟶ t} (h : SplitsThrough t m c) :
    SplitsThrough (F.map t) (mapMul F m) (F.obj c) := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  refine ⟨F.map l, F.map r, mapAdjunction F adj,
    ⟨(F.mapId c).inv ≫ F.map₂ s ≫ (F.mapComp r l).hom, ?_⟩,
    (F.mapComp l r).symm ≪≫ F.map₂Iso ψ, ?_⟩
  · change _ ≫ (F.mapComp r l).inv ≫ F.map₂ adj.counit ≫ (F.mapId c).hom = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← F.map₂_comp_assoc, hs]
    simp
  · have h' := congrArg F.map₂ hψ
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
      Category.assoc, Iso.inv_hom_id_assoc] at h'
    rw [map_adjunctionMul]
    simp only [mapMul, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, h', Iso.inv_hom_id_assoc, comp_whiskerRight,
      Bicategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc (F.map₂ ψ.hom) (F.mapComp l r).inv]

/-- The image under a composite of a multiplication is the image of the image. -/
theorem mapMul_comp {D : Type*} [Bicategory D] (G : C ⥤ᵖ D) {a : B} {t : a ⟶ a}
    (m : t ≫ t ⟶ t) : mapMul (F.comp G) m = mapMul G (mapMul F m) := by
  change ((G.map₂Iso (F.mapComp t t) ≪≫ G.mapComp (F.map t) (F.map t)).inv ≫
    G.map₂ (F.map₂ m)) = _
  simp [mapMul]

/-- Splittings pass componentwise to products. -/
theorem SplitsThrough.prod {a c : B} {a' c' : C} {t : a ⟶ a} {m : t ≫ t ⟶ t} {t' : a' ⟶ a'}
    {m' : t' ≫ t' ⟶ t'} (h : SplitsThrough t m c) (h' : SplitsThrough t' m' c') :
    SplitsThrough (B := B × C) (t ×ₘ t') (m ×ₘ m') (c, c') := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  obtain ⟨l', r', adj', ⟨s', hs'⟩, ψ', hψ'⟩ := h'
  exact ⟨l ×ₘ l', r ×ₘ r',
    { unit := adj.unit ×ₘ adj'.unit
      counit := adj.counit ×ₘ adj'.counit
      left_triangle := Prod.ext adj.left_triangle adj'.left_triangle
      right_triangle := Prod.ext adj.right_triangle adj'.right_triangle },
    ⟨s ×ₘ s', Prod.ext hs hs'⟩, Iso.prod ψ ψ', Prod.ext hψ hψ'⟩

/-- Splittings pass along isomorphisms that respect the multiplications. -/
theorem SplitsThrough.of_iso {a c : B} {t t' : a ⟶ a} {m : t ≫ t ⟶ t} {m' : t' ≫ t' ⟶ t'}
    (φ : t ≅ t') (hφ : m ≫ φ.hom = φ.hom ▷ t ≫ t' ◁ φ.hom ≫ m') (h : SplitsThrough t m c) :
    SplitsThrough t' m' c := by
  obtain ⟨l, r, adj, hs, ψ, hψ⟩ := h
  refine ⟨l, r, adj, hs, ψ ≪≫ φ, ?_⟩
  rw [Iso.trans_hom, reassoc_of% hψ, hφ]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc]

/-- A monad conjugated by an adjunction with split counit is split through the same object. -/
theorem SplitsThrough.conj {a a' c : B} {t : a ⟶ a} {m : t ≫ t ⟶ t} {u : a' ⟶ a} {v : a ⟶ a'}
    (adj₀ : Bicategory.Adjunction u v) {s₀ : 𝟙 a ⟶ v ≫ u} (hs₀ : s₀ ≫ adj₀.counit = 𝟙 (𝟙 a))
    (h : SplitsThrough t m c) :
    SplitsThrough (u ≫ t ≫ v)
      (𝟙 _ ⊗≫ (u ≫ t) ◁ adj₀.counit ▷ (t ≫ v) ⊗≫ u ◁ m ▷ v ⊗≫ 𝟙 _) c := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  refine ⟨u ≫ l, r ≫ v, adj₀.comp adj,
    ⟨s ⊗≫ r ◁ s₀ ▷ l ⊗≫ 𝟙 _, ?_⟩,
    α_ u l (r ≫ v) ≪≫ whiskerLeftIso u ((α_ l r v).symm ≪≫ whiskerRightIso ψ v), ?_⟩
  · calc _ = s ⊗≫ r ◁ (s₀ ≫ adj₀.counit) ▷ l ⊗≫ adj.counit := by
          simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]; bicategory
      _ = s ≫ adj.counit := by rw [hs₀]; bicategory
      _ = _ := hs
  · calc _ = 𝟙 _ ⊗≫ (u ≫ l ≫ r) ◁ adj₀.counit ▷ (l ≫ r ≫ v) ⊗≫
            u ◁ (adjunctionMul adj ≫ ψ.hom) ▷ v ⊗≫ 𝟙 _ := by
          simp only [adjunctionMul, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
          simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ u ◁ ((l ≫ r) ◁ (adj₀.counit ▷ (l ≫ r)) ≫
            ψ.hom ▷ (𝟙 a ≫ l ≫ r)) ▷ v ⊗≫ u ◁ (t ◁ ψ.hom ≫ m) ▷ v ⊗≫ 𝟙 _ := by
          rw [hψ]; bicategory
      _ = 𝟙 _ ⊗≫ u ◁ ψ.hom ▷ (v ≫ u ≫ l ≫ r ≫ v) ⊗≫
            (u ≫ t) ◁ (adj₀.counit ▷ (l ≫ r) ≫ 𝟙 a ◁ ψ.hom) ▷ v ⊗≫ u ◁ m ▷ v ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by
          rw [← whisker_exchange]
          simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory

/-- Splittings pass back along an equivalence that intertwines two multiplications. -/
theorem SplitsThrough.of_natural {a a' c : B} {t : a ⟶ a} {m : t ≫ t ⟶ t} {t' : a' ⟶ a'}
    {m' : t' ≫ t' ⟶ t'} (e : Bicategory.Equivalence a' a) (n : t' ≫ e.hom ≅ e.hom ≫ t)
    (hn : m' ▷ e.hom ≫ n.hom = (α_ t' t' e.hom).hom ≫ t' ◁ n.hom ≫ (α_ t' e.hom t).inv ≫
      n.hom ▷ t ≫ (α_ e.hom t t).hom ≫ e.hom ◁ m)
    (h : SplitsThrough t m c) : SplitsThrough t' m' c := by
  let adj₀ : Bicategory.Adjunction e.hom e.inv :=
    { unit := e.unit.hom
      counit := e.counit.hom
      left_triangle := e.left_triangle_hom
      right_triangle := e.right_triangle_hom }
  let φ : t' ≅ e.hom ≫ t ≫ e.inv := (ρ_ t').symm ≪≫ whiskerLeftIso t' e.unit ≪≫
    (α_ t' e.hom e.inv).symm ≪≫ whiskerRightIso n e.inv ≪≫ α_ e.hom t e.inv
  refine (h.conj adj₀ (Iso.inv_hom_id e.counit)).of_iso φ.symm ?_
  have key : φ.hom ▷ t' ≫ (e.hom ≫ t ≫ e.inv) ◁ φ.hom ≫
      (𝟙 _ ⊗≫ (e.hom ≫ t) ◁ e.counit.hom ▷ (t ≫ e.inv) ⊗≫ e.hom ◁ m ▷ e.inv ⊗≫ 𝟙 _) =
      m' ≫ φ.hom := by
    calc _ = 𝟙 _ ⊗≫ t' ◁ e.unit.hom ▷ t' ⊗≫
          (n.hom ▷ (e.inv ≫ t') ≫ (e.hom ≫ t) ◁ e.inv ◁ φ.hom) ⊗≫
            (e.hom ≫ t) ◁ e.counit.hom ▷ (t ≫ e.inv) ⊗≫ e.hom ◁ m ▷ e.inv ⊗≫ 𝟙 _ := by
          simp only [φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ t' ◁ (e.unit.hom ▷ t' ≫ (e.hom ≫ e.inv) ◁ φ.hom) ⊗≫
            (n.hom ▷ (e.inv ≫ e.hom) ≫ (e.hom ≫ t) ◁ e.counit.hom) ▷ (t ≫ e.inv) ⊗≫
              e.hom ◁ m ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange n.hom]
          simp only [φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ t' ◁ φ.hom ⊗≫
            t' ◁ leftZigzag e.unit.hom e.counit.hom ▷ (t ≫ e.inv) ⊗≫
              n.hom ▷ (t ≫ e.inv) ⊗≫ e.hom ◁ m ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange e.unit.hom, ← whisker_exchange n.hom, leftZigzag]
          simp only [φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ t' ◁ t' ◁ e.unit.hom ⊗≫ ((α_ t' t' e.hom).hom ≫ t' ◁ n.hom ≫
            (α_ t' e.hom t).inv ≫ n.hom ▷ t ≫ (α_ e.hom t t).hom ≫ e.hom ◁ m) ▷ e.inv ⊗≫
              𝟙 _ := by
          rw [e.left_triangle_hom]
          simp only [φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ ((t' ≫ t') ◁ e.unit.hom ≫ m' ▷ (e.hom ≫ e.inv)) ⊗≫
            n.hom ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [← hn]; bicategory
      _ = _ := by
          rw [whisker_exchange]
          simp only [φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
  rw [Iso.symm_hom, ← cancel_epi (φ.hom ▷ t' ≫ (e.hom ≫ t ≫ e.inv) ◁ φ.hom)]
  simp only [Category.assoc]
  rw [reassoc_of% key, Iso.hom_inv_id, Category.comp_id, whisker_exchange_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
  simp [← comp_whiskerRight_assoc]

section Trans

open scoped Pseudofunctor.StrongTrans

variable {F} {G : B ⥤ᵖ C}

/-- Splittings of images pass back along a transformation at an equivalence. -/
theorem SplitsThrough.of_trans (θ : F ⟶ G) {a : B} {c : C} {t : a ⟶ a} {m : t ≫ t ⟶ t}
    (hθ : Bicategory.IsEquivalence (θ.app a))
    (h : SplitsThrough (G.map t) (mapMul G m) c) : SplitsThrough (F.map t) (mapMul F m) c := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hθ
  refine h.of_natural (Bicategory.Equivalence.mkOfAdjointifyCounit η ε) (θ.naturality t) ?_
  change mapMul F m ▷ θ.app a ≫ (θ.naturality t).hom =
    (α_ (F.map t) (F.map t) (θ.app a)).hom ≫ F.map t ◁ (θ.naturality t).hom ≫
      (α_ (F.map t) (θ.app a) (G.map t)).inv ≫ (θ.naturality t).hom ▷ G.map t ≫
        (α_ (θ.app a) (G.map t) (G.map t)).hom ≫ θ.app a ◁ mapMul G m
  rw [mapMul, comp_whiskerRight, Category.assoc, θ.naturality_naturality,
    ← cancel_epi ((F.mapComp t t).hom ▷ θ.app a), hom_inv_whiskerRight_assoc]
  have h' := θ.naturality_comp t t
  simp only [mapMul, Bicategory.whiskerLeft_comp]
  rw [← reassoc_of% h']
  simp

/-- The components of an equivalence of pseudofunctors are equivalences. -/
theorem isEquivalence_app (e : Bicategory.Equivalence F G) (a : B) :
    Bicategory.IsEquivalence (e.hom.app a) ∧ Bicategory.IsEquivalence (e.inv.app a) := by
  let η : 𝟙 (F.obj a) ≅ e.hom.app a ≫ e.inv.app a :=
    { hom := e.unit.hom.as.app a
      inv := e.unit.inv.as.app a
      hom_inv_id := congrArg (fun x => x.as.app a) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun x => x.as.app a) e.unit.inv_hom_id }
  let ε : e.inv.app a ≫ e.hom.app a ≅ 𝟙 (G.obj a) :=
    { hom := e.counit.hom.as.app a
      inv := e.counit.inv.as.app a
      hom_inv_id := congrArg (fun x => x.as.app a) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun x => x.as.app a) e.counit.inv_hom_id }
  exact ⟨⟨_, ⟨η⟩, ⟨ε⟩⟩, ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩⟩

end Trans

section Monad

variable {a : B} (p : a ⟶ a) [MonObj p]

/-- The image of a monad is a monad. -/
@[reducible]
def mapMonad : MonObj (F.map p) where
  one := (F.mapId a).inv ≫ F.map₂ (monadUnit p)
  mul := mapMul F (monadMul p)
  one_mul := by
    have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
    have h' := congrArg F.map₂ h
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_left_unitor,
      Category.assoc, cancel_epi] at h'
    change ((F.mapId a).inv ≫ F.map₂ (monadUnit p)) ▷ F.map p ≫ mapMul F (monadMul p) =
      (λ_ (F.map p)).hom
    rw [comp_whiskerRight, Category.assoc, mapMul, h', inv_hom_whiskerRight_assoc]
  mul_one := by
    have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
    have h' := congrArg F.map₂ h
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_right_unitor,
      Category.assoc, cancel_epi] at h'
    change F.map p ◁ ((F.mapId a).inv ≫ F.map₂ (monadUnit p)) ≫ mapMul F (monadMul p) =
      (ρ_ (F.map p)).hom
    rw [Bicategory.whiskerLeft_comp, Category.assoc, mapMul, h', whiskerLeft_inv_hom_assoc]
  mul_assoc := by
    have h : monadMul p ▷ p ≫ monadMul p = (α_ p p p).hom ≫ p ◁ monadMul p ≫ monadMul p :=
      MonObj.mul_assoc p
    have h' := congrArg F.map₂ h
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
      F.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc, cancel_epi] at h'
    change mapMul F (monadMul p) ▷ F.map p ≫ mapMul F (monadMul p) =
      (α_ (F.map p) (F.map p) (F.map p)).hom ≫ F.map p ◁ mapMul F (monadMul p) ≫
        mapMul F (monadMul p)
    simp only [mapMul, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← cancel_epi ((F.mapComp p p).hom ▷ F.map p), hom_inv_whiskerRight_assoc, h']

/-- The image of a separable monad is separable. -/
theorem mapSection (Δ : SeparabilitySection p) :
    letI := mapMonad F p
    Nonempty (SeparabilitySection (F.map p)) := by
  let _ := mapMonad F p
  refine ⟨⟨F.map₂ Δ.sec ≫ (F.mapComp p p).hom, ?_, ?_, ?_⟩⟩
  · change _ ≫ (F.mapComp p p).inv ≫ F.map₂ (monadMul p) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map₂_comp, Δ.sec_mul, F.map₂_id]
  · have h := congrArg F.map₂ Δ.mul_sec_dom
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
      map₂_associator_inv', Category.assoc, Iso.inv_hom_id_assoc] at h
    change mapMul F (monadMul p) ≫ _ = _ ◁ _ ≫ _ ≫ mapMul F (monadMul p) ▷ _
    simp only [mapMul, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h]
    simp
  · have h := congrArg F.map₂ Δ.mul_sec_cod
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
      F.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc] at h
    change mapMul F (monadMul p) ≫ _ = _ ▷ _ ≫ _ ≫ _ ◁ mapMul F (monadMul p)
    simp only [mapMul, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h]
    simp

end Monad

section Uniqueness

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- Two objects through which one monad splits are equivalent. -/
theorem SplitsThrough.nonempty_equivalence
    (hB : ∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b)) {a c c' : B} {t : a ⟶ a}
    {m : t ≫ t ⟶ t} (h : SplitsThrough t m c) (h' : SplitsThrough t m c') :
    Nonempty (Bicategory.Equivalence c c') := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  obtain ⟨l', r', adj', ⟨s', hs'⟩, ψ', hψ'⟩ := h'
  let e : (adjunctionAlgebra adj').X ≅ (adjunctionAlgebra adj).X :=
    { hom := ψ'.hom ≫ ψ.inv
      inv := ψ.hom ≫ ψ'.inv
      hom_inv_id := by change (ψ'.hom ≫ ψ.inv) ≫ ψ.hom ≫ ψ'.inv = 𝟙 (l' ≫ r'); simp
      inv_hom_id := by change (ψ.hom ≫ ψ'.inv) ≫ ψ'.hom ≫ ψ.inv = 𝟙 (l ≫ r); simp }
  have hmul : adjunctionMul adj' ≫ ψ'.hom ≫ ψ.inv =
      ((l' ≫ r') ◁ (ψ'.hom ≫ ψ.inv) ≫ (ψ'.hom ≫ ψ.inv) ▷ (l ≫ r)) ≫ adjunctionMul adj := by
    rw [reassoc_of% hψ', ← cancel_mono ψ.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hψ, Bicategory.whiskerLeft_comp,
      comp_whiskerRight]
    rw [← comp_whiskerRight_assoc ψ.inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    simp only [← whisker_exchange_assoc ψ'.hom]
    simp [← Bicategory.whiskerLeft_comp_assoc]
  have hone : adj'.unit ≫ ψ'.hom ≫ ψ.inv = adj.unit :=
    MonObj.one_comp_hom_of_mul_comp_hom e (by
      rw [MonoidalCategory.tensorHom_def]; exact hmul)
  obtain ⟨S, hS⟩ := exists_monadSplitting_of_iso adj (Iso.refl (adjunctionAlgebra adj))
  obtain ⟨S', hS'⟩ := exists_monadSplitting_of_iso adj'
    (Mon.mkIso e hone hmul : adjunctionAlgebra adj' ≅ adjunctionAlgebra adj)
  exact nonempty_equivalence_of_monadSplitting hB
    (isSeparableAlgebra_adjunctionAlgebra adj hs) S S' (sec := s) (sec' := s')
    (by rw [hS]; exact hs) (by rw [hS']; exact hs')

end Uniqueness

end HigherFusion
