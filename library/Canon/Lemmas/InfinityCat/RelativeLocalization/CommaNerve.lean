import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor

/-!
# The nerve of a comma category as a relative nerve

For a functor `p : D ⥤ I` the nerve of the comma category of `p` over the identity of `I` is the
nerve of `I` relative to the diagram of nerves of the categories `p ↓ i` (Lurie, *Higher topos
theory*, 3.2.5).

## Main definitions

* `InfinityCat.RelativeLocalization.overNerves p`: the diagram of nerves.
* `InfinityCat.RelativeLocalization.commaNerveIso p`: the isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {D I : Type u} [SmallCategory D] [SmallCategory I] (p : D ⥤ I)

/-- The nerves of the categories over the objects of `I`. -/
abbrev overNerves : I ⥤ SSet.{u} :=
  CostructuredArrow.functor p ⋙ nerveFunctor

variable {p}

/-- A chain in the comma category as a chain over the last object of its base. -/
def overChain {n : ℕ} (c : ComposableArrows (Comma p (𝟭 I)) n) {i : I}
    (u : (c.obj (Fin.last n)).right ⟶ i) : ComposableArrows (CostructuredArrow p i) n where
  obj a := CostructuredArrow.mk ((c.obj a).hom ≫ (c.map (homOfLE (Fin.le_last a))).right ≫ u)
  map {a b} g := CostructuredArrow.homMk (c.map g).left (by
    have h := (c.map g).w
    simp only [Functor.id_map] at h
    dsimp
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc (c.map g).right, ← Comma.comp_right,
      ← c.map_comp]
    rfl)

/-- The projection of the nerve of the comma category to the nerve of the base. -/
abbrev commaProj (p : D ⥤ I) : nerve (Comma p (𝟭 I)) ⟶ nerve I :=
  nerveMap.{u, u} (Comma.snd p (𝟭 I))

/-- Chains over an object are equal when their objects and their underlying chains are. -/
theorem chain_ext {i : I} {m : ℕ} {T T' : ComposableArrows (CostructuredArrow p i) m}
    (h : ∀ a, T.obj a = T'.obj a)
    (h' : T ⋙ CostructuredArrow.proj p i = T' ⋙ CostructuredArrow.proj p i) : T = T' := by
  refine CategoryTheory.Functor.ext h fun a b g => CostructuredArrow.hom_ext _ _ ?_
  rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left,
    CostructuredArrow.eqToHom_left]
  exact Functor.congr_hom h' g

/-- Objects of the comma category are equal when their components are. -/
theorem commaObj_ext {X Y : Comma p (𝟭 I)} (hl : X.left = Y.left) (hr : X.right = Y.right)
    (hh : p.map (eqToHom hl) ≫ Y.hom = X.hom ≫ eqToHom hr) : X = Y := by
  obtain ⟨l, r, f⟩ := X
  obtain ⟨l', r', f'⟩ := Y
  obtain rfl : l = l' := hl
  obtain rfl : r = r' := hr
  obtain rfl : f = f' := by simpa using hh.symm
  rfl

/-- Chains in the comma category are equal when their objects and both components are. -/
theorem commaChain_ext {m : ℕ} {T T' : ComposableArrows (Comma p (𝟭 I)) m}
    (h : ∀ a, T.obj a = T'.obj a) (hl : T ⋙ Comma.fst p (𝟭 I) = T' ⋙ Comma.fst p (𝟭 I))
    (hr : T ⋙ Comma.snd p (𝟭 I) = T' ⋙ Comma.snd p (𝟭 I)) : T = T' := by
  refine CategoryTheory.Functor.ext h fun a b g => CommaMorphism.ext ?_ ?_
  · simpa [Comma.eqToHom_left] using Functor.congr_hom hl g
  · simpa [Comma.eqToHom_right] using Functor.congr_hom hr g

/-- The chain over the last object, as a family. -/
def commaFamily : Family (commaProj p) (overNerves p) where
  val k c := overChain (i := lastObj (commaProj p) c) (c : ComposableArrows (Comma p (𝟭 I)) k.len)
    (𝟙 ((c : ComposableArrows (Comma p (𝟭 I)) k.len).obj (Fin.last k.len)).right)
  compat {k l} ψ c := by
    let C : ComposableArrows (Comma p (𝟭 I)) k.len := c
    let f : Fin (l.len + 1) →o Fin (k.len + 1) := ψ.toOrderHom
    have hobj : ∀ a : Fin (l.len + 1),
        (CostructuredArrow.map (lastTransition (commaProj p) ψ c)).obj
            (CostructuredArrow.mk ((C.obj (f a)).hom ≫
              (C.map (homOfLE (f.monotone (Fin.le_last a)))).right ≫ 𝟙 (C.obj (f (Fin.last _))).right)) =
          CostructuredArrow.mk ((C.obj (f a)).hom ≫
            (C.map (homOfLE (Fin.le_last (f a)))).right ≫ 𝟙 (C.obj (Fin.last _)).right) := fun a => by
      refine congrArg CostructuredArrow.mk ?_
      change ((C.obj (f a)).hom ≫ (C.map (homOfLE (f.monotone (Fin.le_last a)))).right ≫
          𝟙 (C.obj (f (Fin.last _))).right) ≫
        (𝟙 (C.obj (f (Fin.last _))).right ≫ (C.map (homOfLE (Fin.le_last (f (Fin.last _))))).right) =
        _
      simp only [Category.comp_id, Category.id_comp, Category.assoc]
      rw [← Comma.comp_right, ← C.map_comp]
      rfl
    exact chain_ext hobj rfl

/-- The nerve of the comma category maps to the relative nerve. -/
abbrev commaToRelative : nerve (Comma p (𝟭 I)) ⟶ relativeNerve (overNerves p) :=
  commaFamily.toHom

variable {n : SimplexCategory}

/-- The underlying chain in the source of the projection. -/
def leftChain (s : RelativeNerveSimplex (overNerves p) n) : ComposableArrows D n.len :=
  (s.family n (𝟙 n) : ComposableArrows (CostructuredArrow p _) n.len) ⋙ CostructuredArrow.proj p _

/-- The components of a simplex project to the faces of the underlying chain. -/
theorem family_proj (s : RelativeNerveSimplex (overNerves p) n) (k : SimplexCategory) (θ : k ⟶ n) :
    (s.family k θ : ComposableArrows (CostructuredArrow p _) k.len) ⋙ CostructuredArrow.proj p _ =
      (leftChain s).whiskerLeft θ.toOrderHom.monotone.functor := by
  have h := s.compat n k θ (𝟙 n)
  have key : ∀ (r : k ⟶ n), r = θ →
      (s.family k r : ComposableArrows (CostructuredArrow p _) k.len) ⋙ CostructuredArrow.proj p _ =
        (s.family k θ : ComposableArrows (CostructuredArrow p _) k.len) ⋙
          CostructuredArrow.proj p _ := by
    rintro r rfl
    rfl
  refine (key (θ ≫ 𝟙 n) (Category.comp_id θ)).symm.trans ?_
  exact congrArg (fun z : ComposableArrows (CostructuredArrow p _) k.len =>
    z ⋙ CostructuredArrow.proj p _) h

/-- The object at a position. -/
def pointAt (s : RelativeNerveSimplex (overNerves p) n) (i : Fin (n.len + 1)) :
    CostructuredArrow p (s.chain.obj i) :=
  (s.family ⦋0⦌ (SimplexCategory.const ⦋0⦌ n i) :
    ComposableArrows (CostructuredArrow p (s.chain.obj i)) 0).obj 0

theorem pointAt_left (s : RelativeNerveSimplex (overNerves p) n) (i : Fin (n.len + 1)) :
    (pointAt s i).left = (leftChain s).obj i :=
  Functor.congr_obj (family_proj s ⦋0⦌ (SimplexCategory.const ⦋0⦌ n i)) 0

/-- The vertices of the components are the objects at the positions, moved forward. -/
theorem map_pointAt (s : RelativeNerveSimplex (overNerves p) n) (k : SimplexCategory) (θ : k ⟶ n)
    (a : Fin (k.len + 1)) :
    (CostructuredArrow.map (s.chain.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last a))))).obj
        (pointAt s (θ.toOrderHom a)) =
      (s.family k θ : ComposableArrows (CostructuredArrow p _) k.len).obj a := by
  have h := s.compat k ⦋0⦌ (SimplexCategory.const ⦋0⦌ k a) θ
  exact Functor.congr_obj (C := Fin 1) h 0

/-- The morphism of a position to its base object. -/
def homAt (s : RelativeNerveSimplex (overNerves p) n) (i : Fin (n.len + 1)) :
    p.obj ((leftChain s).obj i) ⟶ s.chain.obj i :=
  eqToHom (congrArg p.obj (pointAt_left s i).symm) ≫ (pointAt s i).hom

/-- The morphisms to the base commute with the chains. -/
theorem homAt_comm (s : RelativeNerveSimplex (overNerves p) n) {i j : Fin (n.len + 1)}
    (g : i ⟶ j) : p.map ((leftChain s).map g) ≫ homAt s j = homAt s i ≫ s.chain.map g := by
  let θ : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe i j (leOfHom g)
  let E : ComposableArrows (CostructuredArrow p (s.chain.obj j)) 1 := s.family ⦋1⦌ θ
  have h₀ : (CostructuredArrow.map (s.chain.map g)).obj (pointAt s i) = E.obj 0 :=
    map_pointAt s ⦋1⦌ θ 0
  have h₁ : (CostructuredArrow.map (s.chain.map (𝟙 j))).obj (pointAt s j) = E.obj 1 :=
    map_pointAt s ⦋1⦌ θ 1
  have hw := CostructuredArrow.w (eqToHom h₀ ≫ E.map (homOfLE zero_le_one) ≫ eqToHom h₁.symm)
  have hL : (E.map (homOfLE zero_le_one)).left =
      eqToHom ((congrArg Comma.left h₀ :).symm.trans (pointAt_left s i)) ≫ (leftChain s).map g ≫
        eqToHom ((pointAt_left s j).symm.trans (congrArg Comma.left h₁ :)) :=
    Functor.congr_hom (family_proj s ⦋1⦌ θ) (homOfLE (zero_le_one (α := Fin 2)))
  simp only [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left, hL, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, Category.comp_id,
    CostructuredArrow.map_obj_hom, CategoryTheory.Functor.map_id, Functor.map_comp,
    eqToHom_map] at hw
  rw [homAt, homAt, Category.assoc, ← hw, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The chain in the comma category of a simplex of the relative nerve. -/
def commaChain (s : RelativeNerveSimplex (overNerves p) n) :
    ComposableArrows (Comma p (𝟭 I)) n.len where
  obj i := ⟨(leftChain s).obj i, s.chain.obj i, homAt s i⟩
  map g := { left := (leftChain s).map g, right := s.chain.map g, w := homAt_comm s g }

theorem commaToRelative_commaChain (s : RelativeNerveSimplex (overNerves p) n) :
    commaToRelative.app (op n) (commaChain s) = s := by
  refine simplex_ext rfl fun k θ => ?_
  refine chain_ext (fun a => ?_) (family_proj s k θ).symm
  refine Eq.trans ?_ (map_pointAt s k θ a)
  refine CostructuredArrow.obj_ext _ _ (pointAt_left s _).symm ?_
  let a' := θ.toOrderHom a
  have hle : a' ≤ θ.toOrderHom (Fin.last k.len) := θ.toOrderHom.monotone (Fin.le_last a)
  change p.map (eqToHom _) ≫ ((pointAt s a').hom ≫ s.chain.map (homOfLE hle)) =
    ((homAt s a' ≫ s.chain.map (homOfLE hle) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
  simp [homAt]
  exact congrArg (· ≫ ((pointAt s a').hom ≫ s.chain.map (homOfLE hle)))
    (eqToHom_map p (pointAt_left s a').symm)

theorem commaChain_commaToRelative (c : ComposableArrows (Comma p (𝟭 I)) n.len) :
    commaChain (commaToRelative.app (op n) c) = c := by
  refine commaChain_ext (fun i => ?_) rfl rfl
  · refine commaObj_ext rfl rfl ?_
    change p.map (𝟙 _) ≫ (c.obj i).hom = (𝟙 (p.obj (c.obj i).left) ≫
      ((c.obj i).hom ≫ (c.map (𝟙 i)).right ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
    simp

/-- **The nerve of the comma category is the relative nerve.** -/
theorem isIso_commaToRelative : IsIso (commaToRelative (p := p)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  exact Function.bijective_iff_has_inverse.2
    ⟨fun s => commaChain s, commaChain_commaToRelative, commaToRelative_commaChain⟩

end

end InfinityCat.RelativeLocalization
