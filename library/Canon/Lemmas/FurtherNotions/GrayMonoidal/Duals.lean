import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# Duals in linear Gray categories along equivalences

Duals in a linear Gray category may be replaced by equivalent objects, and a strict functor that
is an equivalence on the 2-categories of morphisms reflects them.  Hence a linear Gray monoid
with such a functor to a multifusion 2-category is one.

## Main results

* `HigherFusion.LinearGrayCat.IsDualPair.of_equivalence_right`: equivalent right duals.
* `HigherFusion.LinearGrayCat.IsDualPair.of_equivalence_left`: equivalent left duals.
* `HigherFusion.LinearGrayCat.Functor.hasDuals`: duals are reflected.
* `HigherFusion.LinearGrayCat.Functor.isMultifusion`: multifusion 2-categories are reflected.
-/

universe w u

open CategoryTheory Bicategory HigherFusion FurtherProofs.MultifusionClassification

namespace FurtherNotions.GrayMonoidal

section Bicategory

variable {B : Type*} [Bicategory B]

/-- Two 1-morphisms, given with their ends, are isomorphic. -/
inductive IsoArr : Quiver.Total B → Quiver.Total B → Prop
  | mk {a b : B} {f g : a ⟶ b} (e : f ≅ g) : IsoArr (arr f) (arr g)

namespace IsoArr

theorem refl (p : Quiver.Total B) : IsoArr p p := mk (Iso.refl p.hom)

theorem symm {p q : Quiver.Total B} (h : IsoArr p q) : IsoArr q p := by
  cases h with | mk e => exact mk e.symm

theorem trans {p q r : Quiver.Total B} (h : IsoArr p q) (h' : IsoArr q r) : IsoArr p r := by
  cases h with | mk e => cases h' with | mk e' => exact mk (e ≪≫ e')

/-- Parallel isomorphic 1-morphisms have an isomorphism. -/
theorem nonempty_iso {a b : B} {f g : a ⟶ b} (h : IsoArr (arr f) (arr g)) : Nonempty (f ≅ g) := by
  cases h with | mk e => exact ⟨e⟩

/-- Composites of isomorphic 1-morphisms are isomorphic. -/
theorem comp {p p' q q' : Quiver.Total B} (h : IsoArr p p') (h' : IsoArr q q') :
    IsoArr (hcomp p q) (hcomp p' q') := by
  cases h with
  | @mk a b f g e => ?_
  cases h' with
  | @mk c d f' g' e' => ?_
  by_cases hbc : b = c
  · subst hbc
    rw [← arr_comp_eq, ← arr_comp_eq]
    exact mk (whiskerRightIso e f' ≪≫ whiskerLeftIso g e')
  · rw [hcomp, dif_neg fun ⟨c, g, h⟩ => hbc (congrArg Quiver.Total.left h), hcomp,
      dif_neg fun ⟨c, g, h⟩ => hbc (congrArg Quiver.Total.left h)]
    exact mk e

end IsoArr

/-- An equivalence and its inverse cancel. -/
theorem isoArr_hom_inv {a b : B} (e : Bicategory.Equivalence a b) :
    IsoArr (hcomp (arr e.hom) (arr e.inv)) (idArr a) :=
  arr_comp_eq e.hom e.inv ▸ IsoArr.mk e.unit.symm

/-- The inverse of an equivalence and the equivalence cancel. -/
theorem isoArr_inv_hom {a b : B} (e : Bicategory.Equivalence a b) :
    IsoArr (hcomp (arr e.inv) (arr e.hom)) (idArr b) :=
  arr_comp_eq e.inv e.hom ▸ IsoArr.mk e.counit

variable [Strict B]

/-- Composing with an identity changes nothing. -/
theorem id_hcomp {p : Quiver.Total B} {a : B} (h : a = p.left) : hcomp (idArr a) p = p := by
  obtain ⟨c, d, g⟩ := p
  cases h
  rw [← arr_id, ← arr_comp_eq, Strict.id_comp]

/-- A composite of two composites by its middle. -/
theorem hcomp_middle {p q r s : Quiver.Total B} (h : p.right = q.left) (h' : q.right = r.left)
    (h'' : r.right = s.left) :
    hcomp (hcomp p q) (hcomp r s) = hcomp p (hcomp (hcomp q r) s) := by
  obtain ⟨a, b, f⟩ := p
  obtain ⟨c, d, g⟩ := q
  obtain ⟨c', d', f'⟩ := r
  obtain ⟨c'', d'', g'⟩ := s
  cases h; cases h'; cases h''
  simp only [← arr_comp_eq, Strict.assoc]

/-- A composite of four 1-morphisms whose inner ones are exchanged with each other and with the
outer ones, and then cancel, is an identity when the two remaining ones cancel. -/
theorem isoArr_id_of_exchange {p q r s v p' q' r' s' t : Quiver.Total B} {x y : B}
    (h₁ : IsoArr (hcomp q r) (hcomp r' q')) (h₂ : IsoArr (hcomp p r') (hcomp v p'))
    (h₃ : IsoArr (hcomp q' s) (hcomp s' t)) (h₄ : IsoArr (hcomp p' s') (idArr x))
    (h₅ : IsoArr (hcomp v t) (idArr y)) (hpq : p.right = q.left) (hqr : q.right = r.left)
    (hrs : r.right = s.left) (hpr : p.right = r'.left) (hrq : r'.right = q'.left)
    (hqs : q'.right = s.left) (hvp : v.right = p'.left) (hps : p'.right = s'.left)
    (hst : s'.right = t.left) (hx : x = t.left) :
    IsoArr (hcomp (hcomp p q) (hcomp r s)) (idArr y) := by
  have e₁ := (IsoArr.refl p).comp (h₁.comp (IsoArr.refl s))
  have e₂ := (IsoArr.refl v).comp (h₄.comp (IsoArr.refl t))
  rw [← hcomp_middle hpq hqr hrs, ← hcomp_middle hpr hrq hqs] at e₁
  rw [← hcomp_middle hvp hps hst, id_hcomp hx] at e₂
  exact ((e₁.trans (h₂.comp h₃)).trans e₂).trans h₅

end Bicategory

variable {k : Type w} [Field k]

/-- Strict 2-functors preserve isomorphism of 1-morphisms. -/
theorem IsoArr.map {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)
    {p q : Quiver.Total B} (h : IsoArr p q) : IsoArr (mapArr F p) (mapArr F q) := by
  cases h with | mk e => exact mk ((F.map _ _).mapIso e)

/-- Strict 2-functors preserve composites of 1-morphisms. -/
theorem mapArr_hcomp {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)
    {p q : Quiver.Total B} (h : p.right = q.left) :
    mapArr F (hcomp p q) = hcomp (mapArr F p) (mapArr F q) := by
  obtain ⟨a, b, f⟩ := p
  obtain ⟨c, d, g⟩ := q
  cases h
  rw [← arr_comp_eq]
  exact (congrArg arr (F.map_comp f g)).trans (arr_comp_eq _ _)

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)
  (hF : ∀ x y, (F.map x y).IsEquivalence)

include hF

/-- A 2-functor that is an equivalence on 1-morphisms reflects isomorphisms from a composite. -/
theorem isoArr_of_map {a b c a' c' : B} {p : a ⟶ b} {b' : B} {q : b' ⟶ c} {r : a' ⟶ c'}
    (hb : b = b') (ha : a = a') (hc : c = c')
    (h : IsoArr (hcomp (mapArr F (arr p)) (mapArr F (arr q))) (mapArr F (arr r))) :
    IsoArr (hcomp (arr p) (arr q)) (arr r) := by
  subst hb ha hc
  rw [← mapArr_hcomp F rfl, ← arr_comp_eq] at h
  obtain ⟨e⟩ := h.nonempty_iso
  have := hF a c
  rw [← arr_comp_eq]
  exact .mk ((F.map a c).preimageIso e)

/-- A 2-functor that is an equivalence on 1-morphisms reaches all 1-morphisms between values. -/
theorem exists_isoArr_map {a b : B} {a' b' : C} (ha : f a = a') (hb : f b = b') (p : a' ⟶ b') :
    ∃ q : a ⟶ b, IsoArr (mapArr F (arr q)) (arr p) := by
  subst ha hb
  have := hF a b
  exact ⟨(F.map a b).objPreimage p, .mk ((F.map a b).objObjPreimageIso p)⟩

end

end FurtherNotions.GrayMonoidal

namespace HigherFusion.LinearGrayCat

open FurtherNotions.GrayMonoidal

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

/-- The interchange of two 1-morphisms. -/
theorem isoArr_interchange (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    IsoArr (hcomp (rightArr D q.left p) (leftArr D p.right q))
      (hcomp (leftArr D p.left q) (rightArr D q.right p)) := by
  have h := IsoArr.mk (D.interchange p.hom q.hom)
  rwa [arr_comp_eq, arr_comp_eq] at h

/-- Dual pairs by their zigzags. -/
theorem isDualPair_iff {x : D.hom i j} {y : D.hom j i} : D.IsDualPair x y ↔
    ∃ (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y),
      IsoArr (hcomp (rightArr D x (arr coev)) (leftArr D x (arr ev))) (idArr x) ∧
        IsoArr (hcomp (leftArr D y (arr coev)) (rightArr D y (arr ev))) (idArr y) := by
  refine exists₂_congr fun ev coev => and_congr ?_ ?_ <;>
    exact ⟨fun ⟨e⟩ => by simpa using IsoArr.mk e, fun h => IsoArr.nonempty_iso (by simpa using h)⟩

/-- **A right dual may be replaced by an equivalent object.** -/
theorem IsDualPair.of_equivalence_right {x : D.hom i j} {y y' : D.hom j i}
    (h : D.IsDualPair x y) (e : Bicategory.Equivalence y y') : D.IsDualPair x y' := by
  obtain ⟨ev, coev, h₁, h₂⟩ := isDualPair_iff.1 h
  refine isDualPair_iff.2 ⟨((D.right x).map _ _).obj e.inv ≫ ev,
    coev ≫ ((D.left x).map _ _).obj e.hom, ?_, ?_⟩
  · rw [arr_comp_eq, arr_comp_eq, ← mapArr_left, ← mapArr_right, mapArr_hcomp _ rfl,
      mapArr_hcomp _ rfl, hcomp_middle rfl (D.tensor_assoc _ _ _) rfl]
    simp only [arr_map, mapArr_left, mapArr_right]
    have h := ((isoArr_hom_inv e).map (D.left x)).map (D.right x)
    rw [mapArr_hcomp _ rfl, mapArr_hcomp _ rfl] at h
    simp only [mapArr_left, mapArr_right, leftArr_id, rightArr_id] at h
    rw [leftArr_rightArr]
    have h' := (IsoArr.refl (rightArr D x (arr coev))).comp
      (h.comp (IsoArr.refl (leftArr D x (arr ev))))
    rw [id_hcomp (D.tensor_assoc _ _ _)] at h'
    exact h'.trans h₁
  · rw [arr_comp_eq, arr_comp_eq, ← mapArr_left, ← mapArr_right, mapArr_hcomp _ rfl,
      mapArr_hcomp _ rfl]
    simp only [arr_map, mapArr_left, mapArr_right]
    refine isoArr_id_of_exchange (r' := rightArr D (D.tensor x y) (arr e.inv))
      (q' := leftArr D y (leftArr D x (arr e.hom))) (v := arr e.inv) (p' := leftArr D y (arr coev))
      (s' := rightArr D y (arr ev)) (t := arr e.hom) (x := y) ?_ ?_ ?_ h₂ (isoArr_inv_hom e)
      rfl (D.tensor_assoc _ _ _).symm rfl rfl rfl (D.tensor_assoc _ _ _).symm
      (D.tensor_unit _).symm (D.tensor_assoc _ _ _).symm (D.unit_tensor _) rfl
    · have h := (isoArr_interchange (arr e.inv) (leftArr D x (arr e.hom))).symm
      rw [rightArr_rightArr]
      exact h
    · have h := (isoArr_interchange (arr e.inv) (arr coev)).symm
      rwa [rightArr_unit] at h
    · have h := (isoArr_interchange (arr ev) (arr e.hom)).symm
      rwa [leftArr_unit, ← leftArr_leftArr] at h

/-- **A left dual may be replaced by an equivalent object.** -/
theorem IsDualPair.of_equivalence_left {x x' : D.hom i j} {y : D.hom j i}
    (h : D.IsDualPair x y) (e : Bicategory.Equivalence x x') : D.IsDualPair x' y := by
  obtain ⟨ev, coev, h₁, h₂⟩ := isDualPair_iff.1 h
  refine isDualPair_iff.2 ⟨((D.left y).map _ _).obj e.inv ≫ ev,
    coev ≫ ((D.right y).map _ _).obj e.hom, ?_, ?_⟩
  · rw [arr_comp_eq, arr_comp_eq, ← mapArr_left, ← mapArr_right, mapArr_hcomp _ rfl,
      mapArr_hcomp _ rfl]
    simp only [arr_map, mapArr_left, mapArr_right]
    refine isoArr_id_of_exchange (r' := leftArr D (D.tensor x y) (arr e.inv))
      (q' := rightArr D x (rightArr D y (arr e.hom))) (v := arr e.inv)
      (p' := rightArr D x (arr coev)) (s' := leftArr D x (arr ev)) (t := arr e.hom) (x := x)
      ?_ ?_ ?_ h₁ (isoArr_inv_hom e)
      rfl (D.tensor_assoc _ _ _) rfl rfl rfl (D.tensor_assoc _ _ _)
      (D.unit_tensor _).symm (D.tensor_assoc _ _ _) (D.tensor_unit _) rfl
    · have h := isoArr_interchange (arr e.hom) (leftArr D y (arr e.inv))
      rw [rightArr_rightArr, rightArr_rightArr, ← leftArr_leftArr]
      exact h
    · have h := isoArr_interchange (arr coev) (arr e.inv)
      rwa [leftArr_unit] at h
    · have h := isoArr_interchange (arr e.hom) (arr ev)
      rwa [rightArr_unit, ← rightArr_rightArr] at h
  · rw [arr_comp_eq, arr_comp_eq, ← mapArr_left, ← mapArr_right, mapArr_hcomp _ rfl,
      mapArr_hcomp _ rfl, hcomp_middle rfl (D.tensor_assoc _ _ _).symm rfl]
    simp only [arr_map, mapArr_left, mapArr_right]
    have h := ((isoArr_hom_inv e).map (D.right y)).map (D.left y)
    rw [mapArr_hcomp _ rfl, mapArr_hcomp _ rfl] at h
    simp only [mapArr_left, mapArr_right, leftArr_id, rightArr_id] at h
    rw [← leftArr_rightArr D y y (arr e.inv)]
    have h' := (IsoArr.refl (leftArr D y (arr coev))).comp
      (h.comp (IsoArr.refl (rightArr D y (arr ev))))
    rw [id_hcomp (D.tensor_assoc _ _ _).symm] at h'
    exact h'.trans h₂

namespace Functor

variable {ι' : Type} {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'} (Φ : Functor D E f)

/-- A strict functor preserves tensoring 1-morphisms on the left. -/
theorem mapArr_leftArr (x : D.hom i j) (p : Quiver.Total (D.hom j l)) :
    mapArr (Φ.fn i l) (leftArr D x p) = leftArr E (Φ.obj i j x) (mapArr (Φ.fn j l) p) :=
  arr_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left x p.left p.right) p.hom

/-- A strict functor preserves tensoring 1-morphisms on the right. -/
theorem mapArr_rightArr (y : D.hom j l) (p : Quiver.Total (D.hom i j)) :
    mapArr (Φ.fn i l) (rightArr D y p) = rightArr E (Φ.obj j l y) (mapArr (Φ.fn i j) p) :=
  arr_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right y p.left p.right) p.hom

/-- Dual pairs are reflected by a strict functor that is an equivalence on all categories of
2-morphisms. -/
theorem isDualPair_of_map (hΦ : ∀ i j (x y : D.hom i j), ((Φ.fn i j).map x y).IsEquivalence)
    {x : D.hom i j} {y : D.hom j i} (h : E.IsDualPair (Φ.obj i j x) (Φ.obj j i y)) :
    D.IsDualPair x y := by
  obtain ⟨ev, coev, h₁, h₂⟩ := isDualPair_iff.1 h
  obtain ⟨ev', he⟩ := exists_isoArr_map _ (hΦ j j) (Φ.obj_tensor y x) (Φ.obj_unit j) ev
  obtain ⟨coev', hc⟩ := exists_isoArr_map _ (hΦ i i) (Φ.obj_unit i) (Φ.obj_tensor x y) coev
  refine isDualPair_iff.2 ⟨ev', coev', ?_, ?_⟩
  · refine isoArr_of_map (Φ.fn i j) (hΦ i j) (D.tensor_assoc x y x) (D.unit_tensor x)
      (D.tensor_unit x) ?_
    have h := ((hc.map (E.right (Φ.obj i j x))).comp (he.map (E.left (Φ.obj i j x)))).trans h₁
    rw [mapArr_right, mapArr_left, ← mapArr_leftArr, ← mapArr_rightArr, ← arr_id,
      ← (Φ.fn i j).map_id] at h
    exact h
  · refine isoArr_of_map (Φ.fn j i) (hΦ j i) (D.tensor_assoc y x y).symm (D.tensor_unit y)
      (D.unit_tensor y) ?_
    have h := ((hc.map (E.left (Φ.obj j i y))).comp (he.map (E.right (Φ.obj j i y)))).trans h₂
    rw [mapArr_right, mapArr_left, ← mapArr_leftArr, ← mapArr_rightArr, ← arr_id,
      ← (Φ.fn j i).map_id] at h
    exact h

/-- **Duals are reflected** by a strict functor that is an equivalence on the 2-categories of
morphisms. -/
theorem hasDuals (hΦ : ∀ i j, (Φ.fn i j).IsEquivalence) (h : E.HasDuals) : D.HasDuals := by
  intro i j x
  obtain ⟨⟨y, hy⟩, z, hz⟩ := h (Φ.obj i j x)
  obtain ⟨y', ⟨e⟩⟩ := (hΦ j i).2 y
  obtain ⟨z', ⟨e'⟩⟩ := (hΦ j i).2 z
  exact ⟨⟨y', Φ.isDualPair_of_map (fun i j => (hΦ i j).1) (hy.of_equivalence_right
      (.mkOfAdjointifyCounit e.counit.symm e.unit.symm))⟩,
    z', Φ.isDualPair_of_map (fun i j => (hΦ i j).1) (hz.of_equivalence_left
      (.mkOfAdjointifyCounit e'.counit.symm e'.unit.symm))⟩

/-- **Multifusion 2-categories are reflected** by a strict monoidal functor that is an
equivalence. -/
theorem isMultifusion {D E : LinearGrayCat.{w, u} k (Fin 1)} {f : Fin 1 → Fin 1}
    (Φ : Functor D E f) (hΦ : (Φ.fn 0 0).IsEquivalence) (h : E.IsMultifusion) :
    D.IsMultifusion where
  isFiniteSemisimpleTwoCategory := by
    let F := ShortProofs.WeakEquivalence.toPseudofunctor (Φ.fn 0 0)
    have : ∀ a b, (F.mapFunctor a b).Additive := fun a b => ((Φ.fn 0 0).linear a b).1
    have : ∀ a b, (F.mapFunctor a b).Linear k := fun a b => ((Φ.fn 0 0).linear a b).2
    exact ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence F hΦ.1 hΦ.2
      ((Subsingleton.elim 0 (f 0) : (0 : Fin 1) = f 0) ▸ h.isFiniteSemisimpleTwoCategory)
  hasDuals := Φ.hasDuals (fun i j => Subsingleton.elim 0 i ▸ Subsingleton.elim 0 j ▸ hΦ) h.hasDuals

end Functor

end HigherFusion.LinearGrayCat
