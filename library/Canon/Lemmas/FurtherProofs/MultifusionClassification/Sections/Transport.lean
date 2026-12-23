import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Equivalences
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Levelwise

/-!
# Transport of coherent sections along levelwise equivalences

Let a strict transformation of diagrams consist of 2-functors that are equivalences on 1-morphisms
and surjective on objects up to equivalence. Then every coherent section of the target is equivalent
to the image of one of the source (`TwoDiagram.exists_push`).

## Main definitions

* `TwoDiagram.PreSection`: families of objects with comparisons that need not be coherent.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

theorem isUnit_cell {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    IsUnit (cell e.hom) :=
  isUnit_iff_exists.2 ⟨cell e.inv, cell_hom_inv e, cell_inv_hom e⟩

theorem mul_eq_mul_of_isUnit {M : Type*} [Monoid M]
    {a a' b c c' d h h₁ h₂ s s' t x y₁ y₂ y₃ y₄ y₅ : M}
    (e₁ : y₁ * s = a * (b * d)) (e₂ : y₂ * t = s * (c * h)) (e₃ : y₃ * s' = b * (c' * h₁))
    (e₄ : y₄ * t = a' * (s' * h₂)) (e₅ : c' * x = d * c) (e₆ : y₅ * a' = a * y₃)
    (e₇ : y₁ * y₂ = y₅ * y₄) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c') :
    x * h = h₁ * h₂ := by
  refine (ha.mul (hb.mul hc)).mul_left_cancel ?_
  calc a * (b * c') * (x * h) = a * (b * d) * (c * h) := by
        rw [mul_assoc, mul_assoc b, ← mul_assoc c', e₅]; simp only [mul_assoc]
    _ = y₁ * y₂ * t := by rw [← e₁, mul_assoc, ← e₂, mul_assoc]
    _ = a * (y₃ * s') * h₂ := by rw [e₇, mul_assoc, e₄, ← mul_assoc, e₆]; simp only [mul_assoc]
    _ = a * (b * c') * (h₁ * h₂) := by rw [e₃]; simp only [mul_assoc]

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P]

namespace TwoDiagram

/-- A family of objects with comparisons that need not be coherent. -/
structure PreSection (D : TwoDiagram.{w, u} k P) where
  /-- The objects. -/
  obj (p : P) : D.cat p
  /-- The comparisons along the morphisms. -/
  map {p q : P} (u : p ⟶ q) : D.onObj u (obj p) ⟶ obj q
  /-- The comparisons compose. -/
  comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    D.act v (map u) ≫ map v ≅ eqToHom (D.onObj_comp u v (obj p)).symm ≫ map (u ≫ v)

namespace PreSection

variable {D E : TwoDiagram.{w, u} k P}

/-- The composition is associative. -/
def IsCoherent (x : PreSection D) : Prop :=
  ∀ ⦃p q r s : P⦄ (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s),
    right (x.map w) (cell (D.act₂ w (x.comp u v).hom)) * cell (x.comp (u ≫ v) w).hom =
      left (D.act w (D.act v (x.map u))) (cell (x.comp v w).hom) * cell (x.comp u (v ≫ w)).hom

/-- The coherent section of coherent comparisons. -/
def toSection (x : PreSection D) (h : x.IsCoherent)
    (hx : ∀ {p q : P} (u : p ⟶ q), Bicategory.IsEquivalence (x.map u)) : D.Section where
  obj := x.obj
  map := x.map
  isEquivalence := hx
  comp := x.comp
  assoc u v w := h u v w

/-- A coherent section as a family with comparisons. -/
@[reducible]
def ofSection (x : D.Section) : PreSection D where
  obj := x.obj
  map := x.map
  comp := x.comp

theorem onObj_comp_comp {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) (a : D.cat p) :
    D.onObj w (D.onObj v (D.onObj u a)) = D.onObj (u ≫ v ≫ w) a := by
  rw [D.onObj_comp, D.onObj_comp]

theorem isCell_left (x : PreSection D) {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    IsCell (arr (D.act w (D.act v (x.map u)) ≫ D.act w (x.map v) ≫ x.map w))
      (arr (eqToHom (onObj_comp_comp u v w _) ≫ x.map (u ≫ v ≫ w)))
      (right (x.map w) (cell (D.act₂ w (x.comp u v).hom)) * cell (x.comp (u ≫ v) w).hom) :=
  (((isCell_cell (D.act₂ w (x.comp u v).hom)).right (x.map w)).congr
    (by rw [act_comp, Bicategory.Strict.assoc]) rfl).trans
      (by rw [arr_comp, arr_comp, act_comp, act_eqToHom, arr_eqToHom_comp])
      ((isCell_cell (x.comp (u ≫ v) w).hom).congr rfl
        (by rw [arr_eqToHom_comp, arr_eqToHom_comp, Category.assoc]))

theorem isCell_right (x : PreSection D) {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    IsCell (arr (D.act w (D.act v (x.map u)) ≫ D.act w (x.map v) ≫ x.map w))
      (arr (eqToHom (onObj_comp_comp u v w _) ≫ x.map (u ≫ v ≫ w)))
      (left (D.act w (D.act v (x.map u))) (cell (x.comp v w).hom) *
        cell (x.comp u (v ≫ w)).hom) :=
  ((isCell_cell (x.comp v w).hom).left _).trans
    (by rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act])
    ((isCell_cell (x.comp u (v ≫ w)).hom).congr rfl
      (by rw [arr_eqToHom_comp, arr_eqToHom_comp]))

/-- A 1-morphism from a family with comparisons to a coherent section. -/
structure Hom (x : PreSection D) (z : D.Section) where
  /-- The 1-morphisms. -/
  app (p : P) : x.obj p ⟶ z.obj p
  /-- They commute with the comparisons. -/
  naturality {p q : P} (u : p ⟶ q) : D.act u (app p) ≫ z.map u ≅ x.map u ≫ app q
  /-- The squares compose. -/
  comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    left (D.act v (D.act u (app p))) (cell (z.comp u v).hom) * cell (naturality (u ≫ v)).hom =
      right (z.map v) (cell (D.act₂ v (naturality u).hom)) *
        left (D.act v (x.map u)) (cell (naturality v).hom) *
          right (app r) (cell (x.comp u v).hom)

theorem Hom.cell_naturality_congr {x : PreSection D} {z : D.Section} (f : Hom x z) {p q : P}
    {u v : p ⟶ q} (h : u = v) : cell (f.naturality u).hom = cell (f.naturality v).hom := by
  subst h; rfl

theorem Hom.right_coherence {x : PreSection D} {z : D.Section} (f : Hom x z) {p q r s : P}
    (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    right (f.app s) (right (x.map w) (cell (D.act₂ w (x.comp u v).hom)) *
        cell (x.comp (u ≫ v) w).hom) =
      right (f.app s) (left (D.act w (D.act v (x.map u))) (cell (x.comp v w).hom) *
        cell (x.comp u (v ≫ w)).hom) := by
  have e₁ := congrArg (fun t => right (z.map w) (mapFun (D.fn w) t)) (f.comp u v)
  have e₂ := f.comp (u ≫ v) w
  have e₃ := congrArg (left (D.act w (D.act v (x.map u)))) (f.comp v w)
  have e₄ := f.comp u (v ≫ w)
  have e₅ := exchange (D.act₂ w (x.comp u v).hom) (f.naturality w).hom
  have e₆ := exchange (D.act₂ w (D.act₂ v (f.naturality u).hom)) (z.comp v w).hom
  have e₇ := congrArg (left (D.act w (D.act v (D.act u (f.app p))))) (z.assoc u v w)
  simp only [map_mul, mapFun_fn_left, mapFun_fn_right, mapFun_fn_cell, act_comp, act_eqToHom,
    left_eqToHom_comp, right_eqToHom_comp, left_comp_apply, right_comp_apply, left_right_apply,
    left_act, mul_assoc, cell_act₂] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ ⊢
  have h₁ : left (D.act w (D.act (u ≫ v) (f.app p))) =
      left (D.act w (D.act v (D.act u (f.app p)))) :=
    left_arr (arr_act_congr _ w (arr_act_act _ u v _))
  rw [h₁, f.cell_naturality_congr (Category.assoc u v w)] at e₂
  exact mul_eq_mul_of_isUnit e₁ e₂ e₃ e₄ e₅ e₆ e₇
    (((isUnit_cell (D.act₂Iso w (D.act₂Iso v (f.naturality u)))).map _).map _)
    (((isUnit_cell (D.act₂Iso w (f.naturality v))).map _).map _)
    (((isUnit_cell (f.naturality w)).map _).map _)

/-- Comparisons are coherent if an equivalence to a coherent section commutes with them. -/
theorem Hom.isCoherent {x : PreSection D} {z : D.Section} (f : Hom x z)
    (hf : ∀ p, Bicategory.IsEquivalence (f.app p)) : x.IsCoherent := fun _ _ _ s u v w =>
  (x.isCell_left u v w).eq_of_right (x.isCell_right u v w) (hf s) (f.right_coherence u v w)

section Push

variable (m : Mor (𝟭 P) D E) (x : PreSection D)

/-- The comparison of an image. -/
def pushMap {p q : P} (u : p ⟶ q) : E.onObj u (m.onObj p (x.obj p)) ⟶ m.onObj q (x.obj q) :=
  eqToHom (m.onObj_natural u _) ≫ m.app q (x.map u)

theorem arr_pushMap {p q : P} (u : p ⟶ q) : arr (x.pushMap m u) = arr (m.app q (x.map u)) :=
  arr_eqToHom_comp _ _

theorem arr_act_pushMap {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    arr (E.act v (x.pushMap m u)) = arr (m.app r (D.act v (x.map u))) :=
  (arr_act_congr _ v (x.arr_pushMap m u)).trans (m.arr_natural v _).symm

/-- The image of a family with comparisons. -/
def push : PreSection E where
  obj p := m.onObj p (x.obj p)
  map u := x.pushMap m u
  comp {p q r} u v := castIso
    (by rw [arr_comp, arr_act_pushMap, arr_pushMap, ← arr_comp, ← m.app_comp])
    (by rw [arr_eqToHom_comp, arr_pushMap]
        exact m.arr_app_congr (arr_eqToHom_comp (D.onObj_comp _ _ _).symm _).symm)
    (m.appIso r (x.comp u v))

theorem push_heq {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    GrayCategories.cell ((x.push m).comp u v).hom =
      GrayCategories.cell (((m.fn r).map _ _).map (x.comp u v).hom) :=
  castIso_heq _ _ _

theorem cell_push {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    cell ((x.push m).comp u v).hom = mapFun (m.fn r) (cell (x.comp u v).hom) :=
  cell_castIso _ _ _

theorem isCoherent_of_push (hm : ∀ p a b, ((m.fn p).map a b).Faithful)
    (h : (x.push m).IsCoherent) : x.IsCoherent := fun p q r s u v w => by
  have := hm s
  refine IsCell.eq_of_mapFun (m.fn s) (x.isCell_left u v w) (x.isCell_right u v w) ?_
  have e := h u v w
  have h₁ : cell (E.act₂ w ((x.push m).comp u v).hom) =
      cell (((m.fn s).map _ _).map (D.act₂ w (x.comp u v).hom)) :=
    cell_of_cell ((cell_act₂_congr _ w (x.push_heq m u v)).trans (m.natural w _).symm)
  have h₂ : arr (E.act w (E.act v ((x.push m).map u))) =
      arr (m.app s (D.act w (D.act v (x.map u)))) :=
    (arr_act_congr _ w (x.arr_act_pushMap m u v)).trans (m.arr_natural w _).symm
  have h₃ : right ((x.push m).map w) = right (m.app s (x.map w)) := right_arr (x.arr_pushMap m w)
  rw [h₁, h₃, left_arr h₂, cell_push, cell_push, cell_push] at e
  rw [map_mul, map_mul, mapFun_left, mapFun_right]
  exact e

end Push

end PreSection

section

variable (D : TwoDiagram.{w, u} k P) {p q r : P} {u : p ⟶ q} {v : q ⟶ r} {a a' : D.cat p}
  {b b' : D.cat q} {c c' : D.cat r} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {m : D.onObj u a ⟶ b}
  {m' : D.onObj u a' ⟶ b'} {l : D.onObj v b ⟶ c} {l' : D.onObj v b' ⟶ c'}
  {n : D.onObj (u ≫ v) a ⟶ c} {n' : D.onObj (u ≫ v) a' ⟶ c'}

/-- The comparison of two composable squares with a square over the composite. -/
theorem exists_prism (e : D.act v m' ≫ l' ≅ eqToHom (D.onObj_comp u v a').symm ≫ n')
    (s : D.act u f ≫ m' ≅ m ≫ g) (t : D.act v g ≫ l' ≅ l ≫ h)
    (z : D.act (u ≫ v) f ≫ n' ≅ n ≫ h) :
    ∃ d : (D.act v m ≫ l) ≫ h ≅ (eqToHom (D.onObj_comp u v a).symm ≫ n) ≫ h,
      left (D.act v (D.act u f)) (cell e.hom) * cell z.hom =
        right l' (cell (D.act₂ v s.hom)) * left (D.act v m) (cell t.hom) * cell d.hom := by
  let i : D.act v (D.act u f) ≫ eqToHom (D.onObj_comp u v a').symm ≫ n' ≅
      (eqToHom (D.onObj_comp u v a).symm ≫ n) ≫ h :=
    castIso (by rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act])
      (by rw [arr_comp, arr_eqToHom_comp, arr_comp]) z
  refine ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ t.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (eqToIso (D.act_comp v m g).symm ≪≫ D.act₂Iso v s.symm ≪≫
      eqToIso (D.act_comp v (D.act u f) m')) l' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ i, ?_⟩
  have hi : cell i.hom = cell z.hom := cell_castIso _ _ _
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom, Iso.symm_hom,
    cell_comp, cell_associator_hom, cell_associator_inv, comp_whiskerRight, eqToHom_whiskerRight,
    cell_eqToHom, one_mul, mul_one, ← left_cell, ← right_cell, hi]
  have h₁ : left (D.act v m) (cell t.hom) * left (D.act v m) (cell t.inv) = 1 := by
    rw [← map_mul, cell_hom_inv, map_one]
  have h₂ : right l' (cell (D.act₂ v s.hom)) * right l' (cell (D.act₂Iso v s.symm).hom) = 1 := by
    rw [← map_mul]
    exact (congrArg _ (cell_hom_inv (D.act₂Iso v s))).trans (map_one _)
  rw [mul_assoc, ← mul_assoc (left (D.act v m) _), h₁, one_mul, ← mul_assoc, h₂, one_mul]

end

variable {D E : TwoDiagram.{w, u} k P}

/-- The composition of comparisons that correspond to those of a coherent section. -/
theorem exists_comp (z : E.Section) {a : ∀ p, E.cat p} (e : ∀ p, a p ⟶ z.obj p) {p q r : P}
    (u : p ⟶ q) (v : q ⟶ r) (he : Bicategory.IsEquivalence (e r)) {f : E.onObj u (a p) ⟶ a q}
    {g : E.onObj v (a q) ⟶ a r} {h : E.onObj (u ≫ v) (a p) ⟶ a r}
    (s : E.act u (e p) ≫ z.map u ≅ f ≫ e q) (t : E.act v (e q) ≫ z.map v ≅ g ≫ e r)
    (w : E.act (u ≫ v) (e p) ≫ z.map (u ≫ v) ≅ h ≫ e r) :
    ∃ ξ : E.act v f ≫ g ≅ eqToHom (E.onObj_comp u v _).symm ≫ h,
      left (E.act v (E.act u (e p))) (cell (z.comp u v).hom) * cell w.hom =
        right (z.map v) (cell (E.act₂ v s.hom)) * left (E.act v f) (cell t.hom) *
          right (e r) (cell ξ.hom) := by
  have := isEquivalence_postcomp he (E.onObj v (E.onObj u (a p)))
  obtain ⟨K, hK⟩ := exists_prism E (z.comp u v) s t w
  refine ⟨(postcomp _ (e r)).preimageIso K, hK.trans (congrArg _ ?_)⟩
  rw [right_cell]
  exact (congrArg cell ((postcomp _ (e r)).map_preimage K.hom)).symm

/-- Levelwise equivalences are surjective up to equivalence on coherent sections. -/
theorem exists_push (m : Mor (𝟭 P) D E) (hm : ∀ p a b, ((m.fn p).map a b).IsEquivalence)
    (hm' : ∀ p (z : E.cat p), ∃ (x : D.cat p) (e : m.onObj p x ⟶ z), Bicategory.IsEquivalence e)
    (z : E.Section) : ∃ (x : D.Section) (e : m.push x ⟶ z), Bicategory.IsEquivalence e := by
  choose x e he using fun p => hm' p (z.obj p)
  have h₀ {p q : P} (u : p ⟶ q) : E.onObj u (m.onObj p (x p)) = m.onObj q (D.onObj u (x p)) :=
    m.onObj_natural u (x p)
  have h₁ {p q : P} (u : p ⟶ q) : ∃ f : D.onObj u (x p) ⟶ x q, Bicategory.IsEquivalence f ∧
      Nonempty (E.act u (e p) ≫ z.map u ≅ (eqToHom (h₀ u) ≫ m.app q f) ≫ e q) := by
    have h₂ := isEquivalence_postcomp (he q) (m.onObj q (D.onObj u (x p)))
    have h₃ := hm q (D.onObj u (x p)) (x q)
    have h₄ : Bicategory.IsEquivalence (eqToHom (h₀ u).symm ≫ E.act u (e p) ≫ z.map u) :=
      (isEquivalence_eqToHom _).comp ((isEquivalence_map (E.fn u) (he p)).comp (z.isEquivalence u))
    obtain ⟨g, ⟨i⟩⟩ := CategoryTheory.Functor.EssSurj.mem_essImage (F := postcomp _ (e q))
      (eqToHom (h₀ u).symm ≫ E.act u (e p) ≫ z.map u)
    obtain ⟨f, ⟨j⟩⟩ := CategoryTheory.Functor.EssSurj.mem_essImage (F := (m.fn q).map _ _) g
    have i' : m.app q f ≫ e q ≅ _ := whiskerRightIso j (e q) ≪≫ i
    refine ⟨f, isEquivalence_of_map (m.fn q) (hm q)
      (isEquivalence_of_comp_right (he q) (.of_iso i'.symm h₄)), ⟨?_⟩⟩
    exact eqToIso (by rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]) ≪≫
      whiskerLeftIso (eqToHom (h₀ u)) i'.symm ≪≫ (α_ _ _ _).symm
  choose f hf s using @h₁
  replace s {p q : P} (u : p ⟶ q) := (s u).some
  have h₂ {p q r : P} (u : p ⟶ q) (v : q ⟶ r) := exists_comp z e u v (he r) (s u) (s v) (s (u ≫ v))
  choose ξ hξ using @h₂
  have hX {p q : P} (u : p ⟶ q) : arr (eqToHom (h₀ u) ≫ m.app q (f u)) = arr (m.app q (f u)) :=
    arr_eqToHom_comp _ _
  have hX' {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
      arr (E.act v (eqToHom (h₀ u) ≫ m.app q (f u))) = arr (m.app r (D.act v (f u))) :=
    (arr_act_congr _ v (hX u)).trans (m.arr_natural v _).symm
  let K {p q r : P} (u : p ⟶ q) (v : q ⟶ r) : D.act v (f u) ≫ f v ≅
      eqToHom (D.onObj_comp u v (x p)).symm ≫ f (u ≫ v) :=
    have := hm r (D.onObj v (D.onObj u (x p))) (x r)
    ((m.fn r).map _ _).preimageIso (castIso
      ((congrArg arr (m.app_comp _ _)).trans (by rw [arr_comp, arr_comp, hX', hX]))
      ((m.arr_app_congr (arr_eqToHom_comp _ _)).trans (by rw [arr_eqToHom_comp, hX])) (ξ u v))
  have hK {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
      mapFun (m.fn r) (cell (K u v).hom) = cell (ξ u v).hom := by
    have := hm r (D.onObj v (D.onObj u (x p))) (x r)
    exact (congrArg cell (((m.fn r).map _ _).map_preimage _)).trans (cell_castIso _ _ _)
  let x₀ : PreSection D := { obj := x, map := f, comp := K }
  let F : (x₀.push m).Hom z :=
    { app := e
      naturality := s
      comp := fun {p q r} u v => (hξ u v).trans (congrArg₂ (fun a b => a * b) rfl
        (congrArg (right (e r)) ((x₀.cell_push m u v).trans (hK u v)).symm)) }
  have hx₀ : x₀.IsCoherent := x₀.isCoherent_of_push m (fun p a b => (hm p a b).faithful)
    (F.isCoherent he)
  let e' : m.push (x₀.toSection hx₀ hf) ⟶ z :=
    { app := e
      naturality := s
      comp := fun {p q r} u v => (hξ u v).trans (congrArg₂ (fun a b => a * b) rfl
        (congrArg (right (e r)) ((m.cell_pushComp (x₀.toSection hx₀ hf) u v).trans
          (hK u v)).symm)) }
  exact ⟨x₀.toSection hx₀ hf, e', Section.isEquivalence_of_app e' he⟩

end TwoDiagram

end FurtherProofs.CoherentSections
