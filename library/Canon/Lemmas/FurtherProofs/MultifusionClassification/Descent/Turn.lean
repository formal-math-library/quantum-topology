import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Carry
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Orbits
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Shift

/-!
# The action of an involution on 1-morphisms of coherent sections

Let `τ` be an involution of the identity functor of `P` that acts trivially on a diagram. The
squares of a 1-morphism of coherent sections over `P` at the components of `τ` are automorphisms of
its values, which form an involution of the 1-morphism. If it is trivial, the 1-morphism comes from
the orbits of `τ`.

## Main definitions

* `TwoDiagram.turn`: the involution.

## Main results

* `TwoDiagram.exists_hom_of_turn`: a 1-morphism with trivial involution comes from the orbits.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram MultifusionClassification
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]
  {D : TwoDiagram.{w, u} k Q}

namespace TwoDiagram

theorem arr_act_of_eq {p q : Q} {u u' : p ⟶ q} (h : u = u') {a b : D.cat p} (f : a ⟶ b) :
    arr (D.act u f) = arr (D.act u' f) := by
  subst h; rfl

variable {r : P ⥤ Q} {x y z : D.Section} (f : (D.pull r).push x ⟶ (D.pull r).push y) {p q s : P}

/-- The squares of a 1-morphism over `P` compose. -/
theorem cell_comp_pull (u : p ⟶ q) (v : q ⟶ s) :
    left (D.act (r.map v) (D.act (r.map u) (f.app p)))
        (cell (y.comp (r.map u) (r.map v)).hom) * cell (f.naturality (u ≫ v)).hom =
      right (y.map (r.map v)) (cell (D.act₂ (r.map v) (f.naturality u).hom)) *
        left (D.act (r.map v) (x.map (r.map u))) (cell (f.naturality v).hom) *
          right (f.app s) (cell (x.comp (r.map u) (r.map v)).hom) := by
  have h := f.comp u v
  rw [Section.cell_pull_comp, Section.cell_pull_comp] at h
  refine h.trans ?_
  rw [right_arr (y.arr_pull_map r v),
    left_arr (arr_act_congr (D.restrict r) v (x.arr_pull_map r u))]
  rfl

/-- The squares of a 1-morphism at morphisms with one image differ by an automorphism. -/
theorem exists_turn {u v : p ⟶ q} (h : r.map u = r.map v) : ∃ θ : f.app q ⟶ f.app q,
    cell (f.naturality v).hom = cell (f.naturality u).hom * left (x.map (r.map u)) (cell θ) := by
  let e := castIso (f := (D.restrict r).act u (f.app p) ≫ ((D.pull r).push y).map u)
    (g := ((D.pull r).push x).map u ≫ f.app q)
    (by rw [arr_comp, arr_comp, Section.arr_pull_map, Section.arr_pull_map, y.arr_map_congr h]
        exact congrArg (· * _) (arr_act_of_eq h _))
    (by rw [arr_comp, arr_comp, Section.arr_pull_map, Section.arr_pull_map, x.arr_map_congr h])
    (f.naturality v)
  have he : cell e.hom = cell (f.naturality v).hom := cell_castIso _ _ _
  have := isEquivalence_precomp (((D.pull r).push x).isEquivalence u) (y.obj (r.obj q))
  refine ⟨(precomp _ (((D.pull r).push x).map u)).preimage ((f.naturality u).inv ≫ e.hom), ?_⟩
  rw [← left_arr (x.arr_pull_map r u), left_cell, ← cell_comp, ← he]
  refine congrArg cell (Eq.symm ?_)
  exact (congrArg (_ ≫ ·) ((precomp _ (((D.pull r).push x).map u)).map_preimage _)).trans
    (Iso.hom_inv_id_assoc _ _)

/-- The automorphism of the squares at two morphisms with one image, at composites. -/
theorem cell_naturality_comp (u : p ⟶ q) {v w : q ⟶ s} (h : r.map v = r.map w)
    {θ : f.app s ⟶ f.app s} (hθ : cell (f.naturality w).hom =
      cell (f.naturality v).hom * left (x.map (r.map v)) (cell θ)) :
    cell (f.naturality (u ≫ w)).hom =
      cell (f.naturality (u ≫ v)).hom * left (x.map (r.map (u ≫ v))) (cell θ) := by
  have e₁ := cell_comp_pull f u v
  have e₂ := cell_comp_pull f u w
  have e₃ := exchange (x.comp (r.map u) (r.map v)).hom θ
  rw [left_eqToHom_comp, left_comp_apply] at e₃
  rw [← h, hθ, map_mul, ← mul_assoc, mul_assoc _ (left _ (left _ _)), e₃] at e₂
  have hu : IsUnit (left (D.act (r.map v) (D.act (r.map u) (f.app p)))
    (cell (y.comp (r.map u) (r.map v)).hom)) := (isUnit_cell _).map _
  refine hu.mul_left_cancel (e₂.trans ?_)
  rw [← mul_assoc, ← mul_assoc, e₁, r.map_comp]

theorem cell_carry_pull (u : p ⟶ q) (θ : f.app p ⟶ f.app p) :
    right (y.map (r.map u)) (cell (D.act₂ (r.map u) θ)) * cell (f.naturality u).hom =
      cell (f.naturality u).hom * left (x.map (r.map u)) (cell (Section.carry f f u θ)) := by
  have h := Section.cell_carry f f u θ
  rwa [right_arr (y.arr_pull_map r u), left_arr (x.arr_pull_map r u)] at h

theorem cell_naturality_comp_carry {v w : p ⟶ q} (u : q ⟶ s) (h : r.map v = r.map w)
    {θ : f.app q ⟶ f.app q} (hθ : cell (f.naturality w).hom =
      cell (f.naturality v).hom * left (x.map (r.map v)) (cell θ)) :
    cell (f.naturality (w ≫ u)).hom = cell (f.naturality (v ≫ u)).hom *
      left (x.map (r.map (v ≫ u))) (cell (Section.carry f f u θ)) := by
  have e₁ := cell_comp_pull f v u
  have e₂ := cell_comp_pull f w u
  have e₃ := exchange (x.comp (r.map v) (r.map u)).hom (Section.carry f f u θ)
  have e₄ : cell (D.act₂ (r.map u) (f.naturality w).hom) =
      cell (D.act₂ (r.map u) (f.naturality v).hom) *
        left (D.act (r.map u) (x.map (r.map v))) (cell (D.act₂ (r.map u) θ)) :=
    (congrArg (mapFun (D.fn (r.map u))) hθ).trans ((map_mul _ _ _).trans
      (congrArg (_ * ·) (mapFun_fn_left D (r.map u) _ θ)))
  rw [left_eqToHom_comp, left_comp_apply] at e₃
  rw [← h, e₄, map_mul, ← left_right_apply, mul_assoc (right _ _) (left _ _), ← map_mul,
    cell_carry_pull, map_mul, mul_assoc, mul_assoc, e₃] at e₂
  have hu : IsUnit (left (D.act (r.map u) (D.act (r.map v) (f.app p)))
    (cell (y.comp (r.map v) (r.map u)).hom)) := (isUnit_cell _).map _
  refine hu.mul_left_cancel (e₂.trans ?_)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, e₁, r.map_comp]

theorem turn_unique {u : p ⟶ q} {m : x.obj (r.obj q) ⟶ y.obj (r.obj q)} {θ θ' : f.app q ⟶ m}
    (h : cell (f.naturality u).hom * left (x.map (r.map u)) (cell θ) =
      cell (f.naturality u).hom * left (x.map (r.map u)) (cell θ')) : θ = θ' := by
  have h' := (isUnit_cell _).mul_left_cancel h
  rw [left_cell, left_cell] at h'
  exact whiskerLeft_injective (x.isEquivalence (r.map u)) (cell_injective h')

variable {τ : IdInvolution P} (hr : ∀ p, r.map (τ.app p) = r.map (𝟙 p))

include hr in
theorem exists_turnHom : ∃ θ : f ⟶ f, ∀ {p q : P} (u : p ⟶ q),
    cell (f.naturality (u ≫ τ.app q)).hom =
      cell (f.naturality u).hom * left (x.map (r.map u)) (cell (θ.app q)) := by
  choose θ hθ using fun p => exists_turn f (hr p).symm
  have h {p q : P} (u : p ⟶ q) : cell (f.naturality (u ≫ τ.app q)).hom =
      cell (f.naturality u).hom * left (x.map (r.map u)) (cell (θ q)) := by
    have := cell_naturality_comp f u (hr q).symm (hθ q)
    rwa [Category.comp_id] at this
  refine ⟨Section.ofCarry θ fun {p q} u => turn_unique (u := u) f ((h u).symm.trans ?_).symm, h⟩
  have := cell_naturality_comp_carry f u (hr p).symm (hθ p)
  rwa [Category.id_comp, ← τ.naturality] at this

/-- The action of the involution on a 1-morphism over `P`. -/
noncomputable def turn : f ⟶ f := (exists_turnHom f hr).choose

theorem cell_turn (u : p ⟶ q) : cell (f.naturality (u ≫ τ.app q)).hom =
    cell (f.naturality u).hom * left (x.map (r.map u)) (cell ((turn f hr).app q)) :=
  (exists_turnHom f hr).choose_spec u

theorem turn_comp_turn : turn f hr ≫ turn f hr = 𝟙 f := Section.hom₂_ext fun p => by
  have h := cell_turn f hr (τ.app p)
  have h' := cell_turn f hr (𝟙 p)
  rw [Category.id_comp] at h'
  rw [τ.square, h', hr, mul_assoc, ← map_mul, ← cell_comp] at h
  refine turn_unique (u := 𝟙 p) f (h.symm.trans ?_)
  exact (mul_one _).symm.trans (congrArg (_ * ·) ((congrArg _ (cell_id _)).trans (map_one _)).symm)

variable {f} in
/-- The action is natural. -/
theorem turn_naturality {g : (D.pull r).push x ⟶ (D.pull r).push y} (η : f ⟶ g) :
    turn f hr ≫ η = η ≫ turn g hr := Section.hom₂_ext fun p => by
  have h₁ := Section.Hom₂.cell_naturality η (𝟙 p)
  have h₂ := Section.Hom₂.cell_naturality η (τ.app p)
  have e₁ := cell_turn f hr (𝟙 p)
  have e₂ := cell_turn g hr (𝟙 p)
  have e₃ : cell ((D.restrict r).act₂ (τ.app p) (η.app p)) =
      cell ((D.restrict r).act₂ (𝟙 p) (η.app p)) :=
    cell_of_cell (heq_act₂_congr D (hr p) (η.app p))
  rw [Category.id_comp] at e₁ e₂
  rw [e₃, right_arr (y.arr_pull_map r _), left_arr (x.arr_pull_map r _), e₁, e₂] at h₂
  rw [right_arr (y.arr_pull_map r _), left_arr (x.arr_pull_map r _)] at h₁
  rw [hr, ← mul_assoc, h₁, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← cell_comp, ← cell_comp]
    at h₂
  exact (turn_unique (u := 𝟙 p) f h₂).symm

/-- The action on a composite. -/
theorem turn_comp (g : (D.pull r).push y ⟶ (D.pull r).push z) :
    turn (f ≫ g) hr = turn f hr ▷ g ≫ f ◁ turn g hr := Section.hom₂_ext fun p => by
  have e₁ := cell_turn f hr (𝟙 p)
  have e₂ := cell_turn g hr (𝟙 p)
  have e₃ := cell_turn (f ≫ g) hr (𝟙 p)
  have h₁ := Section.Hom.cell_comp₁ f g (𝟙 p)
  have h₂ := Section.Hom.cell_comp₁ f g (τ.app p)
  rw [Category.id_comp] at e₁ e₂ e₃
  have e₄ : left ((D.restrict r).act (τ.app p) (f.app p)) =
      left ((D.restrict r).act (𝟙 p) (f.app p)) := left_arr (arr_act_of_eq (hr p) _)
  have e₅ := exchange (f.naturality (𝟙 p)).hom ((turn g hr).app p)
  have e₆ : cell ((turn f hr ▷ g ≫ f ◁ turn g hr).app p) =
      right (g.app p) (cell ((turn f hr).app p)) * left (f.app p) (cell ((turn g hr).app p)) := by
    rw [left_cell, right_cell, ← cell_comp]; rfl
  rw [left_comp_apply, left_comp_apply, left_arr (y.arr_pull_map r _),
    left_arr (x.arr_pull_map r _)] at e₅
  refine turn_unique (u := 𝟙 p) (f ≫ g) (e₃.symm.trans (h₂.trans ?_))
  rw [e₄, e₁, e₂, e₆]
  refine Eq.trans ?_ (congrArg (· * _) h₁).symm
  rw [map_mul, map_mul, map_mul, ← left_right_apply, mul_assoc, mul_assoc,
    ← mul_assoc (left _ (left _ _)), e₅, mul_assoc, ← map_mul,
    exchange ((turn f hr).app p) ((turn g hr).app p), map_mul]

/-- The action on a 1-morphism from below is trivial. -/
theorem turn_pushHom (g : x ⟶ y) : turn ((D.pull r).pushHom g) hr = 𝟙 ((D.pull r).pushHom g) :=
  Section.hom₂_ext fun p => by
    have h := cell_turn ((D.pull r).pushHom g) hr (𝟙 p)
    have h₁ (u : p ⟶ p) : cell (((D.pull r).pushHom g).naturality u).hom =
        cell (g.naturality (r.map u)).hom := (D.pull r).cell_pushSquare g u
    refine turn_unique (u := 𝟙 p) ((D.pull r).pushHom g) (h.symm.trans ?_)
    rw [Category.id_comp, h₁, h₁, hr]
    exact ((congrArg (_ * ·) ((congrArg _ (cell_id _)).trans (map_one _))).trans (mul_one _)).symm

variable {f} in
/-- The involution carries a 2-morphism by the actions on its ends. -/
theorem turn_comp_carry {g : (D.pull r).push x ⟶ (D.pull r).push y} (η : f.app p ⟶ g.app p) :
    (turn f hr).app p ≫ Section.carry f g (τ.app p) η = η ≫ (turn g hr).app p := by
  have h₁ := Section.cell_carry f g (τ.app p) η
  have h₂ := Section.cell_carry f g (𝟙 p) η
  have e₁ := cell_turn f hr (𝟙 p)
  have e₂ := cell_turn g hr (𝟙 p)
  have e₃ : cell ((D.restrict r).act₂ (τ.app p) η) = cell ((D.restrict r).act₂ (𝟙 p) η) :=
    cell_of_cell (heq_act₂_congr D (hr p) η)
  rw [Category.id_comp] at e₁ e₂
  rw [e₃, right_arr (y.arr_pull_map r _), left_arr (x.arr_pull_map r _), e₁, e₂, hr] at h₁
  rw [right_arr (y.arr_pull_map r _), left_arr (x.arr_pull_map r _), Section.carry_id] at h₂
  refine turn_unique (u := 𝟙 p) f ?_
  rw [cell_comp, cell_comp, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← h₂, ← h₁, mul_assoc]

end TwoDiagram

section

variable {τ : IdInvolution P} {D : TwoDiagram.{w, u} k (Orbits τ)} {x y : D.Section}

theorem proj_map_parity (p : P) :
    (Orbits.proj τ).map (τ.app p) = (Orbits.proj τ).map (𝟙 p) :=
  (Orbits.proj_map_app τ p).trans ((Orbits.proj τ).map_id p).symm

/-- A 1-morphism over `P` on which the involution acts trivially is one over the orbits. -/
theorem TwoDiagram.exists_hom_of_turn
    (f : (D.pull (Orbits.proj τ)).push x ⟶ (D.pull (Orbits.proj τ)).push y)
    (hf : turn f proj_map_parity = 𝟙 f) :
    ∃ g : x ⟶ y, ∀ p, g.app ((Orbits.proj τ).obj p) = f.app p := by
  let l {p q : Orbits τ} (φ : p ⟶ q) : p.as ⟶ q.as := (Orbits.proj τ).preimage φ
  have hl {p q : Orbits τ} (φ : p ⟶ q) : (Orbits.proj τ).map (l φ) = φ :=
    (Orbits.proj τ).map_preimage φ
  have key {p q : P} {u v : p ⟶ q} (h : (Orbits.proj τ).map u = (Orbits.proj τ).map v) :
      cell (f.naturality u).hom = cell (f.naturality v).hom := by
    obtain rfl | rfl := (Orbits.proj_map_eq_iff τ u v).1 h
    · rfl
    · rw [cell_turn f proj_map_parity, hf]
      exact (congrArg (_ * ·) ((congrArg _ (cell_id _)).trans (map_one _))).trans (mul_one _)
  have h₁ {p q : Orbits τ} (φ : p ⟶ q) : arr (D.act φ (f.app p.as) ≫ y.map φ) =
      arr ((D.restrict (Orbits.proj τ)).act (l φ) (f.app p.as) ≫
        ((D.pull (Orbits.proj τ)).push y).map (l φ)) := by
    rw [arr_comp, arr_comp, Section.arr_pull_map, y.arr_map_congr (hl φ)]
    exact congrArg (· * _) (arr_act_of_eq (hl φ).symm _)
  have h₂ {p q : Orbits τ} (φ : p ⟶ q) : arr (x.map φ ≫ f.app q.as) =
      arr (((D.pull (Orbits.proj τ)).push x).map (l φ) ≫ f.app q.as) := by
    rw [arr_comp, arr_comp, Section.arr_pull_map, x.arr_map_congr (hl φ)]
  refine ⟨{ app := fun p => f.app p.as
            naturality := fun {p q} φ => castIso (h₁ φ) (h₂ φ) (f.naturality (l φ))
            comp := fun {p q r} φ ψ => ?_ }, fun p => rfl⟩
  have h := cell_comp_pull f (l φ) (l ψ)
  rw [hl, hl] at h
  rw [cell_castIso, cell_castIso, cell_of_cell (cell_act₂_congr D ψ (castIso_heq _ _ _)),
    ← key (u := l φ ≫ l ψ) (v := l (φ ≫ ψ)) (by rw [Functor.map_comp, hl, hl, hl])]
  exact h

end

end FurtherProofs.CoherentSections
