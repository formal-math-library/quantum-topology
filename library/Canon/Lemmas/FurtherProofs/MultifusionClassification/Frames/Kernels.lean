/-
Extension of the naturality of 1-morphisms from covers.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Actions
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Kernels

Let strict 2-functors `P m` of a 2-category `B` have transformations to the identity, the covers,
and let `U` and `V` be strict 2-functors on `B`.  A kernel consists of 1-morphisms from the values
of `U` to those of `V` that are natural on the covers and for the maps from these.  If the covers
have sections, then the kernel is natural, in exactly one way.

## Main definitions

* `Covers B J`: covers of a 2-category.
* `Kernel P U V`: kernels between two strict 2-functors.
* `Kernel.IsNatural p n`: the naturality `n` at `p` is compatible with the covers.

## Main results

* `Kernel.exists_isNatural`: kernels are natural.
* `Kernel.IsNatural.unique`: in one way.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right mapFun left_comp_apply right_comp_apply left_right_apply)
open CoherentSections (isUnit_cell)

/-- Whiskering with a 1-morphism that has a section is faithful. -/
theorem eq_of_left_eq {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {a b c : B} {σ : b ⟶ a}
    {ε : a ⟶ b} (e : σ ≫ ε ≅ 𝟙 b) {f g : b ⟶ c} {η θ : f ⟶ g}
    (h : left ε (Cells.cell η) = left ε (Cells.cell θ)) : η = θ := by
  rw [Cells.left_cell, Cells.left_cell] at h
  have h' : (σ ≫ ε) ◁ η = (σ ≫ ε) ◁ θ := by
    rw [comp_whiskerLeft, comp_whiskerLeft, Cells.cell_injective h]
  have h'' : 𝟙 b ◁ η = 𝟙 b ◁ θ := by
    refine (cancel_epi (e.hom ▷ f)).1 ?_
    rw [← whisker_exchange, ← whisker_exchange, h']
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at h''

/-- Strict 2-functors `P m` with transformations `ε m` to the identity. -/
structure Covers {k : Type w} [Field k] (B : LinearTwoCat.{w, u} k) (J : Type v) where
  /-- The maps of objects. -/
  obj (m : J) (x : B) : B
  /-- The 2-functors. -/
  fn (m : J) : LinearTwoFun B B (obj m)
  /-- The components of the transformations. -/
  ε (m : J) (x : B) : obj m x ⟶ x
  /-- They are natural. -/
  nat (m : J) {x y : B} (p : x ⟶ y) : ε m x ≫ p ≅ ((fn m).map x y).obj p ≫ ε m y
  /-- The naturality respects 2-morphisms. -/
  natural (m : J) {x y : B} {p q : x ⟶ y} (θ : p ⟶ q) :
    left (ε m x) (Cells.cell θ) * Cells.cell (nat m q).hom =
      Cells.cell (nat m p).hom * right (ε m y) (Cells.cell (((fn m).map x y).map θ))
  /-- The naturality at a composite. -/
  nat_comp (m : J) {x y z : B} (p : x ⟶ y) (q : y ⟶ z) : Cells.cell (nat m (p ≫ q)).hom =
    right q (Cells.cell (nat m p).hom) *
      left (((fn m).map x y).obj p) (Cells.cell (nat m q).hom)

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {J : Type v} {F F' : B → C}

/-- 1-morphisms between the values of two 2-functors that are natural on the covers. -/
structure Kernel (P : Covers B J) (U : LinearTwoFun B C F) (V : LinearTwoFun B C F') where
  /-- The 1-morphisms. -/
  app (x : B) : F x ⟶ F' x
  /-- They are natural on the covers. -/
  nat (m : J) {x y : B} (p : x ⟶ y) :
    app (P.obj m x) ≫ (V.map _ _).obj (((P.fn m).map x y).obj p) ≅
      (U.map _ _).obj (((P.fn m).map x y).obj p) ≫ app (P.obj m y)
  /-- They are natural for the maps from the covers. -/
  eval (m : J) (x : B) :
    app (P.obj m x) ≫ (V.map _ _).obj (P.ε m x) ≅ (U.map _ _).obj (P.ε m x) ≫ app x
  /-- The naturality respects 2-morphisms. -/
  natural (m : J) {x y : B} {p q : x ⟶ y} (θ : p ⟶ q) :
    left (app (P.obj m x)) (mapFun V (Cells.cell (((P.fn m).map x y).map θ))) *
        Cells.cell (nat m q).hom =
      Cells.cell (nat m p).hom *
        right (app (P.obj m y)) (mapFun U (Cells.cell (((P.fn m).map x y).map θ)))
  /-- The naturality at a composite. -/
  nat_comp (m : J) {x y z : B} (p : x ⟶ y) (q : y ⟶ z) : Cells.cell (nat m (p ≫ q)).hom =
    right ((V.map _ _).obj (((P.fn m).map y z).obj q)) (Cells.cell (nat m p).hom) *
      left ((U.map _ _).obj (((P.fn m).map x y).obj p)) (Cells.cell (nat m q).hom)

namespace Kernel

variable {P : Covers B J} {U : LinearTwoFun B C F} {V : LinearTwoFun B C F'} (K : Kernel P U V)
  {x y z : B}

/-- An isomorphism that makes a kernel natural at `p`, compatibly with the maps from the covers. -/
def IsNatural (p : x ⟶ y) (n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y) :
    Prop :=
  ∀ m : J, right ((V.map x y).obj p) (Cells.cell (K.eval m x).hom) *
      left ((U.map _ _).obj (P.ε m x)) (Cells.cell n.hom) *
      right (K.app y) (mapFun U (Cells.cell (P.nat m p).hom)) =
    left (K.app (P.obj m x)) (mapFun V (Cells.cell (P.nat m p).hom)) *
      right ((V.map _ _).obj (P.ε m y)) (Cells.cell (K.nat m p).hom) *
      left ((U.map _ _).obj (((P.fn m).map x y).obj p)) (Cells.cell (K.eval m y).hom)

variable {K}

/-- The naturality of a kernel does not depend on the names of the ends. -/
theorem IsNatural.congr {x' y' : B} (hx : x = x') (hy : y = y') {p : x ⟶ y} {p' : x' ⟶ y'}
    (hp : p ≍ p') {n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y}
    {n' : K.app x' ≫ (V.map x' y').obj p' ≅ (U.map x' y').obj p' ≫ K.app y'}
    (hn : Cells.cell n.hom = Cells.cell n'.hom) (h : K.IsNatural p n) : K.IsNatural p' n' := by
  subst hx hy
  obtain rfl := eq_of_heq hp
  rwa [← Iso.ext (Cells.cell_injective hn)]

/-- A kernel is natural if its images under jointly faithful strict 2-functors are. -/
theorem isNatural_of_forall {κ : Type*} {E : LinearTwoCat.{w, u} k} {φ : κ → C → E}
    (Φ : ∀ g, LinearTwoFun C E (φ g)) (hΦ : ∀ {a b : C} {f f' : a ⟶ b} {η θ : f ⟶ f'},
      (∀ g, mapFun (Φ g) (Cells.cell η) = mapFun (Φ g) (Cells.cell θ)) → η = θ) {p : x ⟶ y}
    {n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y}
    (h : ∀ m g, mapFun (Φ g) (right ((V.map x y).obj p) (Cells.cell (K.eval m x).hom) *
        left ((U.map _ _).obj (P.ε m x)) (Cells.cell n.hom) *
        right (K.app y) (mapFun U (Cells.cell (P.nat m p).hom))) =
      mapFun (Φ g) (left (K.app (P.obj m x)) (mapFun V (Cells.cell (P.nat m p).hom)) *
        right ((V.map _ _).obj (P.ε m y)) (Cells.cell (K.nat m p).hom) *
        left ((U.map _ _).obj (((P.fn m).map x y).obj p)) (Cells.cell (K.eval m y).hom))) :
    K.IsNatural p n := by
  intro m
  let s : K.app (P.obj m x) ≫ (V.map _ _).obj (P.ε m x ≫ p) ⟶
      (U.map _ _).obj (((P.fn m).map x y).obj p ≫ P.ε m y) ≫ K.app y :=
    eqToHom ((congrArg _ (V.map_comp _ _)).trans (Strict.assoc _ _ _).symm) ≫
      (K.eval m x).hom ▷ _ ≫ eqToHom (Strict.assoc _ _ _) ≫ _ ◁ n.hom ≫
        eqToHom ((Strict.assoc _ _ _).symm.trans (congrArg (· ≫ K.app y) (U.map_comp _ _).symm)) ≫
          (U.map _ _).map (P.nat m p).hom ▷ K.app y
  let t : K.app (P.obj m x) ≫ (V.map _ _).obj (P.ε m x ≫ p) ⟶
      (U.map _ _).obj (((P.fn m).map x y).obj p ≫ P.ε m y) ≫ K.app y :=
    K.app (P.obj m x) ◁ (V.map _ _).map (P.nat m p).hom ≫
      eqToHom ((congrArg _ (V.map_comp _ _)).trans (Strict.assoc _ _ _).symm) ≫
        (K.nat m p).hom ▷ _ ≫ eqToHom (Strict.assoc _ _ _) ≫ _ ◁ (K.eval m y).hom ≫
          eqToHom ((Strict.assoc _ _ _).symm.trans (congrArg (· ≫ K.app y) (U.map_comp _ _).symm))
  have hs : Cells.cell s = right ((V.map x y).obj p) (Cells.cell (K.eval m x).hom) *
      left ((U.map _ _).obj (P.ε m x)) (Cells.cell n.hom) *
      right (K.app y) (mapFun U (Cells.cell (P.nat m p).hom)) := by
    simp only [s, Cells.cell_comp, Cells.cell_eqToHom, one_mul, ← Cells.left_cell,
      ← Cells.right_cell, Cells.mapFun_cell, mul_assoc]
  have ht : Cells.cell t = left (K.app (P.obj m x)) (mapFun V (Cells.cell (P.nat m p).hom)) *
      right ((V.map _ _).obj (P.ε m y)) (Cells.cell (K.nat m p).hom) *
      left ((U.map _ _).obj (((P.fn m).map x y).obj p)) (Cells.cell (K.eval m y).hom) := by
    simp only [t, Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell, Cells.mapFun_cell, mul_assoc]
  rw [← hs, ← ht]
  exact congrArg _ (hΦ fun g => by rw [hs, ht, h])

/-- The naturality of a kernel respects 2-morphisms. -/
theorem IsNatural.natural {p q : x ⟶ y}
    {n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y}
    {n' : K.app x ≫ (V.map x y).obj q ≅ (U.map x y).obj q ≫ K.app y} (h : K.IsNatural p n)
    (h' : K.IsNatural q n') {m : J} {σ : x ⟶ P.obj m x} (e : σ ≫ P.ε m x ≅ 𝟙 x) (θ : p ⟶ q) :
    left (K.app x) (mapFun V (Cells.cell θ)) * Cells.cell n'.hom =
      Cells.cell n.hom * right (K.app y) (mapFun U (Cells.cell θ)) := by
  have e₁ := h m
  have e₂ := h' m
  have e₃ := congrArg (fun t => right (K.app y) (mapFun U t)) (P.natural m θ)
  have e₄ := congrArg (fun t => left (K.app (P.obj m x)) (mapFun V t)) (P.natural m θ)
  have e₅ := congrArg (right ((V.map _ _).obj (P.ε m y))) (K.natural m θ)
  have e₆ := Cells.exchange (K.eval m x).hom ((V.map _ _).map θ)
  have e₇ := Cells.exchange ((U.map _ _).map (((P.fn m).map _ _).map θ)) (K.eval m y).hom
  have u₁ := (isUnit_cell (K.eval m x)).map (right ((V.map x y).obj p))
  have u₂ := ((isUnit_cell (P.nat m q)).map (mapFun U)).map (right (K.app y))
  have e₀ : left ((U.map _ _).obj (P.ε m x)) (left (K.app x) (mapFun V (Cells.cell θ)) *
      Cells.cell n'.hom) = left ((U.map _ _).obj (P.ε m x))
        (Cells.cell n.hom * right (K.app y) (mapFun U (Cells.cell θ))) := by
    refine u₁.mul_left_cancel (u₂.mul_right_cancel ?_)
    simp only [map_mul, left_comp_apply, right_comp_apply, Cells.mapFun_left, Cells.mapFun_right,
      left_right_apply, Cells.mapFun_cell, mul_assoc] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ ⊢
    have e₁' := fun x => congrArg (· * x) e₁
    have e₄' := fun x => congrArg (· * x) e₄
    have e₅' := fun x => congrArg (· * x) e₅
    have e₆' := fun x => congrArg (· * x) e₆
    simp only [mul_assoc] at e₁' e₄' e₅' e₆'
    rw [← e₆', e₂, e₄', e₅', ← e₇, ← e₁', e₃]
  have e₁ : Cells.cell (K.app x ◁ (V.map x y).map θ ≫ n'.hom) =
      left (K.app x) (mapFun V (Cells.cell θ)) * Cells.cell n'.hom := by
    rw [Cells.cell_comp, ← Cells.left_cell, Cells.mapFun_cell]
  have e₂ : Cells.cell (n.hom ≫ (U.map x y).map θ ▷ K.app y) =
      Cells.cell n.hom * right (K.app y) (mapFun U (Cells.cell θ)) := by
    rw [Cells.cell_comp, ← Cells.right_cell, Cells.mapFun_cell]
  rw [← e₁, ← e₂] at e₀ ⊢
  exact congrArg Cells.cell (eq_of_left_eq (eqToIso (U.map_comp σ _).symm ≪≫
    (U.map x x).mapIso e ≪≫ eqToIso (U.map_id x)) e₀)

/-- The naturality of a kernel respects composition. -/
theorem IsNatural.comp {p : x ⟶ y} {q : y ⟶ z}
    {n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y}
    {n' : K.app y ≫ (V.map y z).obj q ≅ (U.map y z).obj q ≫ K.app z} (h : K.IsNatural p n)
    (h' : K.IsNatural q n') {n'' : K.app x ≫ (V.map x z).obj (p ≫ q) ≅
      (U.map x z).obj (p ≫ q) ≫ K.app z} (e : Cells.cell n''.hom =
        right ((V.map y z).obj q) (Cells.cell n.hom) *
          left ((U.map x y).obj p) (Cells.cell n'.hom)) : K.IsNatural (p ≫ q) n'' := by
  intro m
  have e₁ := congrArg (right ((V.map y z).obj q)) (h m)
  have e₂ := congrArg (left ((U.map _ _).obj (((P.fn m).map x y).obj p))) (h' m)
  have e₃ := Cells.exchange ((U.map _ _).map (P.nat m p).hom) n'.hom
  have e₄ := Cells.exchange (K.nat m p).hom ((V.map _ _).map (P.nat m q).hom)
  rw [e, P.nat_comp, K.nat_comp]
  simp only [map_mul, V.map_comp, U.map_comp, (P.fn m).map_comp, left_comp_apply, right_comp_apply,
    Cells.mapFun_left, Cells.mapFun_right, left_right_apply, ← Cells.mapFun_cell, mul_assoc]
    at e₁ e₂ e₃ e₄ ⊢
  have e₁' := fun x => congrArg (· * x) e₁
  have e₃' := fun x => congrArg (· * x) e₃
  have e₄' := fun x => congrArg (· * x) e₄
  simp only [mul_assoc] at e₁' e₃' e₄'
  rw [e₃', e₄', ← e₂, e₁']

/-- Kernels that are natural at two 1-morphisms are natural at their composite. -/
theorem IsNatural.exists_comp {p : x ⟶ y} {q : y ⟶ z}
    {n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y}
    {n' : K.app y ≫ (V.map y z).obj q ≅ (U.map y z).obj q ≫ K.app z} (h : K.IsNatural p n)
    (h' : K.IsNatural q n') : ∃ n'', K.IsNatural (p ≫ q) n'' ∧ Cells.cell n''.hom =
      right ((V.map y z).obj q) (Cells.cell n.hom) *
        left ((U.map x y).obj p) (Cells.cell n'.hom) := by
  let n'' := eqToIso ((congrArg (K.app x ≫ ·) (V.map_comp p q)).trans (Strict.assoc _ _ _).symm) ≪≫
    whiskerRightIso n _ ≪≫ eqToIso (Strict.assoc _ _ _) ≪≫ whiskerLeftIso _ n' ≪≫
      eqToIso ((Strict.assoc _ _ _).symm.trans (congrArg (· ≫ K.app z) (U.map_comp p q).symm))
  have e : Cells.cell n''.hom = right ((V.map y z).obj q) (Cells.cell n.hom) *
      left ((U.map x y).obj p) (Cells.cell n'.hom) := by
    simp only [n'', Iso.trans_hom, Cells.cell_comp, eqToIso.hom, Cells.cell_eqToHom, one_mul,
      mul_one, whiskerLeftIso_hom, whiskerRightIso_hom, Cells.left_cell, Cells.right_cell]
  exact ⟨n'', h.comp h' e, e⟩

/-- The naturality of a kernel is unique. -/
theorem IsNatural.unique {p : x ⟶ y}
    {n n' : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y} (h : K.IsNatural p n)
    (h' : K.IsNatural p n') {m : J} {σ : x ⟶ P.obj m x} (e : σ ≫ P.ε m x ≅ 𝟙 x) : n = n' := by
  have h'' := h.natural h' e (𝟙 p)
  rw [Cells.cell_id, map_one, map_one, map_one, map_one, one_mul, mul_one] at h''
  exact (Iso.ext (Cells.cell_injective h'')).symm

/-- Kernels that are natural at a 1-morphism are natural at isomorphic ones. -/
theorem IsNatural.exists_of_iso {p q : x ⟶ y}
    {n : K.app x ≫ (V.map x y).obj p ≅ (U.map x y).obj p ≫ K.app y} (h : K.IsNatural p n)
    (γ : p ≅ q) : ∃ n', K.IsNatural q n' := by
  refine ⟨whiskerLeftIso _ ((V.map x y).mapIso γ.symm) ≪≫ n ≪≫
    whiskerRightIso ((U.map x y).mapIso γ) _, fun m => ?_⟩
  have e₁ := h m
  have e₃ := congrArg (fun t => right (K.app y) (mapFun U t)) (P.natural m γ.hom)
  have e₄ := congrArg (fun t => left (K.app (P.obj m x)) (mapFun V t)) (P.natural m γ.hom)
  have e₅ := congrArg (right ((V.map _ _).obj (P.ε m y))) (K.natural m γ.hom)
  have e₆ := Cells.exchange (K.eval m x).hom ((V.map _ _).map γ.hom)
  have e₇ := Cells.exchange ((U.map _ _).map (((P.fn m).map _ _).map γ.hom)) (K.eval m y).hom
  have u := ((isUnit_cell γ).map (mapFun V)).map
    (left (K.app (P.obj m x) ≫ (V.map _ _).obj (P.ε m x)))
  refine u.mul_left_cancel ?_
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Functor.mapIso_hom,
    Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv,
    Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, map_mul, left_comp_apply,
    right_comp_apply, Cells.mapFun_left, Cells.mapFun_right,
    left_right_apply, Cells.mapFun_cell, mul_assoc] at e₁ e₃ e₄ e₅ e₆ e₇ ⊢
  have e₁' := fun t => congrArg (· * t) e₁
  have e₄' := fun t => congrArg (· * t) e₄
  have e₅' := fun t => congrArg (· * t) e₅
  have e₆' := fun t => congrArg (· * t) e₆
  have e₈ : Cells.cell ((V.map x y).map γ.hom) * Cells.cell ((V.map x y).map γ.inv) = 1 :=
    (Cells.cell_comp _ _).symm.trans ((congrArg Cells.cell ((V.map x y).mapIso γ).hom_inv_id).trans
      (Cells.cell_id _))
  have e₈' := fun t =>
    congrArg (fun s => left ((U.map _ _).obj (P.ε m x)) (left (K.app x) s) * t) e₈
  simp only [mul_assoc, map_mul, map_one, one_mul] at e₁' e₄' e₅' e₆' e₈'
  rw [e₆', e₈', e₃, e₁', e₇, e₄', e₅']

/-- A kernel that is natural on the covers, at the maps from the covers and at their sections is
natural. -/
theorem exists_isNatural (h₁ : ∀ (m : J) {x y : B} (p : x ⟶ y), K.IsNatural _ (K.nat m p))
    (h₂ : ∀ (m : J) (x : B), K.IsNatural _ (K.eval m x)) {m : J} {σ : x ⟶ P.obj m x}
    (e : σ ≫ P.ε m x ≅ 𝟙 x) (h₃ : ∃ n, K.IsNatural σ n) (p : x ⟶ y) : ∃ n, K.IsNatural p n := by
  obtain ⟨n, hn⟩ := h₃
  obtain ⟨n₁, hn₁, -⟩ := (h₁ m p).exists_comp (h₂ m y)
  obtain ⟨n₂, hn₂, -⟩ := hn.exists_comp hn₁
  exact hn₂.exists_of_iso (whiskerLeftIso σ (P.nat m p).symm ≪≫ eqToIso (Strict.assoc _ _ _).symm ≪≫
    whiskerRightIso e p ≪≫ eqToIso (Strict.id_comp p))

end Kernel

end FurtherProofs.MultifusionClassification
