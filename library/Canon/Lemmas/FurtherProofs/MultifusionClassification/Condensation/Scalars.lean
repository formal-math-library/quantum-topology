/-
Linear 1-morphisms between free modules commute with multiplications.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Multiplications
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Semisimple

/-!
# Scalars of a multiplication

Let the objects `L s` of a multiplication be the free modules of a monad, and let the monad act on
them by scalars.  The 1-morphisms `L s ⟶ L t` that commute with the scalars are the ones that
commute with the multiplications.

## Main definitions

* `Multiplication.Scalars M`: the monad and its scalars.
* `Multiplication.Scalars.IsLinear S g`: the 1-morphism `g` commutes with the scalars.

## Main results

* `Multiplication.Scalars.IsLinear.exists_isUnital`: linear 1-morphisms commute with the
  multiplications in a unital way.
* `Multiplication.Scalars.isLinear_of_commutes`: 1-morphisms that commute with the multiplications
  are linear.
* `Multiplication.Scalars.isLinear_of_forall`: retracts and direct sums of linear 1-morphisms are
  linear.
* `Multiplication.Scalars.IsLinear.rightAdjoint`, `Multiplication.Scalars.IsLinear.leftAdjoint`:
  adjoints of linear 1-morphisms are linear.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Multiplication

open Cells (left right mapFun left_comp_apply right_comp_apply left_right_apply IsHom)
open CoherentSections (isUnit_cell)

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {F : B → B} {L : LinearTwoFun B B F}
  (M : Multiplication L) {s t r : B} {g : F s ⟶ F t}

/-- A monad that acts on the transformation from the identity, such that the objects `L s` are its
free modules, and its scalars on them. -/
structure Scalars where
  /-- The monad. -/
  mon (s : B) : s ⟶ s
  /-- It is natural up to isomorphisms. -/
  cross {s t : B} (g : s ⟶ t) : mon s ≫ g ≅ g ≫ mon t
  /-- These are natural. -/
  cross_natural {s t : B} {g g' : s ⟶ t} (η : g ⟶ g') :
    left (mon s) (Cells.cell η) * Cells.cell (cross g').hom =
      Cells.cell (cross g).hom * right (mon t) (Cells.cell η)
  /-- They compose. -/
  cross_comp {s t r : B} (g : s ⟶ t) (h : t ⟶ r) : Cells.cell (cross (g ≫ h)).hom =
    right h (Cells.cell (cross g).hom) * left g (Cells.cell (cross h).hom)
  /-- The action. -/
  act (s : B) : mon s ≫ M.one s ⟶ M.one s
  /-- The action is natural. -/
  act_swap {s t : B} (g : s ⟶ t) :
    right ((L.map s t).obj g) (Cells.cell (act s)) * Cells.cell (M.swap g).hom =
      left (mon s) (Cells.cell (M.swap g).hom) * right (M.one t) (Cells.cell (cross g).hom) *
        left g (Cells.cell (act t))
  /-- Equivariant 2-morphisms are whiskered. -/
  descend {s t : B} {g h : F s ⟶ t} (φ : M.one s ≫ g ⟶ M.one s ≫ h) :
    right g (Cells.cell (act s)) * Cells.cell φ =
      left (mon s) (Cells.cell φ) * right h (Cells.cell (act s)) → ∃ κ, M.one s ◁ κ = φ
  /-- The scalars. -/
  scalar (s : B) : mon (F s) ⟶ 𝟙 (F s)
  /-- The action is by scalars. -/
  one_scalar (s : B) : Cells.cell (cross (M.one s)).hom *
    left (M.one s) (Cells.cell (scalar s)) = Cells.cell (act s)
  /-- The unit is linear. -/
  act_unit (s : B) : right (M.mul s) (Cells.cell (act (F s))) * Cells.cell (M.unit s).hom =
    left (mon (F s)) (Cells.cell (M.unit s).hom) * Cells.cell (scalar s)

namespace Scalars

variable {M} (S : M.Scalars)

/-- A 1-morphism commutes with the scalars. -/
def IsLinear (g : F s ⟶ F t) : Prop :=
  right g (Cells.cell (S.scalar s)) = Cells.cell (S.cross g).hom * left g (Cells.cell (S.scalar t))

/-- Equivariant isomorphisms are whiskered. -/
theorem exists_iso {g h : F s ⟶ t} (φ : M.one s ≫ g ≅ M.one s ≫ h)
    (hφ : right g (Cells.cell (S.act s)) * Cells.cell φ.hom =
      left (S.mon s) (Cells.cell φ.hom) * right h (Cells.cell (S.act s))) :
    ∃ κ : g ≅ h, M.one s ◁ κ.hom = φ.hom := by
  obtain ⟨κ, hκ⟩ := S.descend φ.hom hφ
  obtain ⟨κ', hκ'⟩ := S.descend φ.inv (((isUnit_cell φ).map (left (S.mon s))).mul_left_cancel (by
    have e : Cells.cell φ.hom * Cells.cell φ.inv = 1 := by
      rw [← Cells.cell_comp, φ.hom_inv_id, Cells.cell_id]
    rw [← mul_assoc, ← hφ, mul_assoc, e, mul_one, ← mul_assoc, ← map_mul, e, map_one, one_mul]))
  exact ⟨⟨κ, κ', M.faithful _ _ (by
    rw [whiskerLeft_comp, hκ, hκ', φ.hom_inv_id, whiskerLeft_id]), M.faithful _ _ (by
    rw [whiskerLeft_comp, hκ, hκ', φ.inv_hom_id, whiskerLeft_id])⟩, hκ⟩

variable {S}

/-- **Linear 1-morphisms commute with the multiplications** in a unital way. -/
theorem IsLinear.exists_isUnital (hg : S.IsLinear g) :
    ∃ ν : M.mul s ≫ g ≅ (L.map _ _).obj g ≫ M.mul t, M.IsUnital g (Cells.cell ν.hom) := by
  let φ : M.one (F s) ≫ M.mul s ≫ g ≅ M.one (F s) ≫ (L.map _ _).obj g ≫ M.mul t :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (M.unit s) g ≪≫ λ_ g ≪≫ (ρ_ g).symm ≪≫
      whiskerLeftIso g (M.unit t).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (M.swap g).symm (M.mul t) ≪≫ α_ _ _ _
  have hφ : Cells.cell φ.hom * (right (M.mul t) (Cells.cell (M.swap g).hom) *
      left g (Cells.cell (M.unit t).hom)) = right g (Cells.cell (M.unit s).hom) := by
    have e {a b : B} {p q : a ⟶ b} (e : p ≅ q) : Cells.cell e.inv * Cells.cell e.hom = 1 := by
      rw [← Cells.cell_comp, e.inv_hom_id, Cells.cell_id]
    simp only [φ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Cells.cell_comp, Cells.cell_associator_inv, Cells.cell_associator_hom,
      Cells.cell_leftUnitor_hom, Cells.cell_rightUnitor_inv, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell, mul_assoc]
    rw [← mul_assoc (right (M.mul t) _), ← map_mul, e, map_one, one_mul, ← map_mul, e, map_one,
      mul_one]
  obtain ⟨ν, hν⟩ := S.exists_iso φ (by
    refine (((isUnit_cell (M.swap g)).map (right (M.mul t))).mul
      ((isUnit_cell (M.unit t)).map (left g))).mul_right_cancel ?_
    have h₁ := congrArg (right g) (S.act_unit s)
    have h₂ := congrArg (right (M.mul t)) (S.act_swap g)
    have h₃ := congrArg (left g) (S.act_unit t)
    have h₄ := Cells.exchange (S.cross g).hom (M.unit t).hom
    have h₅ := congrArg (left (S.mon (F s))) hφ
    simp only [left_comp_apply, right_comp_apply, map_mul, left_right_apply, Cells.right_id_cell,
      mul_assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
    have a {x y z : Cells B.Obj} (e : x * y = z) (w : Cells B.Obj) : x * (y * w) = z * w := by
      rw [← mul_assoc, e]
    rw [hφ, h₁, hg, a h₂]
    simp only [mul_assoc]
    rw [h₃, a h₄.symm, ← h₅]
    simp only [mul_assoc])
  refine ⟨ν, ?_⟩
  rw [IsUnital, HasDefect, Cells.left_cell, hν, mul_assoc, hφ, mul_one]

variable (S) in
/-- The monad passes identities. -/
theorem cell_cross_id (s : B) : Cells.cell (S.cross (𝟙 s)).hom = 1 := by
  have h := S.cross_comp (𝟙 s) (𝟙 s)
  have e : Cells.cell (S.cross (𝟙 s ≫ 𝟙 s)).hom = Cells.cell (S.cross (𝟙 s)).hom := by
    rw [Strict.id_comp]
  rw [e, Cells.right_id_cell, Cells.left_id_cell] at h
  exact ((isUnit_cell (S.cross (𝟙 s))).mul_left_cancel ((mul_one _).trans h)).symm

variable (S) in
/-- Identities are linear. -/
theorem isLinear_id (s : B) : S.IsLinear (𝟙 (F s)) := by
  rw [IsLinear, cell_cross_id, one_mul, Cells.right_id_cell, Cells.left_id_cell]

/-- Composites of linear 1-morphisms are linear. -/
theorem IsLinear.comp {h : F t ⟶ F r} (hg : S.IsLinear g) (hh : S.IsLinear h) :
    S.IsLinear (g ≫ h) := by
  have e := congrArg (left g) hh
  rw [map_mul, left_right_apply] at e
  rw [IsLinear, right_comp_apply, hg, map_mul, e, S.cross_comp, left_comp_apply, mul_assoc]

/-- The target action on a 1-morphism is natural. -/
theorem target_natural {a : B} {g g' : a ⟶ F t} (κ : g ⟶ g') :
    left (S.mon a) (Cells.cell κ) *
        (Cells.cell (S.cross g').hom * left g' (Cells.cell (S.scalar t))) =
      Cells.cell (S.cross g).hom * left g (Cells.cell (S.scalar t)) * Cells.cell κ := by
  have h := Cells.exchange κ (S.scalar t)
  rw [Cells.right_id_cell] at h
  rw [← mul_assoc, S.cross_natural, mul_assoc, ← h, mul_assoc]

/-- The source action on a 1-morphism is natural. -/
theorem source_natural {a : B} {g g' : F s ⟶ a} (κ : g ⟶ g') :
    left (S.mon (F s)) (Cells.cell κ) * right g' (Cells.cell (S.scalar s)) =
      right g (Cells.cell (S.scalar s)) * Cells.cell κ := by
  have h := Cells.exchange (S.scalar s) κ
  rwa [Cells.left_id_cell] at h

/-- A 1-morphism is linear if it has jointly faithful 2-morphisms to linear ones. -/
theorem isLinear_of_forall {J : Type*} {h : J → (F s ⟶ F t)} (π : ∀ j, g ⟶ h j)
    (hπ : ∀ {p : F s ⟶ F t} (θ κ : p ⟶ g), (∀ j, θ ≫ π j = κ ≫ π j) → θ = κ)
    (hh : ∀ j, S.IsLinear (h j)) : S.IsLinear g := by
  obtain ⟨θ, hθ⟩ := ((Cells.isHom_cell (S.scalar s)).right g).congr rfl (Strict.id_comp g)
  obtain ⟨κ, hκ⟩ := (Cells.isHom_cell (S.cross g).hom).mul
    (((Cells.isHom_cell (S.scalar t)).left g).congr rfl (Strict.comp_id g))
  rw [IsLinear, ← hθ, ← hκ]
  refine congrArg Cells.cell (hπ θ κ fun j => Cells.cell_injective ?_)
  rw [Cells.cell_comp, Cells.cell_comp, hθ, hκ, ← source_natural, ← target_natural, hh j]

/-- Right adjoints of linear 1-morphisms are linear. -/
theorem IsLinear.rightAdjoint {h : F t ⟶ F s} (hg : S.IsLinear g) (adj : g ⊣ h) :
    S.IsLinear h := by
  have h₀ := Cells.cell_right_triangle adj
  have h₁ := source_natural (S := S) (h ◁ adj.unit)
  have h₂ := congrArg (right h) (source_natural (S := S) adj.counit)
  have h₃ := congrArg (right h) (target_natural (S := S) adj.counit)
  have h₄ := Cells.exchange (S.cross h).hom adj.unit
  have h₅ := congrArg (left h) (source_natural (S := S) adj.unit)
  have h₆ := congrArg (fun x => right h (left h x)) hg
  rw [← Cells.left_cell, Strict.comp_id] at h₁
  simp only [IsLinear, S.cross_comp, cell_cross_id, left_comp_apply, right_comp_apply, map_mul,
    left_right_apply, mul_assoc, one_mul, Cells.left_id_cell, Cells.right_id_cell]
    at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  rw [← mul_one (right h _), ← h₀, ← mul_assoc, ← h₁, mul_assoc, ← h₂, h₃, ← mul_assoc, h₄,
    mul_assoc, reassoc h₆.symm, reassoc h₅, mul_assoc, h₀, mul_one]

/-- Left adjoints of linear 1-morphisms are linear. -/
theorem IsLinear.leftAdjoint {h : F t ⟶ F s} (hg : S.IsLinear g) (adj : h ⊣ g) :
    S.IsLinear h := by
  have h₀ := Cells.cell_left_triangle adj
  have h₀' := congrArg (left (S.mon (F t))) h₀
  have h₂ := congrArg (right h) (target_natural (S := S) adj.unit)
  have h₃ := congrArg (left h) (source_natural (S := S) adj.counit)
  have h₄ := Cells.exchange (S.cross h).hom adj.counit
  have h₆ := congrArg (fun x => right h (left h x)) hg
  simp only [IsLinear, S.cross_comp, cell_cross_id, left_comp_apply, right_comp_apply, map_mul,
    left_right_apply, mul_assoc, one_mul, Cells.left_id_cell, Cells.right_id_cell, map_one]
    at h₀' h₂ h₃ h₄ h₆ ⊢
  rw [← mul_one (right h _), ← h₀, ← mul_assoc, ← h₂, ← h₆, mul_assoc, mul_assoc, ← h₃,
    reassoc h₄.symm, mul_assoc, reassoc h₀', one_mul]

variable (S) in
/-- Values of the strict 2-functor are linear. -/
theorem isLinear_map (f : s ⟶ t) : S.IsLinear ((L.map s t).obj f) := by
  have h₁ := Cells.exchange (M.swap f).hom (S.scalar t)
  have h₂ := congrArg (· * left f (left (M.one t) (Cells.cell (S.scalar t))))
    (S.cross_natural (M.swap f).hom)
  have h₃ := S.act_swap f
  have h₄ := congrArg (right ((L.map s t).obj f)) (S.one_scalar s)
  refine (((Cells.isHom_cell (S.scalar s)).right _).congr rfl (Strict.id_comp _)).eq_of_left
    M.faithful ((Cells.isHom_cell (S.cross _).hom).mul
      (((Cells.isHom_cell (S.scalar t)).left _).congr rfl (Strict.comp_id _)))
        (((isUnit_cell (S.cross (M.one s))).map (right ((L.map s t).obj f))).mul_left_cancel
          ((isUnit_cell (M.swap f)).mul_right_cancel ?_))
  rw [← S.one_scalar t] at h₃
  simp only [S.cross_comp, left_comp_apply, map_mul, left_right_apply, mul_assoc,
    Cells.right_id_cell] at h₁ h₂ h₃ h₄ ⊢
  rw [reassoc h₄, h₃, h₁, h₂]

variable (S) in
/-- The maps are linear. -/
theorem isLinear_mul (s : B) : S.IsLinear (M.mul s) := by
  have h₁ := Cells.exchange (M.unit s).hom (S.scalar s)
  have h₂ := congrArg (· * Cells.cell (S.scalar s)) (S.cross_natural (M.unit s).hom)
  have h₃ := S.act_unit s
  have h₄ := congrArg (right (M.mul s)) (S.one_scalar (F s))
  refine (((Cells.isHom_cell (S.scalar (F s))).right _).congr rfl (Strict.id_comp _)).eq_of_left
    M.faithful ((Cells.isHom_cell (S.cross _).hom).mul
      (((Cells.isHom_cell (S.scalar s)).left _).congr rfl (Strict.comp_id _)))
        (((isUnit_cell (S.cross (M.one (F s)))).map (right (M.mul s))).mul_left_cancel
          ((isUnit_cell (M.unit s)).mul_right_cancel ?_))
  simp only [S.cross_comp, left_comp_apply, map_mul, left_right_apply, mul_assoc,
    Cells.left_id_cell, Cells.right_id_cell, cell_cross_id, one_mul] at h₁ h₂ h₃ h₄ ⊢
  rw [reassoc h₄, h₃, h₁, h₂]

/-- Linear 1-morphisms are closed under isomorphisms. -/
theorem IsLinear.of_iso {g' : F s ⟶ F t} (hg : S.IsLinear g) (e : g' ≅ g) : S.IsLinear g' :=
  isLinear_of_forall (fun _ : Unit => e.hom) (fun _ _ h => (cancel_mono e.hom).1 (h ()))
    fun _ => hg

/-- **1-morphisms that commute with the maps are linear.** -/
theorem isLinear_of_commutes (ν : M.mul s ≫ g ≅ (L.map _ _).obj g ≫ M.mul t) : S.IsLinear g := by
  have h := ((S.isLinear_map g).comp (S.isLinear_mul t)).of_iso ν
  have h₁ := congrArg (right g) (S.isLinear_mul s)
  simp only [IsLinear, S.cross_comp, left_comp_apply, right_comp_apply, map_mul, mul_assoc] at h h₁
  rw [h₁] at h
  have h₂ := ((isUnit_cell (S.cross (M.mul s))).map (right g)).mul_left_cancel h
  obtain ⟨θ, hθ⟩ := ((Cells.isHom_cell (S.scalar s)).right g).congr rfl (Strict.id_comp g)
  obtain ⟨κ, hκ⟩ := (Cells.isHom_cell (S.cross g).hom).mul
    (((Cells.isHom_cell (S.scalar t)).left g).congr rfl (Strict.comp_id g))
  rw [← left_right_apply, ← hθ, ← map_mul, ← hκ] at h₂
  have h₃ := Cells.exchange (M.unit s).hom θ
  have h₄ := Cells.exchange (M.unit s).hom κ
  rw [left_comp_apply, h₂, ← left_comp_apply, h₄, Cells.left_id_cell, Cells.left_id_cell] at h₃
  rw [IsLinear, ← hθ, ← hκ]
  exact (((isUnit_cell (M.unit s)).map (right _)).mul_left_cancel h₃).symm

end Scalars

end FurtherProofs.MultifusionClassification.Multiplication
