/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Functions

/-!
# The line bundle of a unit cocycle

A unit cocycle for a map `m : Z ⟶ S` gives a unit for any two points of `Z` over one point of `S`.
The functions on `Z` that change by these units form a module on `S`.

## Main definitions

* `AlgebraicGeometry.Scheme.UnitCocycle m`: the unit cocycles.
* `AlgebraicGeometry.Scheme.UnitCocycle.sections c U`: the functions that change by the cocycle.
* `AlgebraicGeometry.Scheme.UnitCocycle.line c`: the module of these functions.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S T X Z : Scheme.{u}}

/-- Points over one point of the base lie in the preimages of the same open sets. -/
theorem top_le_congr {m : Z ⟶ S} {x y : T ⟶ Z} (h : x ≫ m = y ≫ m) {U : S.Opens}
    (hx : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U) : ⊤ ≤ y ⁻¹ᵁ m ⁻¹ᵁ U := by
  have h1 := top_le_comp hx
  rw [h] at h1
  exact h1

/-- Functions that agree on an open cover agree. -/
theorem eq_of_restrict_eq (T : Scheme.{u}) {ι : Type*} (V : ι → T.Opens) (hV : ⊤ ≤ ⨆ i, V i)
    {a b : Γ(T, ⊤)} (h : ∀ i, (V i).ι.appTop a = (V i).ι.appTop b) : a = b := by
  let O : TopCat.Sheaf CommRingCat.{u} T := ⟨T.presheaf, T.IsSheaf⟩
  refine O.eq_of_locally_eq' V ⊤ (fun i => homOfLE le_top) hV a b fun i => ?_
  have h1 (r : Γ(T, ⊤)) : (V i).topIso.inv (T.presheaf.map (homOfLE le_top).op r) =
      (V i).ι.appTop r := by
    have h2 := value_topIso_inv (𝟙 _) (T.presheaf.map (homOfLE le_top : V i ⟶ ⊤).op r)
    rw [Scheme.Hom.id_appTop] at h2
    refine h2.trans ((value_map _ le_top _ r).trans ?_)
    rw [value_congr (Category.id_comp _) _ le_top]
    exact congrArg (fun t => t.hom r) (Scheme.Hom.app_eq_appLE (V i).ι).symm
  exact (ConcreteCategory.bijective_of_isIso (V i).topIso.inv).1
    ((h1 a).trans ((h i).trans (h1 b).symm))

/-- A **unit cocycle** for a map `m : Z ⟶ S`: for any two points of `Z` over one point of `S` a
unit, natural and multiplicative. -/
structure UnitCocycle (m : Z ⟶ S) where
  /-- The unit of two points. -/
  unit {T : Scheme.{u}} (x y : T ⟶ Z) (h : x ≫ m = y ≫ m) : Γ(T, ⊤)ˣ
  /-- The units are natural. -/
  map_unit {T' T : Scheme.{u}} (g : T' ⟶ T) (x y : T ⟶ Z) (h : x ≫ m = y ≫ m) :
    g.appTop (unit x y h).val = unit (g ≫ x) (g ≫ y) (by simp only [Category.assoc, h])
  /-- The units are multiplicative. -/
  mul_unit {T : Scheme.{u}} (x y z : T ⟶ Z) (h : x ≫ m = y ≫ m) (h' : y ≫ m = z ≫ m) :
    unit x y h * unit y z h' = unit x z (h.trans h')

namespace UnitCocycle

variable {m : Z ⟶ S} (c : UnitCocycle m)

/-- Equal points have the same unit. -/
theorem unit_congr {x x' y y' : T ⟶ Z} (e : x = x') (e' : y = y') (h : x ≫ m = y ≫ m)
    (h' : x' ≫ m = y' ≫ m) : c.unit x y h = c.unit x' y' h' := by
  subst e e'
  rfl

/-- The functions that change by the cocycle. -/
def sections (U : S.Opens) : AddSubgroup Γ(Z, m ⁻¹ᵁ U) where
  carrier := {f | ∀ {T : Scheme.{u}} (x y : T ⟶ Z) (h : x ≫ m = y ≫ m) (hx : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ m ⁻¹ᵁ U), x.value hx f = c.unit x y h * y.value hy f}
  zero_mem' x y h hx hy := by simp only [map_zero, mul_zero]
  add_mem' hf hg _ x y h hx hy := by
    rw [map_add, map_add, mul_add, hf x y h hx hy, hg x y h hx hy]
  neg_mem' hf _ x y h hx hy := by rw [map_neg, map_neg, mul_neg, hf x y h hx hy]

variable {c} in
/-- The values at two points over one point of the base differ by the unit. -/
theorem value_eq {U : S.Opens} (f : c.sections U) (x y : T ⟶ Z) (h : x ≫ m = y ≫ m)
    (hx : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ m ⁻¹ᵁ U) :
    x.value hx f.1 = c.unit x y h * y.value hy f.1 :=
  f.2 x y h hx hy

instance (U : S.Opens) : SMul Γ(S, U) (c.sections U) where
  smul r f := ⟨m.app U r * f.1, fun {T} x y h hx hy => by
    rw [map_mul, map_mul, value_app, value_app, value_congr h _ (top_le_comp hy),
      value_eq f x y h hx hy, mul_left_comm]⟩

theorem smul_val {U : S.Opens} (r : Γ(S, U)) (f : c.sections U) :
    (r • f).1 = m.app U r * f.1 :=
  rfl

instance (U : S.Opens) : Module Γ(S, U) (c.sections U) where
  one_smul f := Subtype.ext (by rw [smul_val, map_one, one_mul])
  mul_smul r s f := Subtype.ext (by simp only [smul_val, map_mul, mul_assoc])
  smul_zero r := Subtype.ext (mul_zero _)
  smul_add r f g := Subtype.ext (mul_add _ _ _)
  add_smul r s f := Subtype.ext (by
    rw [smul_val, map_add, add_mul]; rfl)
  zero_smul f := Subtype.ext (by rw [smul_val, map_zero, zero_mul]; rfl)

/-- Restriction to a smaller open set. -/
def restrict {U V : S.Opens} (i : V ≤ U) : c.sections U →+ c.sections V where
  toFun f := ⟨Z.presheaf.map (homOfLE (m.preimage_mono i)).op f.1, fun {T} x y h hx hy => by
    rw [value_map, value_map]
    exact value_eq f x y h _ _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ _ _)

/-- The functions that change by the cocycle, as a presheaf. -/
def presheafAb : TopCat.Presheaf Ab.{u} S where
  obj U := AddCommGrpCat.of (c.sections U.unop)
  map i := AddCommGrpCat.ofHom (c.restrict i.unop.le)
  map_id U := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f => Subtype.ext <|
    ConcreteCategory.congr_hom (Z.presheaf.map_id (op (m ⁻¹ᵁ U.unop))) f.1
  map_comp i j := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f => Subtype.ext <|
    ConcreteCategory.congr_hom (Z.presheaf.map_comp (homOfLE (m.preimage_mono i.unop.le)).op
      (homOfLE (m.preimage_mono j.unop.le)).op) f.1

/-- The functions that change by the cocycle, as a presheaf of modules. -/
def presheafModules : S.PresheafOfModules :=
  letI (U : (Opens S)ᵒᵖ) : Module (S.ringCatSheaf.obj.obj U) (c.presheafAb.obj U) :=
    inferInstanceAs (Module Γ(S, U.unop) (c.sections U.unop))
  _root_.PresheafOfModules.ofPresheaf (R := S.ringCatSheaf.obj) c.presheafAb
    fun U U' i r f => Subtype.ext <| by
      refine (map_mul (Z.presheaf.map (homOfLE (m.preimage_mono i.unop.le)).op).hom _ _).trans ?_
      exact congrArg (· * _) (ConcreteCategory.congr_hom (m.naturality i) r).symm

/-- Functions that change by the cocycle glue. -/
theorem isSheaf_presheafAb : TopCat.Presheaf.IsSheaf c.presheafAb := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let O : TopCat.Sheaf CommRingCat.{u} Z := ⟨Z.presheaf, Z.IsSheaf⟩
  have hcov : m ⁻¹ᵁ iSup U ≤ ⨆ i, m ⁻¹ᵁ U i := (m.preimage_iSup U).le
  obtain ⟨g, hg, hg'⟩ := O.existsUnique_gluing' (fun i => m ⁻¹ᵁ U i) (m ⁻¹ᵁ iSup U)
    (fun i => homOfLE (m.preimage_mono (le_iSup U i))) hcov (fun i => (s i).1)
    fun i j => congrArg Subtype.val (hs i j)
  refine ⟨⟨g, fun {T} x y h hx hy => ?_⟩, fun i => Subtype.ext (hg i), fun t ht => Subtype.ext
    (hg' t.1 fun i => congrArg Subtype.val (ht i))⟩
  refine T.eq_of_restrict_eq (fun i => x ⁻¹ᵁ m ⁻¹ᵁ U i) ?_ fun i => ?_
  · exact hx.trans ((x.preimage_mono hcov).trans (x.preimage_iSup _).le)
  · have hi : ⊤ ≤ ((x ⁻¹ᵁ m ⁻¹ᵁ U i).ι ≫ x) ⁻¹ᵁ m ⁻¹ᵁ U i := by
      rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
    have hxy : ((x ⁻¹ᵁ m ⁻¹ᵁ U i).ι ≫ x) ≫ m = ((x ⁻¹ᵁ m ⁻¹ᵁ U i).ι ≫ y) ≫ m := by
      rw [Category.assoc, h, Category.assoc]
    have hi' := top_le_congr hxy hi
    have key {T : Scheme.{u}} (z : T ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ m ⁻¹ᵁ U i)
        (hz' : ⊤ ≤ z ⁻¹ᵁ m ⁻¹ᵁ iSup U) : z.value hz' g = z.value hz (s i).1 := by
      rw [← hg i]
      exact (value_map z (m.preimage_mono (le_iSup U i)) hz g).symm
    rw [map_mul, appTop_value, appTop_value, c.map_unit, key _ hi, key _ hi',
      value_eq (s i) _ _ hxy hi hi']

/-- The **line bundle of a unit cocycle**: the functions on `Z` that change by the cocycle. -/
def line : S.Modules where
  val := c.presheafModules
  isSheaf := c.isSheaf_presheafAb

end UnitCocycle

end AlgebraicGeometry.Scheme
