/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.AdjunctTransfer
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Natural maps commute with classes up to a sign

Let `α_X : Φ X ⟶ (Φ' X)⟦n⟧` be natural on the objects of a property `Q` closed under extensions,
for triangulated `Φ` and `Φ'`, with no compatibility with the shift assumed. If no map joins
`(Φ Y)⟦1⟧` to `(Φ' X)⟦n⟧` when `X` lies in degrees at least `i` and `Y` in degrees at most `j ≤ i`,
then `α` commutes with every class `y : X ⟶ Y⟦m⟧`, `j < i + m`, up to `(-1) ^ (n m)`. So one
endomorphism moves classes of all degrees along a family of classes.

## Main results

* `LanglandsSatake.map_comp_eq_negOnePow_smul_comp`
* `LanglandsSatake.eq_zero_of_isSplitEpi_adjunct`
* `LanglandsSatake.exists_mapExactFunctor_comp_eq_of_signed`
-/

universe w w₁ w₂ w₃ t t₁ t₂ t₃ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

section Signed

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₁} [Category.{v₁} D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (Φ Φ' : D ⥤ D') [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ'.CommShift ℤ] [Φ'.IsTriangulated]
  {Q : ObjectProperty D} {n : ℤ} (α : ∀ X, Q X → ShiftedHom (Φ.obj X) (Φ'.obj X) n)
  (hnat : ∀ {X Y : D} (hX : Q X) (hY : Q Y) (f : X ⟶ Y),
    Φ.map f ≫ α Y hY = α X hX ≫ (Φ'.map f)⟦n⟧' )
  (hext : ∀ T ∈ distTriang D, Q T.obj₁ → Q T.obj₃ → Q T.obj₂)

include hnat hext in
/-- Natural maps commute with a class of degree one up to the sign of their degree, when no map
joins the shifted value at its target to the value at its source. -/
theorem map_comp_eq_negOnePow_smul_comp_one {X Y : D} (hX : Q X) (hY : Q Y)
    (f : ShiftedHom X Y (1 : ℤ))
    (hzero : ∀ x : (Φ.obj Y)⟦(1 : ℤ)⟧ ⟶ (Φ'.obj X)⟦n⟧, x = 0) {l : ℤ} (hl : n + 1 = l)
    (hl' : 1 + n = l) :
    (f.map Φ).comp (α Y hY) hl = n.negOnePow • (α X hX).comp (f.map Φ') hl' := by
  subst hl'
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle₂ f
  have hC : Q C := hext _ hT hY hX
  let T₁ := Φ.mapTriangle.obj (Triangle.mk g h f)
  let T₂ := (Triangle.shiftFunctor D' n).obj (Φ'.mapTriangle.obj (Triangle.mk g h f))
  have h₁ : T₁ ∈ distTriang D' := Φ.map_distinguished _ hT
  have h₂ : T₂ ∈ distTriang D' := Triangle.shift_distinguished _ (Φ'.map_distinguished _ hT) n
  let a : T₁.obj₁ ⟶ T₂.obj₁ := α Y hY
  let b : T₁.obj₂ ⟶ T₂.obj₂ := n.negOnePow • α C hC
  let e : T₁.obj₃ ⟶ T₂.obj₃ := α X hX
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _ h₁ h₂ a b (by
    change Φ.map g ≫ (n.negOnePow • α C hC) = α Y hY ≫ (n.negOnePow • (Φ'.map g)⟦n⟧' )
    rw [Linear.comp_units_smul, Linear.comp_units_smul, hnat hY hC g])
  have hc : c = e := by
    have h0 : T₁.mor₂ ≫ (c - e) = 0 := by
      rw [Preadditive.comp_sub, hc₂]
      change (n.negOnePow • α C hC) ≫ (n.negOnePow • (Φ'.map h)⟦n⟧' ) - Φ.map h ≫ α X hX = 0
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, hnat hC hX h,
        ← Int.negOnePow_add, Int.negOnePow_even _ ⟨n, rfl⟩, one_smul, sub_self]
    obtain ⟨x, hx⟩ := Triangle.yoneda_exact₃ T₁ h₁ (c - e) h0
    have hx0 : x = 0 := hzero x
    rw [hx0, comp_zero] at hx
    exact sub_eq_zero.1 hx
  subst hc
  have h : f.map Φ ≫ (α Y hY)⟦(1 : ℤ)⟧' = α X hX ≫ (n.negOnePow • (f.map Φ')⟦n⟧' ≫
      (shiftFunctorComm D' 1 n).hom.app _) := hc₃
  erw [Linear.comp_units_smul] at h
  unfold ShiftedHom.comp
  erw [reassoc_of% h, Linear.units_smul_comp]
  congr 1
  rw [shiftFunctorComm_eq D' 1 n (1 + n) rfl]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

variable (A B : ℤ → ObjectProperty D) (hAQ : ∀ {i X}, A i X → Q X) (hBQ : ∀ {j Y}, B j Y → Q Y)
  (hAs : ∀ {i X}, A i X → A (i + 1) (X⟦(-1 : ℤ)⟧))
  (hBs : ∀ {j Y} (m : ℕ), B j Y → B (j - m) (Y⟦(m : ℤ)⟧))
  (hzero : ∀ {i j X Y}, A i X → B j Y → j ≤ i →
    ∀ x : (Φ.obj Y)⟦(1 : ℤ)⟧ ⟶ (Φ'.obj X)⟦n⟧, x = 0)

include hnat hext hAs hBs hzero in
/-- **Natural maps commute with classes up to a sign**: with no map from higher to lower degrees,
naturality on a property closed under extensions is compatibility with every class. -/
theorem map_comp_eq_negOnePow_smul_comp {m : ℕ} {i j : ℤ} {X Y : D} (hX : A i X) (hY : B j Y)
    (hij : 0 < m → j + 1 ≤ i + m) (y : ShiftedHom X Y (m : ℤ)) {l : ℤ} (h : n + m = l)
    (h' : (m : ℤ) + n = l) :
    (y.map Φ).comp (α Y (hBQ hY)) h =
      (n * m).negOnePow • (α X (hAQ hX)).comp (y.map Φ') h' := by
  induction m generalizing i X l with
  | zero =>
    obtain ⟨f, rfl⟩ := (ShiftedHom.homEquiv ((0 : ℕ) : ℤ) Nat.cast_zero).surjective y
    obtain rfl : n = l := by simpa using h
    simp only [ShiftedHom.homEquiv_apply, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp,
      ShiftedHom.comp_mk₀, Nat.cast_zero, mul_zero, Int.negOnePow_zero, one_smul]
    exact hnat (hAQ hX) (hBQ hY) f
  | succ m ih =>
    have hX' := hAs hX
    have hY' := hBs m hY
    let u : ShiftedHom X (X⟦(-1 : ℤ)⟧) (1 : ℤ) :=
      (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by omega)).inv.app X
    obtain ⟨y', hy'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
      ((shiftFunctorCompIsoId D (-1 : ℤ) 1 (by omega)).hom.app X ≫ y ≫
        (shiftFunctorAdd' D (m : ℤ) 1 ((m + 1 : ℕ) : ℤ) (by omega)).hom.app Y)
    let yₘ : ShiftedHom (X⟦(-1 : ℤ)⟧) Y (m : ℤ) := y'
    let y₀ : ShiftedHom X (Y⟦(m : ℤ)⟧) (1 : ℤ) :=
      u.comp (ShiftedHom.mk₀ (0 : ℤ) rfl y') (zero_add 1)
    let v : ShiftedHom (Y⟦(m : ℤ)⟧) Y (m : ℤ) := 𝟙 _
    have hv : yₘ = (ShiftedHom.mk₀ (0 : ℤ) rfl y').comp v (add_zero _) := by
      rw [ShiftedHom.mk₀_comp]
      exact (Category.comp_id _).symm
    have hy : y = u.comp yₘ (by omega) := by
      simp only [ShiftedHom.comp, u, yₘ]
      rw [hy']
      simp
    have hcomp : ∀ {T U V : D'} {a b c : ℤ} (x : ShiftedHom T U a) (z : ShiftedHom U V b)
        (hc : b + a = c) (r : ℤˣ), x.comp (r • z) hc = r • x.comp z hc := fun x z hc r => by
      simp [ShiftedHom.comp, Units.smul_def]
    have hsmul : ∀ {T U V : D'} {a b c : ℤ} (x : ShiftedHom T U a) (z : ShiftedHom U V b)
        (hc : b + a = c) (r : ℤˣ), (r • x).comp z hc = r • x.comp z hc := fun x z hc r => by
      simp [ShiftedHom.comp, Units.smul_def]
    have h0 : ((ShiftedHom.mk₀ (0 : ℤ) rfl y').map Φ).comp (α _ (hBQ hY')) (add_zero n) =
        (α _ (hAQ hX')).comp ((ShiftedHom.mk₀ (0 : ℤ) rfl y').map Φ') (zero_add n) := by
      rw [ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
      exact hnat (hAQ hX') (hBQ hY') y'
    have h1 := map_comp_eq_negOnePow_smul_comp_one Φ Φ' α hnat hext (hAQ hX) (hBQ hY') y₀
      (hzero hX hY' (by have := hij (Nat.succ_pos m); omega))
      (l := n + 1) rfl (add_comm _ _)
    have hm := ih hX' (fun _ => by have := hij (Nat.succ_pos m); push_cast at this; omega) yₘ
      (l := n + m) rfl (add_comm _ _)
    rw [hy, ShiftedHom.map_comp,
      ShiftedHom.comp_assoc (u.map Φ) (yₘ.map Φ) (α Y (hBQ hY)) _ (rfl : n + (m : ℤ) = _)
        (by omega), hm, hcomp]
    conv_lhs => rw [hv, ShiftedHom.map_comp,
      ← ShiftedHom.comp_assoc (α _ (hAQ hX')) _ (v.map Φ') (zero_add n) _ (by omega), ← h0,
      ShiftedHom.comp_assoc _ (α _ (hBQ hY')) (v.map Φ') (add_zero n) (add_comm (m : ℤ) n)
        (by omega),
      ← ShiftedHom.comp_assoc (u.map Φ) ((ShiftedHom.mk₀ (0 : ℤ) rfl y').map Φ) _ (zero_add 1) _
        (by omega),
      ← ShiftedHom.map_comp,
      ← ShiftedHom.comp_assoc (y₀.map Φ) (α _ (hBQ hY')) (v.map Φ') rfl _
        (by omega), h1]
    rw [hsmul, smul_smul, ← Int.negOnePow_add,
      ShiftedHom.comp_assoc (α X (hAQ hX)) (y₀.map Φ') (v.map Φ') _
        (show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega) (by omega),
      ← ShiftedHom.map_comp,
      ShiftedHom.comp_assoc u (ShiftedHom.mk₀ (0 : ℤ) rfl y') v _ (add_zero _) (by omega)]
    congr 2
    · rw [← mul_add_one]; simp
    · rw [hv]

end Signed

/-- When the maps `p X` split, no nonzero map leads to the adjuncts when none leads to their
sources. -/
theorem eq_zero_of_isSplitEpi_adjunct {A B : Type*} [Category A] [Category B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] {F : A ⥤ B} {R : B ⥤ A} (adj : F ⊣ R)
    [F.PreservesZeroMorphisms] {V T : A} {W : B} (p : T ⟶ R.obj W) [IsSplitEpi p]
    (h : ∀ a : V ⟶ T, a = 0) (f : F.obj V ⟶ W) : f = 0 := by
  have h1 : adj.homEquiv V W f = 0 := by
    rw [← Category.comp_id (adj.homEquiv V W f), ← IsSplitEpi.id p, ← Category.assoc,
      h (adj.homEquiv V W f ≫ section_ p), zero_comp]
  rw [← (adj.homEquiv V W).symm_apply_apply f, h1, Adjunction.homEquiv_counit, Functor.map_zero,
    zero_comp]

section Exact

variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B] [HasDerivedCategory.{t} B]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A] [HasDerivedCategory.{t₁} A]
  {C : Type u₂} [Category.{v₂} C] [Abelian C] [HasExt.{w₂} C] [HasDerivedCategory.{t₂} C]
  (G : B ⥤ A) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasExt.{w₃} A']
  [HasDerivedCategory.{t₃} A']
  (G' : B ⥤ A') [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (F' : A' ⥤ C) [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  {O N : B} {n : ℕ}
  (β₀ : ShiftedHom ((G.mapDerivedCategory ⋙ F.mapDerivedCategory).obj ((singleFunctor B 0).obj O))
    ((G'.mapDerivedCategory ⋙ F'.mapDerivedCategory).obj ((singleFunctor B 0).obj O)) (n : ℤ))
  (β : ShiftedHom ((G.mapDerivedCategory ⋙ F.mapDerivedCategory).obj ((singleFunctor B 0).obj N))
    ((G'.mapDerivedCategory ⋙ F'.mapDerivedCategory).obj ((singleFunctor B 0).obj N)) (n : ℤ))
  (hsign : ∀ (m : ℕ) (y : ShiftedHom ((singleFunctor B 0).obj O) ((singleFunctor B 0).obj N) (m : ℤ))
      (l : ℤ) (h : (n : ℤ) + m = l) (h' : (m : ℤ) + n = l),
    (y.map (G.mapDerivedCategory ⋙ F.mapDerivedCategory)).comp β h =
      ((n : ℤ) * m).negOnePow •
        β₀.comp (y.map (G'.mapDerivedCategory ⋙ F'.mapDerivedCategory)) h')
  (hsurj : ∀ f : ShiftedHom
      ((G.mapDerivedCategory ⋙ F.mapDerivedCategory).obj ((singleFunctor B 0).obj N))
      ((G'.mapDerivedCategory ⋙ F'.mapDerivedCategory).obj ((singleFunctor B 0).obj N)) (n : ℤ),
    ∃ g, (G.mapDerivedCategory ⋙ F.mapDerivedCategory).map g ≫ β = f)

include hsign hsurj in
/-- **Classes moved along a family of classes, uniformly in the degree.** One class `b` serves
every family `φ`, and one endomorphism every degree: `G y · φ` is `(-1) ^ (n m)` times `b`
followed by the image of `y` and the endomorphism, for `y` of degree `m`. -/
theorem exists_mapExactFunctor_comp_eq_of_signed :
    ∃ b : Ext.{w₂} (F.obj (G.obj O)) (F'.obj (G'.obj O)) n,
      ∀ φ : Ext.{w₂} (F.obj (G.obj N)) (F'.obj (G'.obj N)) n, ∃ g : N ⟶ N,
        ∀ (m : ℕ) (y : Ext.{w} O N m) (l : ℕ) (h : m + n = l),
          ((y.mapExactFunctor G).mapExactFunctor F).comp φ h =
            ((-1 : ℤ) ^ (n * m)) • b.comp
              (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor G').mapExactFunctor F')
              (show n + m = l by omega) := by
  let e := mapDerivedPairSingleIso G F
  let e' := mapDerivedPairSingleIso G' F'
  obtain ⟨b, hb⟩ : ∃ b : Ext.{w₂} (F.obj (G.obj O)) (F'.obj (G'.obj O)) n,
      b.hom = (e O).inv ≫ β₀ ≫ (e' O).hom⟦(n : ℤ)⟧' :=
    Ext.homEquiv.surjective _
  refine ⟨b, fun φ => ?_⟩
  obtain ⟨g, hg⟩ := hsurj ((e N).hom ≫ φ.hom ≫ (e' N).inv⟦(n : ℤ)⟧' )
  obtain ⟨g, rfl⟩ := (singleFunctor B 0).map_surjective g
  refine ⟨g, fun m y l h => Ext.ext ?_⟩
  subst h
  have hsmul : ∀ {X Y : C} {p : ℕ} (a : ℤ) (x : Ext X Y p), (a • x).hom = a • x.hom :=
    fun a x => map_zsmul Ext.homAddEquiv a x
  have hy : (y.comp (Ext.mk₀ g) (add_zero m)).hom =
      y.hom ≫ ((singleFunctor B 0).map g)⟦(m : ℤ)⟧' := by
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  have hφ : φ.hom = (e N).inv ≫ ((e N).hom ≫ φ.hom ≫ (e' N).inv⟦(n : ℤ)⟧' ) ≫
      (e' N).hom⟦(n : ℤ)⟧' := by
    simp [← Functor.map_comp]
  have key := hsign m (y.comp (Ext.mk₀ g) (add_zero m)).hom ((m + n : ℕ) : ℤ) (by omega) (by omega)
  rw [hy] at key
  rw [hsmul, Ext.comp_hom, Ext.comp_hom, mapExactFunctor_mapExactFunctor_hom,
    mapExactFunctor_mapExactFunctor_hom, hy, hb, hφ, ← hg]
  refine (shiftedHom_conj_comp (e O) (e N) (e' N) _ _ _).trans ?_
  rw [shiftedHom_conj_comp (e O) (e' O) (e' N)]
  have h2 : ShiftedHom.comp (y.hom.map (G.mapDerivedCategory ⋙ F.mapDerivedCategory))
      (show ShiftedHom _ _ (n : ℤ) from
        (G.mapDerivedCategory ⋙ F.mapDerivedCategory).map ((singleFunctor B 0).map g) ≫ β)
      (show (n : ℤ) + m = ((m + n : ℕ) : ℤ) by omega) =
      ShiftedHom.comp (ShiftedHom.map (show ShiftedHom ((singleFunctor B 0).obj O)
        ((singleFunctor B 0).obj N) (m : ℤ) from y.hom ≫ ((singleFunctor B 0).map g)⟦(m : ℤ)⟧' )
          (G.mapDerivedCategory ⋙ F.mapDerivedCategory)) β (by omega) := by
    simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
    rw [← Functor.commShiftIso_hom_naturality_assoc]
  rw [h2, key, Linear.units_smul_comp, Linear.comp_units_smul, Units.smul_def,
    Int.negOnePow_def]
  simp only [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end Exact

end LanglandsSatake

end
