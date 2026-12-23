/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.TensorCat.GroupAction

/-!
# Isomorphisms over the elements of an acting group

Let a group act on a monoidal category by functors `F a`.  An isomorphism `X ≅ F a Y` is one from
`X` to `Y` over the element `a`.  These isomorphisms are composed, the elements being multiplied,
and tensor products and duals are compatible with this.

## Main definitions

* `FurtherTheory.GraphHQFT.transIso`: composition along a monoidal isomorphism `F' ⋙ F ≅ H`.
* `TensorCat.GroupAction.compIso`, `leftDivIso`, `rightDivIso`: composition and division over the
  elements of a group.

## Main results

* `FurtherTheory.GraphHQFT.tensorIso_transIso`, `signedIso_transIso`: tensor products and duals of
  composites.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] {F F' H : C ⥤ C} (θ : F' ⋙ F ≅ H)

/-- The composite of isomorphisms to values of functors. -/
def transIso {X Y Z : C} (f : X ≅ F.obj Y) (g : Y ≅ F'.obj Z) : X ≅ H.obj Z :=
  f ≪≫ F.mapIso g ≪≫ θ.app Z

theorem comp_transIso_hom {X Y Z X' Y' Z' : C} {f : X ≅ F.obj Y} {f' : X' ≅ F.obj Y'}
    {g : Y ≅ F'.obj Z} {g' : Y' ≅ F'.obj Z'} {l : X ⟶ X'} {n : Y ⟶ Y'} {m : Z ⟶ Z'}
    (hl : l ≫ f'.hom = f.hom ≫ F.map n) (hn : n ≫ g'.hom = g.hom ≫ F'.map m) :
    l ≫ (transIso θ f' g').hom = (transIso θ f g).hom ≫ H.map m := by
  have hm := θ.hom.naturality m
  simp only [Functor.comp_map] at hm
  simp only [transIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% hl, ← Functor.map_comp_assoc, hn, Functor.map_comp_assoc, hm]

theorem transIso_leftUnitor {F : C ⥤ C} {X Y Z : C} (f : X ≅ F.obj Y) (g : Y ≅ Z) :
    transIso (Functor.leftUnitor F) (F' := 𝟭 C) f g = f ≪≫ F.mapIso g := by
  ext
  simp [transIso]

theorem transIso_rightUnitor {F : C ⥤ C} {X Y Z : C} (f : X ≅ Y) (g : Y ≅ F.obj Z) :
    transIso F.rightUnitor (F := 𝟭 C) f g = f ≪≫ g := by
  ext
  simp [transIso]

theorem transIso_id {X Y Z : C} (f : X ≅ (𝟭 C).obj Y) (g : Y ≅ (𝟭 C).obj Z) :
    transIso (Functor.leftUnitor (𝟭 C)) f g = f ≪≫ g := by
  ext
  simp [transIso]

variable [MonoidalCategory C] [F.Monoidal] [F'.Monoidal] [H.Monoidal] [NatTrans.IsMonoidal θ.hom]

theorem transIso_tensor {X Y Z X' Y' Z' : C} (f : X ≅ F.obj Y) (g : Y ≅ F'.obj Z)
    (f' : X' ≅ F.obj Y') (g' : Y' ≅ F'.obj Z') :
    (transIso θ f g ⊗ᵢ transIso θ f' g') ≪≫ Functor.Monoidal.μIso H Z Z' =
      transIso θ ((f ⊗ᵢ f') ≪≫ Functor.Monoidal.μIso F Y Y')
        ((g ⊗ᵢ g') ≪≫ Functor.Monoidal.μIso F' Z Z') := by
  ext
  have ht := NatTrans.IsMonoidal.tensor (τ := θ.hom) Z Z'
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_obj] at ht
  simp only [transIso, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom, Iso.app_hom,
    Functor.Monoidal.μIso_hom, Functor.map_comp, Category.assoc, ← tensorHom_comp_tensorHom]
  rw [← ht, Functor.LaxMonoidal.μ_natural_assoc]

theorem transIso_unit : Functor.Monoidal.εIso H =
    transIso θ (Functor.Monoidal.εIso F) (Functor.Monoidal.εIso F') := by
  ext
  have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at hu
  simp [transIso, hu]

/-- Tensor products of composites. -/
theorem tensorIso_transIso : ∀ {m n l : ℕ} {X : Fin m → C} {Y : Fin n → C} {Z : Fin l → C}
    (h₁ : m = n) (h₂ : n = l) (h₃ : m = l) (f : ∀ i, X i ≅ F.obj (Y (i.cast h₁)))
    (g : ∀ i, Y i ≅ F'.obj (Z (i.cast h₂))),
      tensorIso H h₃ (fun i => transIso θ (f i) (g (i.cast h₁))) =
        transIso θ (tensorIso F h₁ f) (tensorIso F' h₂ g)
  | 0, 0, 0, _, _, _, _, _, _, _, _ => transIso_unit θ
  | m + 1, n + 1, l + 1, X, Y, Z, h₁, h₂, h₃, f, g => by
    have ih := tensorIso_transIso (X := fun i => X i.succ) (Y := fun i => Y i.succ)
      (Z := fun i => Z i.succ) (Nat.succ.inj h₁) (Nat.succ.inj h₂) (Nat.succ.inj h₃)
      (fun i => f i.succ) (fun i => g i.succ)
    have ht := transIso_tensor θ (Y := Y 0) (Z := Z 0) (f 0) (g 0)
      (tensorIso F (Y := fun i => Y i.succ) (Nat.succ.inj h₁) fun i => f i.succ)
      (tensorIso F' (Y := fun i => Z i.succ) (Nat.succ.inj h₂) fun i => g i.succ)
    rw [← ih] at ht
    exact ht

/-- Isomorphisms compatible with evaluations are composed. -/
theorem transIso_evaluation {X Y Z X' Y' Z' : C} [ExactPairing X X'] [ExactPairing Y Y']
    [ExactPairing Z Z'] {f : X ≅ F.obj Y} {g : Y ≅ F'.obj Z} {f' : X' ≅ F.obj Y'}
    {g' : Y' ≅ F'.obj Z'}
    (hf : (f'.hom ⊗ₘ f.hom) ≫ μ F Y' Y ≫ F.map (ε_ Y Y') ≫ η F = ε_ X X')
    (hg : (g'.hom ⊗ₘ g.hom) ≫ μ F' Z' Z ≫ F'.map (ε_ Z Z') ≫ η F' = ε_ Y Y') :
    ((transIso θ f' g').hom ⊗ₘ (transIso θ f g).hom) ≫ μ H Z' Z ≫ H.map (ε_ Z Z') ≫ η H =
      ε_ X X' := by
  have ht := congrArg Iso.hom (transIso_tensor θ f' g' f g)
  have hn := θ.hom.naturality (ε_ Z Z')
  have hu : θ.hom.app (𝟙_ C) ≫ η H = F.map (η F') ≫ η F :=
    NatTrans.IsMonoidal.app_unit_comp_η θ.hom
  simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom, transIso,
    Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc, Functor.comp_map] at ht hn ⊢
  rw [reassoc_of% ht, ← reassoc_of% hn, hu, ← hf, ← hg]
  simp only [Functor.map_comp, Category.assoc]

variable [RightRigidCategory C]

/-- The isomorphism of duals is compatible with the evaluations. -/
theorem signedIso_false (F : C ⥤ C) [F.Monoidal] {X Y : C} (f : X ≅ F.obj Y) (h : false = false) :
    ((signedIso F f h).hom ⊗ₘ f.hom) ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F =
      ε_ X (Xᘁ : C) := by
  let _ := Functor.Monoidal.mapExactPairing F Y (Yᘁ : C)
  have h := RibbonCategory.rightDualIso_hom_whiskerRight_evaluation
    (inferInstance : ExactPairing X (Xᘁ : C)) (exactPairingCongrLeft (Y := F.obj (Yᘁ : C)) f)
  rw [← h, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rfl

/-- The isomorphism of duals is the only morphism compatible with the evaluations. -/
theorem signedIso_eq (F : C ⥤ C) [F.Monoidal] {X Y : C} (f : X ≅ F.obj Y) (h : false = false)
    (g : (Xᘁ : C) ⟶ F.obj (Yᘁ : C))
    (hg : (g ⊗ₘ f.hom) ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F = ε_ X (Xᘁ : C)) :
    (signedIso F f h).hom = g := by
  let _ := Functor.Monoidal.mapExactPairing F Y (Yᘁ : C)
  let _ := exactPairingCongrLeft (Y := F.obj (Yᘁ : C)) f
  apply RibbonCategory.whiskerRight_evaluation_injective (Y := X) (Y' := F.obj (Yᘁ : C))
  have h₁ := signedIso_false F f h
  rw [← hg, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def] at h₁
  simp only [Category.assoc] at h₁
  exact h₁

/-- Duals of composites. -/
theorem signedIso_transIso {X Y Z : C} (f : X ≅ F.obj Y) (g : Y ≅ F'.obj Z) :
    ∀ {e e' e'' : Bool} (h₁ : e = e') (h₂ : e' = e'') (h₃ : e = e''),
      signedIso H (transIso θ f g) h₃ = transIso θ (signedIso F f h₁) (signedIso F' g h₂)
  | true, true, true, _, _, _ => rfl
  | false, false, false, h₁, h₂, _ => Iso.ext (signedIso_eq _ _ _ _
      (transIso_evaluation θ (X' := (Xᘁ : C)) (Y' := (Yᘁ : C)) (Z' := (Zᘁ : C))
        (f' := signedIso F f h₁) (g' := signedIso F' g h₂) (signedIso_false F f h₁)
        (signedIso_false F' g h₂)))

end FurtherTheory.GraphHQFT

namespace TensorCat.GroupAction

open FurtherTheory.GraphHQFT

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a b c d e : G} {X Y Z V : C}

/-- Acting by `b` and then by `a` is acting by their product. -/
def mulIso (h : a * b = c) : T.F b ⋙ T.F a ≅ T.F c :=
  T.γ a b ≪≫ T.congrIso h

instance (h : a * b = c) : NatTrans.IsMonoidal (T.mulIso h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((T.γ a b).hom ≫ (T.congrIso h).hom))

/-- The composite of isomorphisms over `a` and over `b`, an isomorphism over `a * b`. -/
def compIso (h : a * b = c) (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) : X ≅ (T.F c).obj Z :=
  transIso (T.mulIso h) f g

theorem compIso_rfl (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) :
    T.compIso rfl f g = f ≪≫ (T.F a).mapIso g ≪≫ (T.γ a b).app Z := by
  ext
  simp [compIso, transIso, mulIso, congrIso]

/-- Composition is associative. -/
theorem compIso_assoc (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) (k : Z ≅ (T.F c).obj V)
    (hab : a * b = d) (hd : d * c = e) {m : G} (hbc : b * c = m) (hm : a * m = e) :
    T.compIso hd (T.compIso hab f g) k = T.compIso hm f (T.compIso hbc g k) := by
  subst hab hbc hd
  ext
  have h₁ := (T.γ a b).hom.naturality k.hom
  have h₂ := T.assoc a b c V
  simp only [Functor.comp_map] at h₁
  simp only [compIso, transIso, mulIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    NatTrans.comp_app, congrIso_hom_app, Functor.map_comp, Category.assoc, eqToHom_refl,
    Category.comp_id]
  rw [← reassoc_of% h₁, h₂]

/-- The isomorphism over `1` of the unit of the action is neutral on the left. -/
theorem unitIso_compIso (h : 1 * a = a) (f : X ≅ (T.F a).obj Y) :
    T.compIso h (T.unitIso.app X).symm f = f := by
  ext
  have h₁ := T.unitIso.inv.naturality f.hom
  have h₂ := T.unitIso_hom_app_F a Y
  simp only [Functor.id_map] at h₁
  simp only [compIso, transIso, mulIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    NatTrans.comp_app, congrIso_hom_app, Iso.symm_hom, Iso.app_inv]
  rw [← h₂, ← reassoc_of% h₁, Iso.inv_hom_id_app]
  exact Category.comp_id _

theorem compIso_left_inj (h : a * b = c) {f f' : X ≅ (T.F a).obj Y} (g : Y ≅ (T.F b).obj Z)
    (H : T.compIso h f g = T.compIso h f' g) : f = f' := by
  ext
  rw [← cancel_mono ((T.F a).mapIso g ≪≫ (T.mulIso h).app Z).hom]
  exact congrArg Iso.hom H

/-- The isomorphism over `1` of the unit of the action is neutral on the right. -/
theorem compIso_unitIso (h : a * 1 = a) (f : X ≅ (T.F a).obj Y) :
    T.compIso h f (T.unitIso.app Y).symm = f := by
  refine T.compIso_left_inj (b := 1) (c := a) h (T.unitIso.app Y).symm ?_
  rw [T.compIso_assoc _ _ _ h h (one_mul 1) h, unitIso_compIso]

theorem transIso_compIso {Y' : C} (h : a * b = c) (f : X ≅ (T.F a).obj Y) (k : Y ≅ Y')
    (g : Y' ≅ (T.F b).obj Z) :
    T.compIso h (transIso (Functor.leftUnitor _) (F' := 𝟭 C) f k) g = T.compIso h f (k ≪≫ g) := by
  ext
  simp [compIso, transIso]

/-- A comparison of the last objects moves through a composite. -/
theorem compIso_transIso (h : a * b = c) (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z)
    (k : Z ≅ V) : T.compIso h f (transIso (Functor.leftUnitor _) (F' := 𝟭 C) g k) =
      transIso (Functor.leftUnitor _) (F' := 𝟭 C) (T.compIso h f g) k := by
  ext
  have hn := (T.mulIso h).hom.naturality k.hom
  simp only [Functor.comp_map] at hn
  simp [compIso, transIso, hn]

/-- Composition with an isomorphism over `1`. -/
theorem compIso_one (h : a * 1 = a) (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F 1).obj Z) :
    T.compIso h f g = f ≪≫ (T.F a).mapIso (g ≪≫ T.unitIso.app Z) := by
  have hg : g = (g ≪≫ T.unitIso.app Z) ≪≫ (T.unitIso.app Z).symm := by
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [← transIso_leftUnitor, ← T.compIso_unitIso h (transIso _ _ _), T.transIso_compIso]
  exact congrArg (T.compIso h f) hg

theorem one_compIso (h : 1 * a = a) (f : X ≅ (T.F 1).obj Y) (g : Y ≅ (T.F a).obj Z) :
    T.compIso h f g = (f ≪≫ T.unitIso.app Y) ≪≫ g := by
  have hf : f = (f ≪≫ T.unitIso.app Y) ≪≫ (T.unitIso.app Y).symm := by
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  refine (congrArg (fun f => T.compIso h f g) hf).trans ?_
  exact Eq.trans (Iso.trans_assoc _ _ _) (congrArg (_ ≪≫ ·) (T.unitIso_compIso h g))

/-- Acting by a product is acting by its factors. -/
def splitIso (h : a * b = c) (X : C) : (T.F c).obj X ≅ (T.F a).obj ((T.F b).obj X) :=
  ((T.mulIso h).app X).symm

theorem compIso_splitIso (h : a * b = c) (X : C) :
    T.compIso h (T.splitIso h X) (Iso.refl _) = Iso.refl _ := by
  ext
  simp [compIso, transIso, splitIso]

theorem splitIso_mul (h : a * b * d = e) (h₁ : a * c = e) (h₂ : b * d = c) (X : C) :
    T.splitIso h X = T.compIso rfl (T.splitIso h₁ X) (T.splitIso h₂ X) :=
  T.compIso_left_inj h (Iso.refl _) (by
    rw [compIso_splitIso, T.compIso_assoc _ _ _ rfl h h₂ h₁, compIso_splitIso, compIso_splitIso])

theorem compIso_splitIso_congrIso {b' : G} (hb : b' = b) (h : a * b = c) (h' : a * b' = c)
    (f : X ≅ (T.F c).obj Y) (g : Y ≅ Z) :
    T.compIso h (transIso (Functor.leftUnitor _) (F' := 𝟭 C) (f ≪≫ T.splitIso h' Y)
      ((T.congrIso hb).app Y ≪≫ (T.F b).mapIso g)) (Iso.refl _) =
        transIso (Functor.leftUnitor _) (F' := 𝟭 C) f g := by
  subst hb
  ext
  have hn := (T.mulIso h).hom.naturality g.hom
  simp only [Functor.comp_map] at hn
  simp [compIso, transIso, splitIso, congrIso, hn]

/-- The quotient `k g⁻¹` of isomorphisms over `a * b` and over `b`. -/
def rightDivIso (h : a * b = c) (k : X ≅ (T.F c).obj Z) (g : Y ≅ (T.F b).obj Z) :
    X ≅ (T.F a).obj Y :=
  k ≪≫ T.splitIso h Z ≪≫ (T.F a).mapIso g.symm

theorem compIso_rightDivIso (h : a * b = c) (k : X ≅ (T.F c).obj Z) (g : Y ≅ (T.F b).obj Z) :
    T.compIso h (T.rightDivIso h k g) g = k := by
  ext
  simp [compIso, transIso, rightDivIso, splitIso]

/-- Morphisms that correspond to each other after composition correspond to each other. -/
theorem comp_hom_eq (h : a * b = c) {X' Y' Z' : C} {f : X ≅ (T.F a).obj Y} {g : Y ≅ (T.F b).obj Z}
    {f' : X' ≅ (T.F a).obj Y'} {g' : Y' ≅ (T.F b).obj Z'} {l : X ⟶ X'} {n : Y ⟶ Y'} {m : Z ⟶ Z'}
    (hn : n ≫ g'.hom = g.hom ≫ (T.F b).map m)
    (hl : l ≫ (T.compIso h f' g').hom = (T.compIso h f g).hom ≫ (T.F c).map m) :
    l ≫ f'.hom = f.hom ≫ (T.F a).map n := by
  have hm := (T.mulIso h).hom.naturality m
  simp only [compIso, transIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
    Functor.comp_map] at hl hm
  rw [← hm, ← Functor.map_comp_assoc, ← hn, Functor.map_comp_assoc] at hl
  rw [← cancel_mono ((T.F a).map g'.hom ≫ (T.mulIso h).hom.app Z')]
  simpa only [Category.assoc] using hl

theorem congrIso_trans (h₁ : a = b) (h₂ : b = c) (f : X ≅ Y) (g : Y ≅ Z) :
    transIso (Functor.leftUnitor _) (F' := 𝟭 C) (F := 𝟭 C)
        ((T.congrIso h₁).app X ≪≫ (T.F b).mapIso f) ((T.congrIso h₂).app Y ≪≫ (T.F c).mapIso g) =
      (T.congrIso (h₁.trans h₂)).app X ≪≫ (T.F c).mapIso (f ≪≫ g) := by
  subst h₁ h₂
  ext
  simp [transIso, congrIso]

/-- The quotient `f⁻¹ k` of isomorphisms over `a` and over `a * b`. -/
def leftDivIso (h : a * b = c) (f : X ≅ (T.F a).obj Y) (k : X ≅ (T.F c).obj Z) :
    Y ≅ (T.F b).obj Z :=
  (T.F a).preimageIso (f.symm ≪≫ k ≪≫ ((T.mulIso h).app Z).symm)

theorem compIso_leftDivIso (h : a * b = c) (f : X ≅ (T.F a).obj Y) (k : X ≅ (T.F c).obj Z) :
    T.compIso h f (T.leftDivIso h f k) = k := by
  ext
  simp [compIso, transIso, leftDivIso]

theorem compIso_right_inj (h : a * b = c) (f : X ≅ (T.F a).obj Y) {g g' : Y ≅ (T.F b).obj Z}
    (H : T.compIso h f g = T.compIso h f g') : g = g' := by
  ext
  apply (T.F a).map_injective
  rw [← cancel_mono ((T.mulIso h).app Z).hom, ← cancel_epi f.hom]
  exact congrArg Iso.hom H

/-- Morphisms that correspond to each other after composition correspond to each other. -/
theorem hom_comp_eq (h : a * b = c) {X' Y' Z' : C} {f : X ≅ (T.F a).obj Y} {g : Y ≅ (T.F b).obj Z}
    {f' : X' ≅ (T.F a).obj Y'} {g' : Y' ≅ (T.F b).obj Z'} {l : X ⟶ X'} {n : Y ⟶ Y'} {m : Z ⟶ Z'}
    (hn : l ≫ f'.hom = f.hom ≫ (T.F a).map n)
    (hl : l ≫ (T.compIso h f' g').hom = (T.compIso h f g).hom ≫ (T.F c).map m) :
    n ≫ g'.hom = g.hom ≫ (T.F b).map m := by
  have hm := (T.mulIso h).hom.naturality m
  simp only [compIso, transIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
    Functor.comp_map] at hl hm
  rw [← hm, reassoc_of% hn, cancel_epi, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    cancel_mono] at hl
  exact (T.F a).map_injective hl

/-- A morphism read through isomorphisms over `1`. -/
theorem comp_hom_one (f : X ≅ (T.F 1).obj Y) (g : Z ≅ (T.F 1).obj V) (h : X ⟶ Z) :
    h ≫ g.hom = f.hom ≫ (T.F 1).map
      (T.unitIso.inv.app Y ≫ f.inv ≫ h ≫ g.hom ≫ T.unitIso.hom.app V) := by
  have key : ∀ m : Y ⟶ V, (T.F 1).map m = T.unitIso.hom.app Y ≫ m ≫ T.unitIso.inv.app V :=
    fun m => by simpa using (T.unitIso.hom.naturality_assoc m (T.unitIso.inv.app V))
  refine Eq.trans ?_ (congrArg (f.hom ≫ ·) (key _).symm)
  simp

/-- The unit of the action is compatible with tensor products and duals. -/
theorem tensorIso_unitIso [RightRigidCategory C] {n : ℕ} {e : Fin n → Bool} (Y : Fin n → C) :
    tensorIso (T.F 1) (X := fun i => signed (e i) (Y i)) (Y := fun i => signed (e i) (Y i)) rfl
        (fun i => signedIso (T.F 1) (X := Y i) (T.unitIso.app (Y i)).symm rfl) =
      (T.unitIso.app (tensorObj fun i => signed (e i) (Y i))).symm := by
  refine T.compIso_left_inj (one_mul 1) (tensorIso (T.F 1) (Y := fun i => signed (e i) (Y i)) rfl
    fun i => signedIso (T.F 1) (X := Y i) (T.unitIso.app (Y i)).symm rfl) ?_
  refine Eq.trans ?_ (T.unitIso_compIso (one_mul 1) _).symm
  refine (tensorIso_transIso (T.mulIso (one_mul 1)) rfl rfl rfl _ _).symm.trans ?_
  refine congrArg (tensorIso _ rfl) (funext fun i => ?_)
  refine (signedIso_transIso (T.mulIso (one_mul 1)) _ _ rfl rfl rfl).symm.trans ?_
  exact congrArg (signedIso _ · _) (T.unitIso_compIso (one_mul 1) _)

end TensorCat.GroupAction
