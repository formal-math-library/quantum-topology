/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors
import Canon.Lemmas.FurtherProofs.BundleProducts.Basic
import Canon.Lemmas.FurtherProofs.BundleProducts.TrivialPoint
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.Lemmas.StatementNotions.AmpleGenerator.Cocycle
import Canon.Lemmas.StatementNotions.InducedBundle.Inverse

/-!
# Bundles of a product of two groups

The stack of bundles of a product of two groups is the product of the stacks of bundles of the
factors. A line bundle on it that is trivial on the bundles of one factor is trivial over the
trivial bundle of the other.

## Main results

* `ClassicalLanglands.Bun.isPair`: pairs of bundles.
* `ClassicalLanglands.Bun.isProductStack`: the stack of bundles of a product of groups.
* `ClassicalLanglands.Bun.isTrivialOver_of_section`: line bundles that are trivial on one factor.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback
open scoped MonObj

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂]
  (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂]
  [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
  [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]

variable {π₁ π₂} in
/-- Maps of the two induced families whose bases are the projections of a product make a pair. -/
theorem isPair [IsIso (lift π₁ π₂)] {x : Bun C G} {a₁ : Bun C G₁} {a₂ : Bun C G₂}
    {q₁ : (inducedBundle C π₁).obj x ⟶ a₁} {q₂ : (inducedBundle C π₂).obj x ⟶ a₂}
    (h : Nonempty (IsLimit (BinaryFan.mk (P := x.base) q₁.base q₂.base))) :
    IsPair (p := (toBase : Bun C G ⥤ _)) (p₁ := toBase) (p₂ := toBase)
      (F₁ := inducedBundle C π₁) (F₂ := inducedBundle C π₂) rfl rfl q₁ q₂ where
  nonempty_isLimit := by
    have e₁ : baseAlong (p := toBase) (q := toBase) (F := inducedBundle C π₁) rfl q₁ = q₁.base :=
      Category.id_comp _
    have e₂ : baseAlong (p := toBase) (q := toBase) (F := inducedBundle C π₂) rfl q₂ = q₂.base :=
      Category.id_comp _
    rw [e₁, e₂]
    exact h
  existsUnique_hom {b} m₁ m₂ := by
    obtain ⟨f, hf₁, hf₂⟩ := BinaryFan.IsLimit.lift' h.some m₁.base m₂.base
    obtain ⟨⟨f₁, n₁⟩, ⟨hb₁, hn₁⟩, hu₁⟩ :=
      Functor.IsFiberedInGroupoids.existsUnique_lift (p := toBase) q₁ m₁ f hf₁
    obtain ⟨⟨f₂, n₂⟩, ⟨hb₂, hn₂⟩, hu₂⟩ :=
      Functor.IsFiberedInGroupoids.existsUnique_lift (p := toBase) q₂ m₂ f hf₂
    obtain rfl : f₁ = f := hb₁
    obtain rfl : f₂ = f₁ := hb₂
    obtain ⟨m, ⟨rfl, rfl⟩, hu⟩ := existsUnique_mapOver_of_induced π₁ π₂ n₁ n₂
    refine ⟨⟨f₂, m⟩, ⟨hn₁, hn₂⟩, fun m' ⟨h₁, h₂⟩ => ?_⟩
    have hb : m'.base = f₂ := BinaryFan.IsLimit.hom_ext h.some
      ((congrArg Bun.Hom.base h₁).trans hf₁.symm) ((congrArg Bun.Hom.base h₂).trans hf₂.symm)
    obtain ⟨_, m'⟩ := m'
    obtain rfl : _ = f₂ := hb
    exact congrArg _ (hu m' ⟨MapOver.ext (congrArg (fun n => n.map.hom) (hu₁ _ ⟨rfl, h₁⟩)),
      MapOver.ext (congrArg (fun n => n.map.hom) (hu₂ _ ⟨rfl, h₂⟩))⟩)

variable (C) in
/-- **Bundles of a product of groups** are pairs of bundles of the factors. -/
theorem isProductStack [IsIso (lift π₁ π₂)] :
    IsProductStack (p := (toBase : Bun C G ⥤ _)) (p₁ := (toBase : Bun C G₁ ⥤ _))
      (p₂ := (toBase : Bun C G₂ ⥤ _)) (F₁ := inducedBundle C π₁) (F₂ := inducedBundle C π₂)
      rfl rfl := fun a₁ a₂ => by
  let S := a₁.base ⊗ a₂.base
  obtain ⟨E, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inducedAlong_pair π₁ π₂
    (a₁.torsor.pullback (C ◁ fst a₁.base a₂.base)) (a₂.torsor.pullback (C ◁ snd a₁.base a₂.base))
  let q₁ : (inducedBundle C π₁).obj ⟨S, E⟩ ⟶ a₁ :=
    ⟨fst _ _, (MapOver.ofIso e₁).compOver (.ofPullback _ _) (Category.id_comp _)⟩
  let q₂ : (inducedBundle C π₂).obj ⟨S, E⟩ ⟶ a₂ :=
    ⟨snd _ _, (MapOver.ofIso e₂).compOver (.ofPullback _ _) (Category.id_comp _)⟩
  exact ⟨⟨S, E⟩, q₁, q₂, isPair ⟨tensorProductIsBinaryProduct a₁.base a₂.base⟩⟩

omit [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom] in
variable {π₂} in
/-- Bundles that are induced along a homomorphism with trivial composite are trivial. -/
theorem exists_hom_trivialPoint [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {i : G₁ ⟶ G} [IsMonHom i]
    (h : i ≫ π₂ = toUnit _ ≫ MonObj.one) :
    ∃ r : ∀ a : Bun C G₁, (inducedBundle C i ⋙ inducedBundle C π₂).obj a ⟶ trivialPoint C G₂,
      ∀ {a b : Bun C G₁} (m : a ⟶ b),
        (inducedBundle C i ⋙ inducedBundle C π₂).map m ≫ r b = r a := by
  let t (a : Bun C G₁) := toInducedAlong i a.torsor ≫ toInducedAlong π₂ (inducedAlong i a.torsor)
  let s (a : Bun C G₁) : a.torsor.tot ⟶ (C ⊗ 𝟙_ (Over B)) ⊗ G₂ :=
    lift (a.torsor.proj ≫ C ◁ toUnit a.base) 1
  have hs {a b : Bun C G₁} (m : a ⟶ b) : m.map.hom ≫ s b = s a := by
    simp only [s, comp_lift, MonObj.comp_one]
    rw [m.map.isPullback.w_assoc, ← whiskerLeft_comp, toUnit_unique (m.base ≫ _) (toUnit _)]
  have key (a : Bun C G₁) := existsUnique_induced_desc (i ≫ π₂) (t a) (by simp [t])
    (SatakeTheory.Tori.act_toInducedAlong_toInducedAlong i π₂ a.torsor) (q := C ◁ toUnit a.base)
    (F := (trivialPoint C G₂).torsor) (s a) (lift_fst _ _) (by
      have h1 : (snd a.torsor.tot G₁ ≫ i ≫ π₂) = 1 := by
        rw [h, comp_toUnit_assoc]
        rfl
      rw [h1]
      change a.torsor.act ≫ lift (a.torsor.proj ≫ C ◁ toUnit a.base) 1 =
        lift (fst a.torsor.tot G₁ ≫ lift (a.torsor.proj ≫ C ◁ toUnit a.base) 1) 1 ≫
          lift (fst ((C ⊗ 𝟙_ _) ⊗ G₂) G₂ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
      apply CartesianMonoidalCategory.hom_ext
      · simp [reassoc_of% a.torsor.act_proj]
      · simp [MonObj.comp_mul, MonObj.comp_one])
  choose r hr hu using key
  let ρ (a : Bun C G₁) : (inducedBundle C i ⋙ inducedBundle C π₂).obj a ⟶ trivialPoint C G₂ :=
    ⟨toUnit a.base, r a, isPullback_of_equivariant _ (hr a).2.1 (hr a).2.2, (hr a).2.2⟩
  refine ⟨ρ, fun {a b} m => ?_⟩
  let n := (inducedBundle C i ⋙ inducedBundle C π₂).map m ≫ ρ b
  have hn : n.base = toUnit a.base := toUnit_unique _ _
  refine Bun.Hom.ext' hn (hu a _ ⟨?_, n.map.isPullback.w.trans (by rw [hn]; rfl), n.map.act_hom⟩)
  change (_ ≫ _) ≫ (inducedMapOver π₂ (inducedMapOver i m.map)).hom ≫ r b = s a
  rw [Category.assoc, toInducedAlong_inducedMapOver_assoc, toInducedAlong_inducedMapOver_assoc,
    ← hs m, ← (hr b).1]
  exact congrArg _ (Category.assoc _ _ _).symm

variable {π₂} in
/-- A line bundle that becomes trivial on the bundles of the first factor is **trivial over the
trivial bundle** of the second. -/
theorem isTrivialOver_of_section [IsIso (lift π₁ π₂)] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {i : G₁ ⟶ G} [IsMonHom i] (h₁ : i ≫ π₁ = 𝟙 _)
    (h₂ : i ≫ π₂ = toUnit _ ≫ MonObj.one) {M : StackModule (toBase : Bun C G ⥤ _)}
    (hM : M.IsLineBundle)
    (e : Nonempty (M.pullbackAlong (inducedBundle C i) rfl ≅
      StackModule.const (toBase : Bun C G₁ ⥤ _) (structureModule B))) :
    M.IsTrivialOver (inducedBundle C π₂) (trivialPoint C G₂) := by
  obtain ⟨φ⟩ := e
  obtain ⟨c, hc⟩ := exists_iso_inducedBundle_comp (C := C) h₁
  obtain ⟨r, hr⟩ := exists_hom_trivialPoint (C := C) h₂
  obtain ⟨s, hs, hs'⟩ : ∃ s : ∀ a : Bun C G₁, Γ(M.obj ((inducedBundle C i).obj a), ⊤),
      (∀ a, IsGenerator _ (s a)) ∧ ∀ {a b : Bun C G₁} (m : a ⟶ b),
        restrictSection M ((inducedBundle C i).map m) (s b) = s a := by
    obtain ⟨t, ht, ht'⟩ := hasCocycle_const (π := (toBase : Bun C G₁ ⥤ _))
    have hφ (a : Bun C G₁) : IsIso (φ.inv.app a) :=
      ⟨φ.hom.app a, congr(($(φ.inv_hom_id)).app a), congr(($(φ.hom_inv_id)).app a)⟩
    exact ⟨fun a => (φ.inv.app a).app ⊤ (t a), fun a => isGenerator_app (φ.inv.app a) (ht a),
      fun {a b} m => (restrictSection_naturality m φ.inv (t b)).trans
        (congrArg ((φ.inv.app a).app ⊤) ((ht' m).trans (one_smul _ _)))⟩
  have hp (a : Bun C G₁) : IsPair (p := (toBase : Bun C G ⥤ _)) (p₁ := toBase) (p₂ := toBase)
      (F₁ := inducedBundle C π₁) (F₂ := inducedBundle C π₂) rfl rfl (c.inv.app a) (r a) := by
    let d : (inducedBundle C i ⋙ inducedBundle C π₁).obj a ⟶ a := c.inv.app a
    have hb : d.base = 𝟙 a.base :=
      ((Category.id_comp _).symm.trans (congrArg (· ≫ d.base) (hc a).symm)).trans
        (congrArg Bun.Hom.base (c.hom_inv_id_app a))
    have hb' {S : Over B} (f : S ⟶ a.base) : f ≫ d.base = f :=
      (congrArg (f ≫ ·) hb).trans (Category.comp_id f)
    exact isPair ⟨BinaryFan.IsLimit.mk _ (fun f _ => f) (fun f _ => hb' f)
      (fun _ _ => toUnit_unique _ _) (fun f _ g h _ => (hb' g).symm.trans h)⟩
  choose j hj _ using fun (y : Bun C G) (f : (inducedBundle C π₂).obj y ⟶ trivialPoint C G₂) =>
    (hp ((inducedBundle C π₁).obj y)).existsUnique_hom (𝟙 _) f
  have key {y' y : Bun C G} (m : y' ⟶ y) (f : (inducedBundle C π₂).obj y ⟶ trivialPoint C G₂) :
      m ≫ j y f = j y' ((inducedBundle C π₂).map m ≫ f) ≫
        (inducedBundle C i).map ((inducedBundle C π₁).map m) := by
    have n₁ := c.inv.naturality ((inducedBundle C π₁).map m)
    have n₂ := hr ((inducedBundle C π₁).map m)
    refine ((hp ((inducedBundle C π₁).obj y)).existsUnique_hom ((inducedBundle C π₁).map m)
      ((inducedBundle C π₂).map m ≫ f)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [Functor.map_comp, Category.assoc, (hj y f).1, Category.comp_id]
    · rw [Functor.map_comp, Category.assoc, (hj y f).2]
    · rw [Functor.map_comp, Category.assoc]
      refine (congrArg _ n₁).trans ?_
      rw [← Category.assoc, (hj y' _).1]
      exact Category.id_comp _
    · rw [Functor.map_comp, Category.assoc]
      exact (congrArg _ n₂).trans (hj y' _).2
  refine ⟨fun y f => restrictSection M (j y f) (s _),
    fun y f => isGenerator_restrictSection hM _ (hs _), fun {y' y} m f => ?_⟩
  dsimp only
  rw [← restrictSection_comp _ hM, ← hs' ((inducedBundle C π₁).map m), ← restrictSection_comp _ hM,
    key]

end ClassicalLanglands.Bun

end
