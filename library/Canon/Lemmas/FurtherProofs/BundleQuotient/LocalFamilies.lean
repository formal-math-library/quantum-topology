/-
Maps from families of a stack that are given locally.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Local families of a stack

Let the families of a stack be the objects of a category fibred in groupoids over schemes. Families
have inverse images and fibre products, every family is locally one over an affine scheme, and maps
from the base of a family to a scheme may be given locally.

## Main results

* `CategoryTheory.Functor.IsFiberedInGroupoids.left_hom_ext`: maps that agree locally are equal.
* `CategoryTheory.Functor.IsFiberedInGroupoids.exists_inverseImage`: inverse images.
* `CategoryTheory.Functor.IsFiberedInGroupoids.exists_fibreProduct`: fibre products.
* `CategoryTheory.Functor.IsFiberedInGroupoids.exists_left_hom`: maps that are given locally.
* `CategoryTheory.Functor.IsFiberedInGroupoids.exists_affineRestriction`: affine bases.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor.IsFiberedInGroupoids

section Local

variable {S : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over S}

/-- Maps from the base of a family that agree locally are equal. -/
theorem left_hom_ext {z : Y} {Z : Scheme.{u}} {a a' : (π.obj z).left ⟶ Z}
    (h : ∀ s : (π.obj z).left, ∃ (w : Y) (l : w ⟶ z), IsOpenImmersion (π.map l).left ∧
      s ∈ Set.range (π.map l).left ∧ (π.map l).left ≫ a = (π.map l).left ≫ a') : a = a' := by
  choose w l hl hs ha using h
  exact (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ (fun s => (π.map (l s)).left)
    (fun s => ⟨s, hs s⟩) hl).hom_ext _ _ ha

variable [π.IsFiberedInGroupoids]

/-- The inverse image of a family along a map of schemes. -/
theorem exists_inverseImage {x : Y} {X : Over S} (b : π.obj x ≅ X) {U : Scheme.{u}}
    (j : U ⟶ X.left) : ∃ (y : Y) (h : y ⟶ x) (e : (π.obj y).left ≅ U),
      (π.map h ≫ b.hom).left = e.hom ≫ j ∧ ∀ ⦃z : Y⦄ (f : z ⟶ x) (v : (π.obj z).left ⟶ U),
        v ≫ j = (π.map f ≫ b.hom).left → ∃ g : z ⟶ y, (π.map g).left ≫ e.hom = v := by
  let a : Over.mk (j ≫ X.hom) ⟶ X := Over.homMk j
  obtain ⟨y, h, hy, hh⟩ := exists_restrict π x (a ≫ b.inv)
  refine ⟨y, h, (Over.forget _).mapIso (eqToIso hy), congrArg Over.Hom.left
    (by simp [hh] : π.map h ≫ b.hom = eqToHom hy ≫ a), fun z f v hv => ?_⟩
  let v' : π.obj z ⟶ Over.mk (j ≫ X.hom) := Over.homMk v <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ X.hom) hv).trans (Over.w (π.map f ≫ b.hom))
  have hv' : v' ≫ a = π.map f ≫ b.hom := Over.OverMorphism.ext hv
  obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_lift (p := π) h f (v' ≫ eqToHom hy.symm) (by
    simp [hh, reassoc_of% hv'])
  exact ⟨g, congrArg Over.Hom.left (by simp [hg] : π.map g ≫ eqToHom hy = v')⟩

/-- Families have fibre products, over the fibre products of their bases. -/
theorem exists_fibreProduct {y z z' : Y} (g : z ⟶ y) (g' : z' ⟶ y) :
    ∃ (w : Y) (l : w ⟶ z) (l' : w ⟶ z')
      (e : (π.obj w).left ≅ pullback (π.map g).left (π.map g').left),
      l ≫ g = l' ≫ g' ∧ e.hom ≫ pullback.fst _ _ = (π.map l).left ∧
        e.hom ≫ pullback.snd _ _ = (π.map l').left := by
  let R : Over S := Over.mk (pullback.fst (π.map g).left (π.map g').left ≫ (π.obj z).hom)
  let a : R ⟶ π.obj z := Over.homMk (pullback.fst _ _)
  let a' : R ⟶ π.obj z' := Over.homMk (pullback.snd _ _) (by
    rw [← Over.w (π.map g'), ← pullback.condition_assoc, Over.w]
    rfl)
  obtain ⟨w, l, h, hl⟩ := exists_restrict π z a
  have ha : a ≫ π.map g = a' ≫ π.map g' := Over.OverMorphism.ext pullback.condition
  obtain ⟨l', ⟨h₁, h₂⟩, -⟩ := existsUnique_lift g' (l ≫ g) (eqToHom h ≫ a') (by
    rw [Functor.map_comp, hl, Category.assoc, Category.assoc, ha])
  exact ⟨w, l, l', (Over.forget S).mapIso (eqToIso h), h₂.symm, (congrArg (·.left) hl).symm,
    (congrArg (·.left) h₁).symm⟩

/-- **Maps that are given locally**: values on families over `y`, compatible with maps of families
and given near every point, are the restrictions of one map. -/
theorem exists_left_hom {y : Y} {Z : Scheme.{u}}
    (T : ∀ ⦃z : Y⦄, (z ⟶ y) → ((π.obj z).left ⟶ Z) → Prop)
    (hT : ∀ s : (π.obj y).left, ∃ (z : Y) (g : z ⟶ y) (a : (π.obj z).left ⟶ Z), T g a ∧
      IsOpenImmersion (π.map g).left ∧ s ∈ Set.range (π.map g).left)
    (h : ∀ ⦃w z z' : Y⦄ {g : z ⟶ y} {g' : z' ⟶ y} {a a'} (l : w ⟶ z) (l' : w ⟶ z'), T g a →
      T g' a' → l ≫ g = l' ≫ g' → (π.map l).left ≫ a = (π.map l').left ≫ a') :
    ∃ φ : (π.obj y).left ⟶ Z, ∀ ⦃z : Y⦄ (g : z ⟶ y) (a), T g a → (π.map g).left ≫ φ = a := by
  choose z g a ha hg hs using hT
  have key {z' : Y} {g' : z' ⟶ y} {a' : (π.obj z').left ⟶ Z} (ha' : T g' a') (s) :
      pullback.fst (π.map g').left (π.map (g s)).left ≫ a' = pullback.snd _ _ ≫ a s := by
    obtain ⟨w, l, l', e, hl, h₁, h₂⟩ := exists_fibreProduct (π := π) g' (g s)
    rw [← cancel_epi e.hom, reassoc_of% h₁, reassoc_of% h₂]
    exact h l l' ha' (ha s) hl
  let 𝒰 : Scheme.OpenCover.{u} (π.obj y).left :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ (fun s => (π.map (g s)).left)
      (fun s => ⟨s, hs s⟩) hg
  refine ⟨𝒰.glueMorphisms a fun s s' => key (ha s) s', fun z' g' a' ha' => ?_⟩
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ (π.map g').left) _ _ fun s => ?_
  have h₁ : (π.map (g s)).left ≫ 𝒰.glueMorphisms a (fun s s' => key (ha s) s') = a s :=
    𝒰.ι_glueMorphisms a (fun s s' => key (ha s) s') s
  exact (pullback.condition_assoc _).trans ((congrArg (_ ≫ ·) h₁).trans (key ha' s).symm)

end Local

variable {k : Type u} [CommRing k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))} [π.IsFiberedInGroupoids]

/-- Every family is locally a family over an affine scheme. -/
theorem exists_affineRestriction (z : Y) (s : (π.obj z).left) :
    ∃ (w : Y) (l : w ⟶ z) (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (_ : π.obj w ≅ (Spec (.of R)).asOver (Spec (.of k))),
      IsOpenImmersion (π.map l).left ∧ s ∈ Set.range (π.map l).left := by
  obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let φ := Spec.preimage (hU.fromSpec ≫ (π.obj z).hom)
  let _ : Algebra k Γ((π.obj z).left, U) := φ.hom.toAlgebra
  let m : (Spec Γ((π.obj z).left, U)).asOver (Spec (.of k)) ⟶ π.obj z :=
    Over.homMk hU.fromSpec (Spec.map_preimage _).symm
  obtain ⟨w, l, h, hl⟩ := exists_restrict π z m
  let e : (π.obj w).left ≅ Spec Γ((π.obj z).left, U) := (Over.forget _).mapIso (eqToIso h)
  have e' : (π.map l).left = e.hom ≫ hU.fromSpec := congrArg (·.left) hl
  obtain ⟨x, rfl⟩ : s ∈ Set.range hU.fromSpec := hU.range_fromSpec ▸ hs
  refine ⟨w, l, _, _, _, eqToIso h, e' ▸ inferInstance, e.inv x, ?_⟩
  rw [e', ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

end CategoryTheory.Functor.IsFiberedInGroupoids

end
