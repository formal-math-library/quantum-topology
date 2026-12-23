/-
Morphisms of schemes from a functional relation between affine points.
-/
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Over

/-!
# Morphisms from values on enough affine points

A relation between affine points of two schemes over a base that is natural and single valued,
and has values on affine neighbourhoods of all points, comes from exactly one morphism.

## Main results

* `LanglandsSatake.existsUnique_hom_of_points`
* `LanglandsSatake.over_hom_ext_of_points`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace LanglandsSatake

variable {S : Scheme.{u}} {X Z : Over S}
  (R : ∀ (A : CommRingCat.{u}), (Spec A ⟶ X.left) → (Spec A ⟶ Z.left) → Prop)

/-- Morphisms that agree on affine neighbourhoods of all points agree. -/
theorem over_hom_ext_of_points (P : ∀ (A : CommRingCat.{u}), (Spec A ⟶ X.left) → Prop)
    (hloc : ∀ y : X.left, ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left),
      IsOpenImmersion x ∧ y ∈ Set.range x ∧ P A x)
    {f g : X ⟶ Z} (h : ∀ A x, P A x → x ≫ f.left = x ≫ g.left) : f = g := by
  choose A x hx hy hP using hloc
  let 𝒰 : X.left.OpenCover := Scheme.Cover.mkOfCovers X.left (fun y => Spec (A y)) x
    (fun y => ⟨y, hy y⟩) (fun y => hx y)
  exact Over.OverMorphism.ext (𝒰.hom_ext _ _ fun y => h _ _ (hP y))

variable {R} in
/-- The values of a natural single-valued relation agree where their points meet. -/
theorem pullback_fst_comp_eq
    (natural : ∀ {A B : CommRingCat} (φ : A ⟶ B) (x : Spec A ⟶ X.left) (z : Spec A ⟶ Z.left),
      R A x z → R B (Spec.map φ ≫ x) (Spec.map φ ≫ z))
    (unique : ∀ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left) (z z' : Spec A ⟶ Z.left),
      R A x z → R A x z' → z = z')
    {A B : CommRingCat.{u}} {x : Spec A ⟶ X.left} {z : Spec A ⟶ Z.left} (hx : R A x z)
    {y : Spec B ⟶ X.left} {w : Spec B ⟶ Z.left} (hy : R B y w) :
    pullback.fst x y ≫ z = pullback.snd x y ≫ w := by
  refine (pullback x y).affineCover.hom_ext _ _ fun l => ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((pullback x y).affineCover.f l ≫ pullback.fst x y)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective ((pullback x y).affineCover.f l ≫ pullback.snd x y)
  have e : Spec.map φ ≫ x = Spec.map ψ ≫ y :=
    ((congrArg (· ≫ x) hφ).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) pullback.condition))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ y) hψ.symm))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) hφ.symm)).trans
    ((unique _ _ _ _ (natural φ _ _ hx) (e ▸ natural ψ _ _ hy)).trans
      ((congrArg (· ≫ w) hψ).trans (Category.assoc _ _ _)))

/-- **A natural single-valued relation of affine points, defined near every point, is the graph of
exactly one morphism.** -/
theorem existsUnique_hom_of_points
    (natural : ∀ {A B : CommRingCat} (φ : A ⟶ B) (x : Spec A ⟶ X.left) (z : Spec A ⟶ Z.left),
      R A x z → R B (Spec.map φ ≫ x) (Spec.map φ ≫ z))
    (unique : ∀ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left) (z z' : Spec A ⟶ Z.left),
      R A x z → R A x z' → z = z')
    (over : ∀ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left) (z : Spec A ⟶ Z.left),
      R A x z → z ≫ Z.hom = x ≫ X.hom)
    (loc : ∀ y : X.left, ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left),
      IsOpenImmersion x ∧ y ∈ Set.range x ∧ ∃ z, R A x z) :
    ∃! f : X ⟶ Z, ∀ A x z, R A x z → x ≫ f.left = z := by
  choose A x hx hy z hz using loc
  let 𝒰 : X.left.OpenCover := Scheme.Cover.mkOfCovers X.left (fun y => Spec (A y)) x
    (fun y => ⟨y, hy y⟩) (fun y => hx y)
  let f₀ : X.left ⟶ Z.left := 𝒰.glueMorphisms z
    fun i j => pullback_fst_comp_eq natural unique (hz i) (hz j)
  have hf₀ : ∀ i, x i ≫ f₀ = z i := fun i => 𝒰.ι_glueMorphisms _ _ i
  let f : X ⟶ Z := Over.homMk f₀ (𝒰.hom_ext _ _ fun i =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.hom) (hf₀ i))).trans (over _ _ _ (hz i)))
  have hf : ∀ B b c, R B b c → b ≫ f.left = c := fun B b c hbc => by
    refine Scheme.Cover.hom_ext (𝒰.pullback₁ b) _ _ fun i => ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f₀) pullback.condition).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.snd b (x i) ≫ ·) (hf₀ i)).trans
        (pullback_fst_comp_eq natural unique hbc (hz i)).symm)))
  refine ⟨f, hf, fun g hg => over_hom_ext_of_points (fun B b => ∃ c, R B b c)
    (fun y => ⟨A y, x y, hx y, hy y, z y, hz y⟩) ?_⟩
  rintro B b ⟨c, hc⟩
  exact (hg B b c hc).trans (hf B b c hc).symm

end LanglandsSatake
