import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Squares along which flat affine schemes glue

In a gluing square a scheme `Y` is put together from `U` and `D` along `D'`, as far as flat affine
schemes over `Y` and the functions on them can see.  Maps from these to affine schemes glue too.

## Main definitions

* `FurtherNotions.TorsorGluing.IsGluingSquare`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace FurtherNotions.TorsorGluing

/-- A square of schemes along which flat affine schemes glue. -/
structure IsGluingSquare {Y U D D' : Scheme.{u}} (v : D' ⟶ U) (l : D' ⟶ D) (j : U ⟶ Y)
    (i : D ⟶ Y) : Prop where
  /-- Every point of `Y` comes from `U` or from `D`. -/
  mem_range : ∀ y : Y, y ∈ Set.range j ∨ y ∈ Set.range i
  /-- Functions on a flat affine scheme over `Y` are the agreeing pairs of functions over `U` and
  `D`. -/
  isPullback_appTop : ∀ {N P Q M : Scheme.{u}} {n : N ⟶ Y} {a : P ⟶ U} {b : Q ⟶ D} {m : M ⟶ D'}
    {p : P ⟶ N} {q : Q ⟶ N} {m₁ : M ⟶ P} {m₂ : M ⟶ Q} [Flat n] [IsAffineHom n],
    IsPullback p a n j → IsPullback q b n i → IsPullback m₂ m b l → m₁ ≫ p = m₂ ≫ q →
      IsPullback p.appTop q.appTop m₁.appTop m₂.appTop
  /-- Flat affine schemes over `U` and `D` with one inverse image on `D'` glue. -/
  exists_isPullback : ∀ {P Q M : Scheme.{u}} {a : P ⟶ U} {b : Q ⟶ D} {m : M ⟶ D'} {m₁ : M ⟶ P}
    {m₂ : M ⟶ Q} [Flat a] [IsAffineHom a] [Flat b] [IsAffineHom b],
    IsPullback m₁ m a v → IsPullback m₂ m b l →
      ∃ (N : Scheme.{u}) (n : N ⟶ Y) (p : P ⟶ N) (q : Q ⟶ N), Flat n ∧ IsAffineHom n ∧
        IsPullback p a n j ∧ IsPullback q b n i ∧ m₁ ≫ p = m₂ ≫ q

/-- Maps to an affine scheme are maps of its functions. -/
theorem exists_appTop_eq {N Z : Scheme.{u}} [IsAffine Z] (φ : Γ(Z, ⊤) ⟶ Γ(N, ⊤)) :
    ∃ r : N ⟶ Z, r.appTop = φ := by
  refine ⟨N.toSpecΓ ≫ Spec.map φ ≫ Z.isoSpec.inv, ?_⟩
  have h : Z.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(Z, ⊤)).hom = 𝟙 _ := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv,
      Scheme.Hom.id_appTop]
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, reassoc_of% h]

/-- Functions of a composite. -/
theorem appTop_comp_left {B : Scheme.{u}} {X Y Z : Over B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).left.appTop = g.left.appTop ≫ f.left.appTop := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]

section Over

variable {B : Scheme.{u}} {N P Q M Y Z : Over B} {p : P ⟶ N} {q : Q ⟶ N} {m₁ : M ⟶ P} {m₂ : M ⟶ Q}
  (h : IsPullback p.left.appTop q.left.appTop m₁.left.appTop m₂.left.appTop)
include h

/-- If functions are agreeing pairs of functions, then so are maps to affine schemes. -/
theorem hom_ext_of_isPullback_appTop [IsAffine Z.left] {r r' : N ⟶ Z} (hp : p ≫ r = p ≫ r')
    (hq : q ≫ r = q ≫ r') : r = r' := by
  refine Over.OverMorphism.ext (ext_of_isAffine (h.hom_ext ?_ ?_))
  · rw [← appTop_comp_left, ← appTop_comp_left, hp]
  · rw [← appTop_comp_left, ← appTop_comp_left, hq]

/-- Agreeing maps to an affine scheme over an affine base glue. -/
theorem exists_hom_of_isPullback_appTop [IsAffine Y.left] [IsAffine Z.left] {n : N ⟶ Y} {z : Z ⟶ Y}
    {c : P ⟶ Z} {d : Q ⟶ Z} (hcd : m₁ ≫ c = m₂ ≫ d) (hc : c ≫ z = p ≫ n) (hd : d ≫ z = q ≫ n) :
    ∃ r : N ⟶ Z, r ≫ z = n ∧ p ≫ r = c ∧ q ≫ r = d := by
  have w : c.left.appTop ≫ m₁.left.appTop = d.left.appTop ≫ m₂.left.appTop := by
    rw [← appTop_comp_left, hcd, appTop_comp_left]
  obtain ⟨r, hr⟩ := exists_appTop_eq (h.lift c.left.appTop d.left.appTop w)
  have hrz : r ≫ z.left = n.left := ext_of_isAffine (by
    rw [Scheme.Hom.comp_appTop, hr]
    refine h.hom_ext ?_ ?_
    · rw [Category.assoc, h.lift_fst, ← appTop_comp_left, hc, appTop_comp_left]
    · rw [Category.assoc, h.lift_snd, ← appTop_comp_left, hd, appTop_comp_left])
  exact ⟨Over.homMk r (by rw [← Over.w z, reassoc_of% hrz, Over.w]), Over.OverMorphism.ext hrz,
    Over.OverMorphism.ext (ext_of_isAffine ((appTop_comp_left _ _).trans
      ((congrArg (· ≫ _) hr).trans (h.lift_fst _ _ _)))),
    Over.OverMorphism.ext (ext_of_isAffine ((appTop_comp_left _ _).trans
      ((congrArg (· ≫ _) hr).trans (h.lift_snd _ _ _))))⟩

end Over

end FurtherNotions.TorsorGluing
