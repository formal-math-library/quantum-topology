import Canon.CategoryTheory.Collage
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Collages cofibred in groupoids

A functor out of the collage of a profunctor is cofibred in groupoids when both halves are, no
map goes back from the second half, every map out of the first half lifts to it or to an element,
and an element factors uniquely every element with the same source over a map of the second half.

## Main results

* `LanglandsSpectral.Collage.exists_homLift`, `LanglandsSpectral.Collage.existsUnique_factor`
-/

universe v v' u u' u''

open CategoryTheory Opposite

namespace LanglandsSpectral.Collage

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N] {P : Mᵒᵖ ⥤ N ⥤ Type v}
  {D : Type u''} [Category.{v'} D] (F : M ⥤ D) (G : N ⥤ D)
  (cross : ∀ a b, (P.obj (op a)).obj b → (F.obj a ⟶ G.obj b))
  (hF : ∀ {a a'} (f : a ⟶ a') b (x : (P.obj (op a')).obj b),
    cross a b ((P.map f.op).app b x) = F.map f ≫ cross a' b x)
  (hG : ∀ a {b b'} (g : b ⟶ b') (x : (P.obj (op a)).obj b),
    cross a b' ((P.obj (op a)).map g x) = cross a b x ≫ G.map g)

/-- Lifts of maps out of images exist. -/
theorem exists_homLift
    (hl : ∀ (a : M) {d : D} (f : F.obj a ⟶ d), (∃ (a' : M) (φ : a ⟶ a'), F.IsHomLift f φ) ∨
      ∃ (b : N) (x : (P.obj (op a)).obj b) (e : G.obj b = d), cross a b x ≫ eqToHom e = f)
    (hr : ∀ (b : N) {d : D} (f : G.obj b ⟶ d), ∃ (b' : N) (φ : b ⟶ b'), G.IsHomLift f φ)
    (c : Collage P) {d : D} (f : (Collage.mkFunctor F G cross hF hG).obj c ⟶ d) :
    ∃ (c' : Collage P) (φ : c ⟶ c'), (Collage.mkFunctor F G cross hF hG).IsHomLift f φ := by
  rcases c with a | b
  · rcases hl a f with ⟨a', φ, hφ⟩ | ⟨b, x, e, he⟩
    · exact ⟨.left a', φ, IsHomLift.of_fac' _ _ _ rfl
        (@IsHomLift.codomain_eq _ _ _ _ F _ _ _ _ f φ hφ)
        (@IsHomLift.fac' _ _ _ _ F _ _ _ _ f φ hφ)⟩
    · refine ⟨.right b, x, IsHomLift.of_fac' _ _ _ rfl e ?_⟩
      change cross a b x = eqToHom rfl ≫ f ≫ eqToHom e.symm
      subst e
      simpa using he
  · obtain ⟨b', φ, hφ⟩ := hr b f
    exact ⟨.right b', φ, IsHomLift.of_fac' _ _ _ rfl
      (@IsHomLift.codomain_eq _ _ _ _ G _ _ _ _ f φ hφ)
      (@IsHomLift.fac' _ _ _ _ G _ _ _ _ f φ hφ)⟩

include hF hG in
/-- An element over a map out of a node of the first half, and an element over its composite with
a map of that half: unique factorisation. -/
theorem existsUnique_element
    (hcross : ∀ {a b c} (x : (P.obj (op a)).obj b) (y : (P.obj (op a)).obj c)
      (w : G.obj b ⟶ G.obj c), cross a b x ≫ w = cross a c y →
        ∃! χ : b ⟶ c, G.map χ = w ∧ (P.obj (op a)).map χ x = y)
    (hex : ∀ {a c} (w : F.obj a ⟶ G.obj c),
      ∃ (b : N) (x : (P.obj (op a)).obj b) (e : G.obj b = G.obj c), cross a b x ≫ eqToHom e = w)
    {a a' : M} {c : N} (φ : a ⟶ a') (g : (P.obj (op a)).obj c) (w : F.obj a' ⟶ G.obj c)
    (h : F.map φ ≫ w = cross a c g) :
    ∃! χ : (P.obj (op a')).obj c, cross a' c χ = w ∧ (P.map φ.op).app c χ = g := by
  obtain ⟨b, x, e, he⟩ := hex w
  have nat : ∀ {b' : N} (χ : b ⟶ b'), (P.map φ.op).app b' ((P.obj (op a')).map χ x) =
      (P.obj (op a)).map χ ((P.map φ.op).app b x) := fun χ =>
    ConcreteCategory.congr_hom ((P.map φ.op).naturality χ) x
  obtain ⟨χ₀, ⟨hχ₀, hχ₀'⟩, huniq⟩ := hcross ((P.map φ.op).app b x) g (eqToHom e)
    (by rw [hF, Category.assoc, he, h])
  refine ⟨(P.obj (op a')).map χ₀ x, ⟨?_, (nat χ₀).trans hχ₀'⟩, ?_⟩
  · rw [hG, hχ₀, he]
  · rintro y ⟨hy, hy'⟩
    obtain ⟨χ₁, ⟨hχ₁, rfl⟩, -⟩ := hcross x y (eqToHom e) (he.trans hy.symm)
    rw [huniq χ₁ ⟨hχ₁, (nat χ₁).symm.trans hy'⟩]

/-- **Every map of the collage is cocartesian.** -/
theorem existsUnique_factor
    (hFf : ∀ {a b c : M} (φ : a ⟶ b) (g : a ⟶ c) (w : F.obj b ⟶ F.obj c),
      F.map φ ≫ w = F.map g → ∃! χ : b ⟶ c, F.map χ = w ∧ φ ≫ χ = g)
    (hGf : ∀ {a b c : N} (φ : a ⟶ b) (g : a ⟶ c) (w : G.obj b ⟶ G.obj c),
      G.map φ ≫ w = G.map g → ∃! χ : b ⟶ c, G.map χ = w ∧ φ ≫ χ = g)
    (hback : ∀ (b : N) (a : M), IsEmpty (G.obj b ⟶ F.obj a))
    (hcross : ∀ {a b c} (x : (P.obj (op a)).obj b) (y : (P.obj (op a)).obj c)
      (w : G.obj b ⟶ G.obj c), cross a b x ≫ w = cross a c y →
        ∃! χ : b ⟶ c, G.map χ = w ∧ (P.obj (op a)).map χ x = y)
    (hex : ∀ {a c} (w : F.obj a ⟶ G.obj c),
      ∃ (b : N) (x : (P.obj (op a)).obj b) (e : G.obj b = G.obj c), cross a b x ≫ eqToHom e = w)
    {a b : Collage P} (φ : a ⟶ b) ⦃c : Collage P⦄ (g : a ⟶ c)
    (w : (Collage.mkFunctor F G cross hF hG).obj b ⟶ (Collage.mkFunctor F G cross hF hG).obj c)
    (h : (Collage.mkFunctor F G cross hF hG).map φ ≫ w =
      (Collage.mkFunctor F G cross hF hG).map g) :
    ∃! χ : b ⟶ c, (Collage.mkFunctor F G cross hF hG).map χ = w ∧ φ ≫ χ = g := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    first
      | exact PEmpty.elim φ
      | exact PEmpty.elim g
      | exact ((hback _ _).false w).elim
      | exact hFf φ g w h
      | exact hGf φ g w h
      | exact hcross φ g w h
      | exact existsUnique_element F G cross hF hG hcross hex φ g w h

end LanglandsSpectral.Collage
