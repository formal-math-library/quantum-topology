import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.DerivedBasis

/-!
# Families of objects with twists and shifts

Let `O b` be objects of an abelian category, for all integers `b`. The shifts `O b [2 b]` are
objects of the bounded below derived category. For two such families `O` and `O'`, an extension of
`O b` by `O' b'` of degree `2 (b' - b)` is a map between them of degree zero.

## Main definitions

* `FurtherNotions.WebsterWilliamson.twist O b`: the shifted object.
* `FurtherNotions.WebsterWilliamson.twistHom s`, `FurtherNotions.WebsterWilliamson.twistExt x h`: a map and
  an extension as maps of degree zero.
* `FurtherNotions.WebsterWilliamson.twistIso e b`: the image under an exact functor.

## Main results

* `FurtherNotions.WebsterWilliamson.map_twistHom`, `FurtherNotions.WebsterWilliamson.map_twistExt`: exact
  functors on these maps.
* `FurtherNotions.WebsterWilliamson.existsUnique_twistExt`,
  `FurtherNotions.WebsterWilliamson.isImageBasis_twistExt`: a basis of extensions gives a basis of maps.
-/

open CategoryTheory Limits Abelian DerivedCategory
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasExt.{w} A] [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C]

section Objects

variable (O : ℤ → A)

/-- The member of index `b` of a family of objects, with a shift by `2 b`. -/
def twist (b : ℤ) : Plus A :=
  ((Plus.singleFunctor A 0).obj (O b))⟦2 * b⟧

variable {O} {O' O'' : ℤ → A} {b b' b'' : ℤ} {d d' n : ℕ}

/-- A map between members of two families, with the shift. -/
def twistHom (s : O b ⟶ O' b) : twist O b ⟶ twist O' b :=
  ((Plus.singleFunctor A 0).map s)⟦2 * b⟧'

/-- An extension of members of two families as a map of degree zero. -/
def twistExt (x : Ext (O b) (O' b') d) (h : 2 * b + d = 2 * b') : twist O b ⟶ twist O' b' :=
  extShift x h

/-- A map as an extension of degree zero. -/
theorem twistExt_mk₀ (s : O b ⟶ O' b) (h : 2 * b + (0 : ℕ) = 2 * b) :
    twistExt (Ext.mk₀ s) h = twistHom s :=
  extShift_mk₀ ..

/-- The identity as an extension of degree zero. -/
theorem twistExt_id (h : 2 * b + (0 : ℕ) = 2 * b) :
    twistExt (Ext.mk₀ (𝟙 (O b))) h = 𝟙 (twist O b) :=
  (extShift_mk₀ ..).trans ((Plus.singleFunctor A 0 ⋙ shiftFunctor _ (2 * b)).map_id _)

/-- The product of two extensions as a composite. -/
theorem twistExt_comp (x : Ext (O b) (O' b') d) (y : Ext (O' b') (O'' b'') d')
    (h : 2 * b + d = 2 * b') (h' : 2 * b' + d' = 2 * b'') (hn : d + d' = n) :
    twistExt x h ≫ twistExt y h' = twistExt (x.comp y hn) (by lia) :=
  extShift_comp ..

end Objects

section Functor

variable {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  {O P : ℤ → A} {O' P' : ℤ → B} (e : ∀ b, U.obj (O b) ≅ O' b) {f : ∀ b, U.obj (P b) ≅ P' b}
  {b b' : ℤ} {d : ℕ}

/-- The image of a shifted object under an exact functor. -/
def twistIso (b : ℤ) : U.mapDerivedPlus.obj (twist O b) ≅ twist O' b :=
  shiftIso U (2 * b) (e b)

omit [HasExt.{w} A] [HasExt.{w'} B] in
/-- The image of a map between members of two families under an exact functor. -/
theorem map_twistHom {s : O b ⟶ P b} {s' : O' b ⟶ P' b} (h : U.map s ≫ (f b).hom = (e b).hom ≫ s') :
    U.mapDerivedPlus.map (twistHom s) ≫ (twistIso f b).hom = (twistIso e b).hom ≫ twistHom s' := by
  have h₁ := congrArg (Plus.singleFunctor B 0 ⋙ shiftFunctor _ (2 * b)).map h
  rw [Functor.map_comp, Functor.map_comp] at h₁
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_comp_shiftSingleIso U (2 * b) s)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm

/-- An exact functor on an extension, as a map of degree zero. -/
theorem map_twistExt {x : Ext (O b) (P b') d} {y : Ext (O' b) (P' b') d}
    (hx : (x.mapExactFunctor U).comp (Ext.mk₀ (f b').hom) (add_zero d) =
      (Ext.mk₀ (e b).hom).comp y (zero_add d)) (h : 2 * b + d = 2 * b') :
    U.mapDerivedPlus.map (twistExt x h) ≫ (twistIso f b').hom = (twistIso e b).hom ≫ twistExt y h :=
  map_comp_shiftIso U hx h

variable {G : B ⥤ C} {H : A ⥤ C} [G.Additive] [H.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H] {O'' : ℤ → C}
  {e} {e' : ∀ b, G.obj (O' b) ≅ O'' b} {e'' : ∀ b, H.obj (O b) ≅ O'' b} {c : U ⋙ G ≅ H}

omit [HasExt.{w} A] [HasExt.{w'} B] in
/-- The image under a composite of exact functors. -/
theorem derivedPlusCompIso_comp_twistIso
    (h : G.map (e b).hom ≫ (e' b).hom = c.hom.app (O b) ≫ (e'' b).hom) :
    (derivedPlusCompIso c).hom.app (twist O b) ≫ (twistIso e'' b).hom =
      G.mapDerivedPlus.map (twistIso e b).hom ≫ (twistIso e' b).hom :=
  derivedPlusCompIso_comp_shiftIso h (2 * b)

end Functor

section Basis

variable {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {O : ℤ → A}
  {O' : ℤ → B} (e : ∀ b, U.obj (O b) ≅ O' b)
  (p : ∀ (i : ℕ) {b b' : ℤ} (_ : b + i = b'), Ext (O' b) (O' b') (2 * i)) {n : ℕ} {b : ℤ}

omit [HasExt.{w} A] in
/-- Extensions of the members of the family as maps of degree zero from images. -/
theorem twistIso_comp_twistExt (i : Fin n) (hd : ∀ i : Fin n,
    2 * (b - (i : ℕ)) + (2 * (i : ℕ) : ℕ) = 2 * b) :
    (twistIso e (b - (i : ℕ))).hom ≫ twistExt (p i (sub_add_cancel b _)) (hd i) =
      extBasis (fun i : Fin n ↦ (Ext.mk₀ (e (b - (i : ℕ))).hom).comp (p i (sub_add_cancel b _))
        (zero_add _)) hd i := by
  have h₁ := extShift_comp (Ext.mk₀ (e (b - (i : ℕ))).hom) (p i (sub_add_cancel b _)) (zero_add _)
    (add_zero _) (hd i)
  rw [extShift_mk₀] at h₁
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)

variable {t : Fin n → ℤ} (ht : ∀ i, t i + (i : ℕ) = b)

/-- A basis of extensions of the image of one object gives a basis of maps of degree zero. -/
theorem existsUnique_twistExt {X : A} (h : ∀ m : ℕ, IsExtBasis U (fun i : Fin n ↦
      (Ext.mk₀ (e (b - (i : ℕ))).hom).comp (p i (sub_add_cancel b _)) (zero_add _)) X m) (m : ℤ)
    (z : U.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj X)⟦m⟧) ⟶ twist O' b) :
    ∃! y : ∀ i, ((Plus.singleFunctor A 0).obj X)⟦m⟧ ⟶ twist O (t i),
      ∑ i, U.mapDerivedPlus.map (y i) ≫ (twistIso e (t i)).hom ≫
        twistExt (p i (ht i)) (by have := ht i; push_cast; lia) = z := by
  obtain rfl : t = fun i : Fin n ↦ b - (i : ℕ) := funext fun i ↦ by have := ht i; lia
  have hd (i : Fin n) : 2 * (b - (i : ℕ)) + (2 * (i : ℕ) : ℕ) = 2 * b := by push_cast; lia
  simp_rw [twistIso_comp_twistExt e p _ hd]
  exact existsUnique_extBasis _ hd h m z

/-- A basis of extensions gives a basis of maps of degree zero. -/
theorem isImageBasis_twistExt [EnoughInjectives B] {G : B ⥤ A} [G.Additive] (adj : U ⊣ G)
    (h : ∀ (X : A) (m : ℕ), IsExtBasis U (fun i : Fin n ↦ (Ext.mk₀ (e (b - (i : ℕ))).hom).comp
      (p i (sub_add_cancel b _)) (zero_add _)) X m) :
    IsImageBasis U.mapDerivedPlus fun i ↦
      (twistIso e (t i)).hom ≫ twistExt (p i (ht i)) (by have := ht i; push_cast; lia) := by
  obtain rfl : t = fun i : Fin n ↦ b - (i : ℕ) := funext fun i ↦ by have := ht i; lia
  have hd (i : Fin n) : 2 * (b - (i : ℕ)) + (2 * (i : ℕ) : ℕ) = 2 * b := by push_cast; lia
  exact (congrArg (IsImageBasis _) (funext fun i ↦ twistIso_comp_twistExt e p i hd)).mpr
    (isImageBasis_extBasis adj _ hd h)

end Basis

end FurtherNotions.WebsterWilliamson
