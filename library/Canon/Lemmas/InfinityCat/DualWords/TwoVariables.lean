import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.EqToHom

/-!
# Arrows between values of functors of two variables

Let `C` and `C'` be functors of two variables that agree along functors `G` and `V` of the two
variables.  An arrow `u ⟶ V u'` then gives arrows `C (x, u) ⟶ C' (G x, u')`, natural in `x` and
compatible with composition.  A functor that is an isomorphism of categories has a strict inverse.

## Main definitions and results

* `Supplements.cutMap`, with `cutMap_naturality`, `cutMap_id` and `cutMap_comp`.
* `Supplements.strictInverse`: the strict inverse.
-/

universe v v' v'' w w' w'' t t' t'' s s' s'' r r'

open CategoryTheory

namespace Supplements

section CutMap

variable {𝒜 : Type r} [Category.{r'} 𝒜] {H : Type v} [Category.{w} H] {H' : Type v'}
  [Category.{w'} H'] {H'' : Type v''} [Category.{w''} H''] {U : Type t} [Category.{s} U]
  {U' : Type t'} [Category.{s'} U'] {U'' : Type t''} [Category.{s''} U'']
  {C : H × U ⥤ 𝒜} {C' : H' × U' ⥤ 𝒜} {C'' : H'' × U'' ⥤ 𝒜} {G : H ⥤ H'} {V : U' ⥤ U}
  (e : G.prod (𝟭 U') ⋙ C' = (𝟭 H).prod V ⋙ C)

/-- The arrow between the values of two functors of two variables. -/
def cutMap {u : U} {u' : U'} (ε : u ⟶ V.obj u') (x : H) : C.obj (x, u) ⟶ C'.obj (G.obj x, u') :=
  C.map (Prod.mkHom (𝟙 x) ε) ≫ eqToHom (Functor.congr_obj e (x, u')).symm

/-- The values of the second functor on arrows. -/
theorem map_eq_of_comp_eq {x y : H} (f : x ⟶ y) {a b : U'} (g : a ⟶ b) :
    C'.map (Prod.mkHom (G.map f) g) = eqToHom (Functor.congr_obj e (x, a)) ≫
      C.map (Prod.mkHom f (V.map g)) ≫ eqToHom (Functor.congr_obj e (y, b)).symm :=
  Functor.congr_hom e (Prod.mkHom f g : (x, a) ⟶ (y, b))

/-- The arrows are natural. -/
theorem cutMap_naturality {u : U} {u' : U'} (ε : u ⟶ V.obj u') {x y : H} (f : x ⟶ y) :
    C.map (Prod.mkHom f (𝟙 u)) ≫ cutMap e ε y =
      cutMap e ε x ≫ C'.map (Prod.mkHom (G.map f) (𝟙 u')) := by
  rw [cutMap, cutMap, map_eq_of_comp_eq e, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Category.assoc, ← Category.assoc, ← C.map_comp, ← C.map_comp]
  congr 2
  exact Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.id_comp ε).trans (by simp))

/-- The arrow of an identity. -/
theorem cutMap_id {G : H ⥤ H} {V : U ⥤ U} (e : G.prod (𝟭 U) ⋙ C = (𝟭 H).prod V ⋙ C)
    (hG : G = 𝟭 H) (hV : V = 𝟭 U) {u : U} (ε : u ⟶ V.obj u) (hu : u = V.obj u)
    (hε : ε = eqToHom hu) {x : H} (h : x = G.obj x) :
    cutMap e ε x = C.map (Prod.mkHom (eqToHom h) (𝟙 u)) := by
  subst hG hV hε
  simp only [cutMap, eqToHom_refl, Category.comp_id]

/-- The arrow of a composite. -/
theorem cutMap_comp {G' : H' ⥤ H''} {V' : U'' ⥤ U'}
    (e' : G'.prod (𝟭 U'') ⋙ C'' = (𝟭 H').prod V' ⋙ C') {G'' : H ⥤ H''} {V'' : U'' ⥤ U}
    (e'' : G''.prod (𝟭 U'') ⋙ C'' = (𝟭 H).prod V'' ⋙ C) (hG : G'' = G ⋙ G') (hV : V'' = V' ⋙ V)
    {u : U} {u' : U'} {u'' : U''} (ε : u ⟶ V.obj u') (ε' : u' ⟶ V'.obj u'')
    (ε'' : u ⟶ V''.obj u'') (hu : V.obj (V'.obj u'') = V''.obj u'')
    (hε : ε'' = ε ≫ V.map ε' ≫ eqToHom hu) {x : H} (h : G''.obj x = G'.obj (G.obj x)) :
    cutMap e ε x ≫ cutMap e' ε' (G.obj x) =
      cutMap e'' ε'' x ≫ C''.map (Prod.mkHom (eqToHom h) (𝟙 u'')) := by
  subst hG hV hε
  have h₁ : C'.map (Prod.mkHom (𝟙 (G.obj x)) ε') = _ :=
    (congrArg (fun f => C'.map (Prod.mkHom f ε')) (G.map_id x).symm).trans
      (map_eq_of_comp_eq e (𝟙 x) ε')
  have h₂ : C''.map (Prod.mkHom (eqToHom h) (𝟙 u'')) = 𝟙 _ := C''.map_id _
  rw [h₂, cutMap, cutMap, cutMap, h₁]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
    eqToHom_trans]
  rw [← Category.assoc, ← C.map_comp]
  congr 2
  exact Prod.ext (Category.id_comp _) rfl

end CutMap

section Squares

variable {H : Type v} [Category.{w} H] {H' : Type v'} [Category.{w'} H'] {U : Type t}
  [Category.{s} U] {U' : Type t'} [Category.{s'} U'] {N : Type v''} [Category.{w''} N]
  {N' : Type t''} [Category.{s''} N'] {K K' K₁ 𝒜 : Type r} [Category.{r'} K] [Category.{r'} K']
  [Category.{r'} K₁] [Category.{r'} 𝒜]

/-- Functors of two variables that agree along functors of the variables, from their parts. -/
theorem prod_comp_eq {a : H ⥤ H'} {b : N' ⥤ N} {c : U' ⥤ U} {i : U ⥤ N} {i' : U' ⥤ N'}
    {P : H × N ⥤ K} {P' : H' × N' ⥤ K'} {P₁ : H × N' ⥤ K₁} {x : K₁ ⥤ K'} {y : K₁ ⥤ K}
    {m : K ⥤ 𝒜} {m' : K' ⥤ 𝒜} (h₁ : a.prod (𝟭 N') ⋙ P' = P₁ ⋙ x)
    (h₂ : (𝟭 H).prod b ⋙ P = P₁ ⋙ y) (h₃ : x ⋙ m' = y ⋙ m) (h₄ : i' ⋙ b = c ⋙ i) :
    a.prod (𝟭 U') ⋙ (𝟭 H').prod i' ⋙ P' ⋙ m' = (𝟭 H).prod c ⋙ (𝟭 H).prod i ⋙ P ⋙ m := by
  calc
    _ = (𝟭 H).prod i' ⋙ (a.prod (𝟭 N') ⋙ P') ⋙ m' := rfl
    _ = (𝟭 H).prod i' ⋙ P₁ ⋙ (x ⋙ m') := by rw [h₁]; rfl
    _ = (𝟭 H).prod i' ⋙ (P₁ ⋙ y) ⋙ m := by rw [h₃]; rfl
    _ = (𝟭 H).prod (i' ⋙ b) ⋙ P ⋙ m := by rw [← h₂]; rfl
    _ = _ := by rw [h₄]; rfl

/-- Functors of two variables that agree, after functors of the first variable. -/
theorem prod_comp_eq' {a : H ⥤ H'} {i : H ⥤ N} {i' : H' ⥤ N'} {b : N ⥤ N'} {c : U' ⥤ U}
    {t : N × U ⥤ 𝒜} {t' : N' × U' ⥤ 𝒜} (h₁ : a ⋙ i' = i ⋙ b)
    (h₂ : b.prod (𝟭 U') ⋙ t' = (𝟭 N).prod c ⋙ t) :
    a.prod (𝟭 U') ⋙ i'.prod (𝟭 U') ⋙ t' = (𝟭 H).prod c ⋙ i.prod (𝟭 U) ⋙ t := by
  calc
    _ = (a ⋙ i').prod (𝟭 U') ⋙ t' := rfl
    _ = i.prod (𝟭 U') ⋙ (b.prod (𝟭 U') ⋙ t') := by rw [h₁]; rfl
    _ = _ := by rw [h₂]; rfl

/-- The base of a functor of two variables, from its parts. -/
theorem prod_comp_base {𝒟 : Type t'} [Category.{s'} 𝒟] {i : U ⥤ N} {P : H × N ⥤ K} {m : K ⥤ 𝒜}
    {q : 𝒜 ⥤ 𝒟} {z : K ⥤ N} {b : N ⥤ 𝒟} {f : U ⥤ 𝒟} (h₁ : m ⋙ q = z ⋙ b)
    (h₂ : P ⋙ z = CategoryTheory.Prod.snd H N) (h₃ : i ⋙ b = f) :
    ((𝟭 H).prod i ⋙ P ⋙ m) ⋙ q = CategoryTheory.Prod.snd H U ⋙ f := by
  calc
    _ = (𝟭 H).prod i ⋙ P ⋙ (m ⋙ q) := rfl
    _ = (𝟭 H).prod i ⋙ (P ⋙ z) ⋙ b := by rw [h₁]; rfl
    _ = CategoryTheory.Prod.snd H U ⋙ (i ⋙ b) := by rw [h₂]; rfl
    _ = _ := by rw [h₃]

end Squares

section StrictInverse

variable {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D] (F : C ⥤ D) [F.Full]
  [F.Faithful] {g : D → C} (hg : ∀ d, F.obj (g d) = d)

/-- The strict inverse of a full and faithful functor that is a bijection on objects. -/
noncomputable def strictInverse : D ⥤ C where
  obj := g
  map f := F.preimage (eqToHom (hg _) ≫ f ≫ eqToHom (hg _).symm)
  map_id d := F.map_injective (by simp)
  map_comp f f' := F.map_injective (by simp)

/-- It is an inverse on one side. -/
theorem strictInverse_comp : strictInverse F hg ⋙ F = 𝟭 D :=
  Functor.ext hg fun _ _ _ => F.map_preimage _

/-- It is an inverse on the other side. -/
theorem comp_strictInverse (hg' : ∀ c, g (F.obj c) = c) : F ⋙ strictInverse F hg = 𝟭 C :=
  have key : ∀ {a b : C} (h : a = b) (h' : F.obj a = F.obj b), F.map (eqToHom h) = eqToHom h' := by
    rintro a _ rfl _
    exact F.map_id a
  Functor.ext hg' fun a b f => F.map_injective ((F.map_preimage _).trans (by
    rw [F.map_comp, F.map_comp]
    exact congrArg₂ (· ≫ ·) (key _ _).symm (congrArg (F.map f ≫ ·) (key _ _).symm)))

end StrictInverse

end Supplements
