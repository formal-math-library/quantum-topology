import Canon.Lemmas.LanglandsSatake.Fibre.FibreClass
import Canon.Lemmas.LanglandsSatake.Fibre.PairRestriction

/-!
# Restriction of products of classes to a fibre

A class `e` from a module of a family to the direct image of one of the fibre restricts families of
classes when the Gysin map of the fibre is bijective: the restriction of `x` is the `y` whose Gysin
map is `x` followed by `e`.  For bifunctors on the family and on the fibre, exchanged by `ξ`, with
classes of that kind carried by the products, the restriction of a product is the product of the
restriction with the family with signs.

## Main definitions

* `LanglandsSatake.gradedGysin`: the Gysin map on families of classes.
* `LanglandsSatake.fibreRestrict`: the restriction to a fibre.

## Main results

* `LanglandsSatake.injective_fibreRestrict`, `LanglandsSatake.surjective_fibreRestrict`.
* `LanglandsSatake.fibreRestrict_product`: the restriction of a product.
* `LanglandsSatake.fibreRestrict_comp_lift`: the same on tensors.
* `LanglandsSatake.carry_cutClass`, `LanglandsSatake.sign_cutClass`: the hypotheses for classes of
  cuts.
-/

universe w t v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory Limits Abelian
open scoped TensorProduct

noncomputable section

namespace LanglandsSatake

section Fibre

variable (k : Type t) [Field k] {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀]
  [HasExt.{w} C₀] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C]
  (j : C₀ ⥤ C) [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  {O : C} {O₀ : C₀} {c : ℕ} (γ : Ext.{w} O (j.obj O₀) c)

/-- The Gysin map on families of classes. -/
def gradedGysin (N : C₀) : (∀ n, Ext.{w} O₀ N n) →ₗ[k] ∀ n, Ext.{w} O (j.obj N) n where
  toFun y := gradedComp (gradedSingle γ) (gradedMap j y)
  map_add' y y' := by rw [gradedMap_add, gradedComp_add]
  map_smul' r y := by rw [gradedMap_smul, gradedComp_smul]; rfl

theorem gradedGysin_apply {N : C₀} (y : ∀ n, Ext.{w} O₀ N n) :
    gradedGysin k j γ N y = gradedComp (gradedSingle γ) (gradedMap j y) :=
  rfl

theorem gradedGysin_apply_add {N : C₀} (y : ∀ n, Ext.{w} O₀ N n) (n : ℕ) :
    gradedGysin k j γ N y (c + n) = gysinClass j γ rfl (y n) :=
  gradedSingle_gradedComp γ (gradedMap j y) n

variable {γ} {K : C} {K₀ : C₀}
  (hγ : ∀ n, Function.Bijective (gysinClass j γ (N := K₀) (m := n) rfl))

include hγ in
theorem injective_gradedGysin : Function.Injective (gradedGysin k j γ K₀) :=
  fun y y' h => funext fun n => (hγ n).1 (by
    simpa only [gradedGysin_apply_add] using congrFun h (c + n))

include hγ in
/-- The Gysin map in one degree, as an equivalence. -/
def gysinEquiv (n : ℕ) : Ext.{w} O₀ K₀ n ≃ₗ[k] Ext.{w} O (j.obj K₀) (c + n) :=
  LinearEquiv.ofBijective
    { toFun := gysinClass j γ rfl
      map_add' := fun y y' => by simp [gysinClass, Ext.mapExactFunctor_add]
      map_smul' := fun r y => by simp [gysinClass, Functor.mapExactFunctor_smul] } (hγ n)

variable (e : Ext.{w} K (j.obj K₀) c)

/-- **The restriction to a fibre.** -/
def fibreRestrict : (∀ n, Ext.{w} O K n) →ₗ[k] ∀ n, Ext.{w} O₀ K₀ n :=
  LinearMap.pi fun n => (gysinEquiv k j hγ n).symm.toLinearMap ∘ₗ
    { toFun := fun x => x.comp e (add_comm n c)
      map_add' := fun x x' => by simp
      map_smul' := fun r x => by simp } ∘ₗ LinearMap.proj n

theorem gysinClass_fibreRestrict (x : ∀ n, Ext.{w} O K n) (n : ℕ) :
    gysinClass j γ rfl (fibreRestrict k j hγ e x n) = (x n).comp e (add_comm n c) :=
  (gysinEquiv k j hγ n).apply_symm_apply _

/-- The Gysin map of the restriction is the family followed by the class. -/
theorem gradedGysin_fibreRestrict (x : ∀ n, Ext.{w} O K n) :
    gradedGysin k j γ K₀ (fibreRestrict k j hγ e x) = gradedComp x (gradedSingle e) := by
  funext m
  rcases Nat.lt_or_ge m c with hm | hm
  · rw [gradedGysin_apply, gradedSingle_gradedComp_eq_zero _ _ hm,
      gradedComp_gradedSingle_eq_zero _ _ hm]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [gradedGysin_apply_add, gysinClass_fibreRestrict]
    suffices ∀ (l : ℕ) (hl : n + c = l),
        (x n).comp e hl = gradedComp x (gradedSingle e) l from this _ (add_comm n c)
    rintro _ rfl
    exact (gradedComp_gradedSingle x e n).symm

/-- The restriction is injective when following by the class is. -/
theorem injective_fibreRestrict
    (h : ∀ n, Function.Injective fun x : Ext.{w} O K n => x.comp e (add_comm n c)) :
    Function.Injective (fibreRestrict k j hγ e) := fun x x' hx => funext fun n => h n (by
  simpa only [gysinClass_fibreRestrict] using
    congrArg (gysinClass j γ rfl) (congrFun hx n))

/-- The restriction is surjective when following by the class is. -/
theorem surjective_fibreRestrict
    (h : ∀ n, Function.Surjective fun x : Ext.{w} O K n => x.comp e (add_comm n c)) :
    Function.Surjective (fibreRestrict k j hγ e) := fun y =>
  ⟨fun n => (h n (gysinClass j γ rfl (y n))).choose, funext fun n => (hγ n).1 <|
    (gysinClass_fibreRestrict k j hγ e _ n).trans
      (h n (gysinClass j γ rfl (y n))).choose_spec⟩

end Fibre

section Product

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] [EnoughInjectives C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  (j₁ : C₁₀ ⥤ C₁) [j₁.Additive] [j₁.Linear k] [PreservesFiniteLimits j₁]
  [PreservesFiniteColimits j₁]
  (j : D₀ ⥤ D) [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, PreservesFiniteLimits (B₀.obj X)]
  [∀ X, PreservesFiniteColimits (B₀.obj X)] [∀ Y, (B₀.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  (ξ : j₁ ⋙ B ⟶ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj j)
  {X X' : C₁} {X₀ X₀' : C₁₀} {Y Y' : C₂} {γ₁ : Ext.{w} X (j₁.obj X₀) 1}
  (hγ₁ : ∀ n, Function.Bijective (gysinClass j₁ γ₁ (N := X₀') (m := n) rfl))
  {γ : Ext.{w} ((B.obj X).obj Y) (j.obj ((B₀.obj X₀).obj Y)) 1}
  (hγ : ∀ n, Function.Bijective
    (gysinClass j γ (N := (B₀.obj X₀').obj Y') (m := n) rfl))
  (hγeq : γ = (γ₁.mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((ξ.app X₀).app Y)) (add_zero 1))
  (e₁ : Ext.{w} X' (j₁.obj X₀') 1)
  (e : ∀ Y, Ext.{w} ((B.obj X').obj Y) (j.obj ((B₀.obj X₀').obj Y)) 1)
  (he : ∀ (n : ℕ) (a : Ext.{w} X X' n),
    ((a.comp e₁ rfl).mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((ξ.app X₀').app Y))
        (add_zero (n + 1)) =
      (a.mapExactFunctor (B.flip.obj Y)).comp (e Y) rfl)
  (hsign : ∀ b : ∀ n, Ext.{w} Y Y' n,
    gradedComp (gradedMap (B.obj X') b) (gradedSingle (e Y')) =
      gradedComp (gradedSingle (e Y))
        (gradedMap j (gradedMap (B₀.obj X₀') (signedClasses k Y Y' b))))

omit [EnoughInjectives C₂] in
include hγeq he hsign in
/-- **The restriction of a product is the product of the restriction** with the signed family. -/
theorem fibreRestrict_product (a : ∀ n, Ext.{w} X X' n) (b : ∀ n, Ext.{w} Y Y' n) :
    fibreRestrict k j hγ (e Y')
        (gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b)) =
      gradedComp (gradedMap (B₀.flip.obj Y) (fibreRestrict k j₁ hγ₁ e₁ a))
        (gradedMap (B₀.obj X₀') (signedClasses k Y Y' b)) := by
  refine injective_gradedGysin k j hγ ?_
  let ν : j₁ ⋙ B.flip.obj Y ⟶ B₀.flip.obj Y ⋙ j :=
    { app := fun W => (ξ.app W).app Y
      naturality := fun _ _ f => congr_app (ξ.naturality f) Y }
  have h₁ : gradedComp (gradedMap (B.flip.obj Y) a) (gradedSingle (e Y)) =
      gradedPost (gradedMap (B.flip.obj Y) (gradedComp a (gradedSingle e₁)))
        ((ξ.app X₀').app Y) := by
    funext n
    obtain _ | n := n
    · rw [gradedComp_gradedSingle_eq_zero _ _ Nat.zero_lt_one]
      simp only [gradedPost, gradedMap, gradedComp_gradedSingle_eq_zero _ _ Nat.zero_lt_one,
        Ext.mapExactFunctor_zero, Ext.zero_comp]
    · simp only [gradedPost, gradedMap, gradedComp_gradedSingle]
      exact (he n (a n)).symm
  have h₂ : gradedPost (gradedMap (B.flip.obj Y) (gradedSingle γ₁)) ((ξ.app X₀).app Y) =
      gradedSingle γ := by
    rw [gradedMap_gradedSingle, hγeq]
    funext n
    by_cases h : 1 = n
    · subst h
      simp [gradedPost, gradedSingle_self]
    · simp [gradedPost, gradedSingle, h]
  rw [gradedGysin_fibreRestrict, gradedComp_assoc, hsign, ← gradedComp_assoc, h₁,
    ← gradedGysin_fibreRestrict k j₁ hγ₁ e₁ a, gradedGysin_apply, gradedGysin_apply,
    gradedMap_gradedComp, ← gradedComp_gradedPost, gradedMap_gradedComp, ← gradedComp_assoc]
  refine congrArg (fun z => gradedComp z _) ?_
  rw [show gradedPost (gradedMap (B.flip.obj Y) (gradedMap j₁ (fibreRestrict k j₁ hγ₁ e₁ a)))
      ((ξ.app X₀').app Y) = gradedPre ((ξ.app X₀).app Y)
        (gradedMap j (gradedMap (B₀.flip.obj Y) (fibreRestrict k j₁ hγ₁ e₁ a))) from
    gradedMap_square j₁ (B.flip.obj Y) (B₀.flip.obj Y) j ν _, ← gradedPost_gradedComp, h₂]

variable (boxS : (∀ n, Ext.{w} X X' n) →ₗ[k] (∀ n, Ext.{w} Y Y' n) →ₗ[k]
    ∀ n, Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n)
  (box₀ : (∀ n, Ext.{w} X₀ X₀' n) →ₗ[k] (∀ n, Ext.{w} Y Y' n) →ₗ[k]
    ∀ n, Ext.{w} ((B₀.obj X₀).obj Y) ((B₀.obj X₀').obj Y') n)
  (hS : ∀ a b, boxS a b = gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b))
  (h₀ : ∀ a b, box₀ a b = gradedComp (gradedMap (B₀.flip.obj Y) a) (gradedMap (B₀.obj X₀') b))

omit [EnoughInjectives C₂] in
include hγeq he hsign hS h₀ in
/-- The restriction of products as an equality of linear maps on tensors. -/
theorem fibreRestrict_comp_lift :
    fibreRestrict k j hγ (e Y') ∘ₗ TensorProduct.lift boxS =
      TensorProduct.lift box₀ ∘ₗ TensorProduct.map (fibreRestrict k j₁ hγ₁ e₁)
        (signedClasses k Y Y').toLinearMap :=
  TensorProduct.ext' fun a b => by
    simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, hS, h₀]
    exact fibreRestrict_product j₁ j B B₀ ξ hγ₁ hγ hγeq e₁ e he hsign a b

end Product

section Cut

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w} C₁]
  {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w} D₀]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, PreservesFiniteLimits (B₀.obj X)]
  [∀ X, PreservesFiniteColimits (B₀.obj X)]
  {j₁ : C₁₀ ⥤ C₁} {j : D₀ ⥤ D} [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (ξ : j₁ ⋙ B ⟶ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj j)
  {P₁ P₂ C : C₁ ⥤ C₁} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C₁} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π : P₁ ⟶ C)
  {Q₁ Q₂ C' : D ⥤ D} [Q₁.Additive] [Q₂.Additive] [PreservesFiniteLimits Q₁]
  [PreservesFiniteLimits Q₂] [PreservesFiniteColimits Q₁] [PreservesFiniteColimits Q₂]
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π' : Q₁ ⟶ C')
  {X X' : C₁} {X₀' : C₁₀} {Y Y' : C₂} [(B.obj X' ⋙ C').Additive]
  [PreservesFiniteLimits (B.obj X' ⋙ C')] [PreservesFiniteColimits (B.obj X' ⋙ C')]
  (τ : B.obj X' ⋙ C' ⟶ B₀.obj X₀' ⋙ j)

omit [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [Q₁.Additive] [Q₂.Additive] [PreservesFiniteLimits Q₁] [PreservesFiniteLimits Q₂]
  [PreservesFiniteColimits Q₁] [PreservesFiniteColimits Q₂] [(B.obj X' ⋙ C').Additive]
  [PreservesFiniteLimits (B.obj X' ⋙ C')] [PreservesFiniteColimits (B.obj X' ⋙ C')]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ X, (B₀.obj X).Additive] [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [Abelian D₀] [HasExt.{w} D₀] [EnoughInjectives C₂] [HasExt.{w} C₂] [Linear k C₂] [Abelian C₂] in
/-- **Classes of cuts are carried by the products** as soon as the products carry the cuts of the
classes out of the source. -/
theorem carry_cutClass (θ₁ : C.obj X' ⟶ j₁.obj X₀')
    (t : (B.obj (C.obj X')).obj Y ⟶ C'.obj ((B.obj X').obj Y))
    (hτ : t ≫ τ.app Y = (B.flip.obj Y).map θ₁ ≫ (ξ.app X₀').app Y)
    (ht : ∀ (n : ℕ) (a : Ext.{w} X X' n),
      ((a.comp (cutClass hP π X') rfl).mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ t)
          (add_zero (n + 1)) =
        (a.mapExactFunctor (B.flip.obj Y)).comp (cutClass hQ π' ((B.obj X').obj Y)) rfl)
    (n : ℕ) (a : Ext.{w} X X' n) :
    ((a.comp ((cutClass hP π X').comp (Ext.mk₀ θ₁) (add_zero 1)) rfl).mapExactFunctor
          (B.flip.obj Y)).comp (Ext.mk₀ ((ξ.app X₀').app Y)) (add_zero (n + 1)) =
      (a.mapExactFunctor (B.flip.obj Y)).comp
        ((cutClass hQ π' ((B.obj X').obj Y)).comp (Ext.mk₀ (τ.app Y)) (add_zero 1)) rfl := by
  rw [← Ext.comp_assoc_of_third_deg_zero a, Ext.mapExactFunctor_comp _ _ _ (add_zero (n + 1)),
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ _) (Ext.mk₀ _),
    Ext.mk₀_comp_mk₀, ← hτ, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ t), ht n a, Ext.comp_assoc_of_third_deg_zero]

omit [Abelian C₁] [HasExt.{w} C₁] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] in
/-- **Classes of cuts pass families of the second factor with signs.** -/
theorem sign_cutClass (b : ∀ n, Ext.{w} Y Y' n) :
    gradedComp (gradedMap (B.obj X') b)
        (gradedSingle ((cutClass hQ π' ((B.obj X').obj Y')).comp (Ext.mk₀ (τ.app Y'))
          (add_zero 1))) =
      gradedComp
        (gradedSingle ((cutClass hQ π' ((B.obj X').obj Y)).comp (Ext.mk₀ (τ.app Y)) (add_zero 1)))
        (gradedMap j (gradedMap (B₀.obj X₀') (signedClasses k Y Y' b))) := by
  have := comp_preservesFiniteLimits (B₀.obj X₀') j
  have := comp_preservesFiniteColimits (B₀.obj X₀') j
  have hsingle : ∀ Y, gradedSingle
      ((cutClass hQ π' ((B.obj X').obj Y)).comp (Ext.mk₀ (τ.app Y)) (add_zero 1)) =
      gradedPost (gradedSingle (cutClass hQ π' ((B.obj X').obj Y))) (τ.app Y) := fun Y => by
    funext n
    by_cases h : 1 = n
    · subst h
      simp [gradedPost, gradedSingle_self]
    · simp [gradedPost, gradedSingle, h]
  rw [hsingle, hsingle, gradedComp_gradedPost,
    gradedMap_gradedComp_cutClass (k := k) B hQ π' b, ← gradedComp_gradedPost,
    gradedMap_naturality τ, ← gradedPost_gradedComp, gradedMap_comp]

end Cut

end LanglandsSatake

end
