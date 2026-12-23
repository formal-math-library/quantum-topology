import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Homotopy fibre products of nerves over a groupoid

For functors into a groupoid, the homotopy fibre product of the nerves by paths is the nerve of
the categorical fibre product: an isomorphism of objects of the groupoid is a path in its nerve.

## Main results

* `FurtherTheory.RelativeMapping.nerveToHoPullback F G`: the comparison, an isomorphism.
* `FurtherTheory.RelativeMapping.nerveMap_comp_nerveToHoPullback`: on a strict cone it is the
  comparison by constant paths.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite SSet HigherCat

noncomputable section

namespace FurtherTheory.RelativeMapping

variable {C D Z : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} Z] (F : C ⥤ Z) (G : D ⥤ Z)

/-- The natural transformation between the two composites out of the categorical fibre product. -/
abbrev squareTransformation :
    CategoricalPullback.π₁ F G ⋙ F ⟶ CategoricalPullback.π₂ F G ⋙ G :=
  (CatCommSq.iso (CategoricalPullback.π₁ F G) (CategoricalPullback.π₂ F G) F G).hom

/-- The nerve of the categorical fibre product maps to the homotopy fibre product of the nerves:
a chain goes to its two projections and the path given by its isomorphisms. -/
def nerveToHoPullback :
    nerve (CategoricalPullback F G) ⟶ hoPullback (nerveMap F) (nerveMap G) :=
  hoPullback.mk (nerveMap (CategoricalPullback.π₁ F G)) (nerveMap (CategoricalPullback.π₂ F G))
    (curry ((β_ _ _).hom ≫ nerveHomotopyMap (squareTransformation F G)))
    (by
      rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc,
        show pathSpace.incl (nerve (CategoricalPullback F G)) 0 ≫ (β_ _ _).hom = ι₀ from
          CartesianMonoidalCategory.hom_ext _ _ rfl rfl, nerveHomotopyMap_ι₀]
      rfl)
    (by
      rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc,
        show pathSpace.incl (nerve (CategoricalPullback F G)) 1 ≫ (β_ _ _).hom = ι₁ from
          CartesianMonoidalCategory.hom_ext _ _ rfl rfl, nerveHomotopyMap_ι₁]
      rfl)

/-- The functor to the product of two ordinals from its lift to a larger universe. -/
def pairDown (n : ℕ) : ULift.{w} (Fin (1 + 1) × Fin (n + 1)) ⥤ Fin 2 × Fin (n + 1) :=
  Functor.prod'
    (Monotone.functor (f := fun x : ULift.{w} (Fin (1 + 1) × Fin (n + 1)) => x.down.1)
      fun x y (h : x ≤ y) => (show x.down ≤ y.down from h).1)
    (Monotone.functor (f := fun x : ULift.{w} (Fin (1 + 1) × Fin (n + 1)) => x.down.2)
      fun x y (h : x ≤ y) => (show x.down ≤ y.down from h).2)

/-- The lift to a larger universe of the product of two ordinals. -/
def pairUp (n : ℕ) : Fin 2 × Fin (n + 1) ⥤ ULift.{w} (Fin (1 + 1) × Fin (n + 1)) where
  obj p := ULift.up p
  map {p q} f := homOfLE (show p ≤ q from ⟨leOfHom f.1, leOfHom f.2⟩)

/-- Lifting and going down is the identity. -/
theorem pairUp_pairDown (n : ℕ) : pairUp.{w} n ⋙ pairDown n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => Prod.ext rfl rfl) fun _ _ _ =>
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The path over one simplex of a natural transformation of chains. -/
def simplexPath {n : ℕ} {a b : ComposableArrows Z n} (τ : a ⟶ b) :
    (Δ[1] : SSet.{w}) ⊗ Δ[n] ⟶ nerve Z :=
  (prodStdSimplex.isoNerve 1 n).hom ≫
    nerveMap (pairDown n ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ))

/-- A natural transformation of chains is determined by its path. -/
theorem simplexPath_injective {n : ℕ} {a b : ComposableArrows Z n} {τ τ' : a ⟶ b}
    (h : simplexPath τ = simplexPath τ') : τ = τ' := by
  have h₁ : pairDown n ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ) =
      pairDown n ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ') :=
    congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective
      (X := Cat.of _) (Y := Cat.of Z) (a₁ := Functor.toCatHom _) (a₂ := Functor.toCatHom _)
      ((Iso.cancel_iso_hom_left _ _ _).1 h))
  have h₂ : Functor.uncurry.obj (ComposableArrows.mk₁ τ) =
      Functor.uncurry.obj (ComposableArrows.mk₁ τ') := by
    rw [← Functor.id_comp (Functor.uncurry.obj (ComposableArrows.mk₁ τ)),
      ← pairUp_pairDown, Functor.assoc, h₁, ← Functor.assoc, pairUp_pairDown, Functor.id_comp]
  refine NatTrans.ext (funext fun i => ?_)
  have h₃ := Functor.congr_hom h₂
    (show ((0 : Fin 2), i) ⟶ ((1 : Fin 2), i) from (homOfLE (Fin.zero_le _), 𝟙 i))
  simp only [Functor.uncurry_obj_map, ComposableArrows.mk₁_map, CategoryTheory.Functor.map_id,
    Category.comp_id] at h₃
  exact h₃.trans ((Category.id_comp _).trans (Category.comp_id _))

variable {F G} in
/-- On a simplex the path of the comparison is that of the isomorphisms along the chain. -/
theorem whiskerLeft_path {n : ℕ} (s : ComposableArrows (CategoricalPullback F G) n) :
    (Δ[1] : SSet.{w}) ◁ SSet.yonedaEquiv.symm s ≫
        (β_ _ _).hom ≫ nerveHomotopyMap (squareTransformation F G) =
      simplexPath (Functor.whiskerLeft s (squareTransformation F G)) := by
  have hK : ComposableArrows.mk₁ (Functor.whiskerLeft s (squareTransformation F G)) =
      ComposableArrows.mk₁ (squareTransformation F G) ⋙
        (Functor.whiskeringLeft _ _ _).obj s :=
    ComposableArrows.ext₁ rfl rfl (by
      ext i
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [simplexPath, hK]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_
  rfl

/-- A path over one simplex is that of a natural transformation of its ends. -/
theorem exists_simplexPath_eq {n : ℕ} (a b : ComposableArrows Z n)
    (q : (Δ[1] : SSet.{w}) ⊗ Δ[n] ⟶ nerve Z)
    (h₀ : pathSpace.incl Δ[n] 0 ≫ q = SSet.yonedaEquiv.symm a)
    (h₁ : pathSpace.incl Δ[n] 1 ≫ q = SSet.yonedaEquiv.symm b) :
    ∃ τ : a ⟶ b, simplexPath τ = q := by
  let e := prodStdSimplex.isoNerve.{w} 1 n
  let Ψ : ULift.{w} (Fin (1 + 1) × Fin (n + 1)) ⥤ Z :=
    (nerveFunctor.preimage (X := Cat.of _) (Y := Cat.of Z) (e.inv ≫ q)).toFunctor
  have hΨ : e.hom ≫ nerveMap Ψ = q :=
    (congrArg (e.hom ≫ ·) (nerveFunctor.map_preimage (X := Cat.of _) (Y := Cat.of Z)
      (e.inv ≫ q))).trans (e.hom_inv_id_assoc q)
  let K : Fin 2 ⥤ ComposableArrows Z n := Functor.curry.obj (pairUp n ⋙ Ψ)
  have hK₀ : K.obj 0 = a := by
    have h := (congrArg SSet.yonedaEquiv (hΨ ▸ h₀)).trans (Equiv.apply_symm_apply _ _)
    refine Eq.trans ?_ h
    refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
    exact Eq.trans (congrArg Ψ.map (Subsingleton.elim _ _))
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hK₁ : K.obj 1 = b := by
    have h := (congrArg SSet.yonedaEquiv (hΨ ▸ h₁)).trans (Equiv.apply_symm_apply _ _)
    refine Eq.trans ?_ h
    refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
    exact Eq.trans (congrArg Ψ.map (Subsingleton.elim _ _))
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨eqToHom hK₀.symm ≫ ComposableArrows.map' K 0 1 ≫ eqToHom hK₁, ?_⟩
  have hK :
      ComposableArrows.mk₁ (eqToHom hK₀.symm ≫ ComposableArrows.map' K 0 1 ≫ eqToHom hK₁) = K :=
    ComposableArrows.ext₁ hK₀.symm hK₁.symm rfl
  rw [simplexPath, hK, ← hΨ]
  congr 2
  rw [show Functor.uncurry.obj K = pairUp n ⋙ Ψ from Functor.uncurry_obj_curry_obj _]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  exact Eq.trans (congrArg Ψ.map (Subsingleton.elim _ _))
    ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [IsGroupoid Z]

/-- Over a groupoid the comparison is an isomorphism. -/
theorem isIso_nerveToHoPullback : IsIso (nerveToHoPullback F G) := by
  have key : ∀ (n : ℕ) (φ : (Δ[n] : SSet.{w}) ⟶ hoPullback (nerveMap F) (nerveMap G)),
      ∃! ψ, ψ ≫ nerveToHoPullback F G = φ := by
    intro n φ
    let a : ComposableArrows C n := SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _)
    let b : ComposableArrows D n := SSet.yonedaEquiv (φ ≫ hoPullback.snd _ _)
    let q := uncurry (φ ≫ hoPullback.path _ _)
    have h₀ : pathSpace.incl Δ[n] 0 ≫ q = SSet.yonedaEquiv.symm (a ⋙ F : ComposableArrows Z n) := by
      rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀]
      apply SSet.yonedaEquiv.injective
      exact Eq.trans rfl (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have h₁ : pathSpace.incl Δ[n] 1 ≫ q = SSet.yonedaEquiv.symm (b ⋙ G : ComposableArrows Z n) := by
      rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁]
      apply SSet.yonedaEquiv.injective
      exact Eq.trans rfl (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have comps : ∀ s : ComposableArrows (CategoricalPullback F G) n,
        (SSet.yonedaEquiv.symm s ≫ nerveToHoPullback F G) ≫ hoPullback.fst _ _ =
            SSet.yonedaEquiv.symm (s ⋙ CategoricalPullback.π₁ F G : ComposableArrows C n) ∧
          (SSet.yonedaEquiv.symm s ≫ nerveToHoPullback F G) ≫ hoPullback.snd _ _ =
            SSet.yonedaEquiv.symm (s ⋙ CategoricalPullback.π₂ F G : ComposableArrows D n) ∧
          uncurry ((SSet.yonedaEquiv.symm s ≫ nerveToHoPullback F G) ≫ hoPullback.path _ _) =
            simplexPath (Functor.whiskerLeft s (squareTransformation F G)) := by
      intro s
      refine ⟨?_, ?_, ?_⟩
      · rw [nerveToHoPullback, Category.assoc, hoPullback.mk_fst]
        apply SSet.yonedaEquiv.injective
        exact (SSet.yonedaEquiv_comp _ _).trans
          ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm)
      · rw [nerveToHoPullback, Category.assoc, hoPullback.mk_snd]
        apply SSet.yonedaEquiv.injective
        exact (SSet.yonedaEquiv_comp _ _).trans
          ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm)
      · rw [nerveToHoPullback, Category.assoc, hoPullback.mk_path, uncurry_natural_left,
          uncurry_curry, whiskerLeft_path]
    obtain ⟨τ, hτ⟩ := exists_simplexPath_eq _ _ q h₀ h₁
    have : IsIso τ := (NatTrans.isIso_iff_isIso_app τ).2 fun _ => IsGroupoid.all_isIso _
    let s : ComposableArrows (CategoricalPullback F G) n :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G _).obj
        ⟨a, b, @asIso _ _ _ _ τ this⟩
    refine ⟨SSet.yonedaEquiv.symm s, ?_, ?_⟩
    · obtain ⟨c₁, c₂, c₃⟩ := comps s
      refine hoPullback.hom_ext (c₁.trans ?_) (c₂.trans ?_) (uncurry_injective (c₃.trans ?_))
      · exact (Equiv.symm_apply_eq _).2 rfl
      · exact (Equiv.symm_apply_eq _).2 rfl
      · exact hτ
    · intro ψ hψ
      obtain ⟨r, rfl⟩ := SSet.yonedaEquiv.symm.surjective ψ
      obtain ⟨c₁, c₂, c₃⟩ := comps r
      rw [hψ] at c₁ c₂ c₃
      let S : CategoricalPullback.CatCommSqOver F G (Fin (n + 1)) :=
        ⟨r ⋙ CategoricalPullback.π₁ F G, r ⋙ CategoricalPullback.π₂ F G,
          Functor.isoWhiskerLeft r (CatCommSq.iso (CategoricalPullback.π₁ F G)
            (CategoricalPullback.π₂ F G) F G)⟩
      suffices hS : S = ⟨a, b, @asIso _ _ _ _ τ this⟩ from
        congrArg SSet.yonedaEquiv.symm (congrArg
          (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G
            (Fin (n + 1))).obj hS)
      have e₁ : S.fst = a := ((Equiv.symm_apply_eq _).1 c₁.symm)
      have e₂ : S.snd = b := ((Equiv.symm_apply_eq _).1 c₂.symm)
      have e₃ : simplexPath S.iso.hom = simplexPath τ := c₃.symm.trans hτ.symm
      revert e₁ e₂ e₃
      generalize S = S'
      obtain ⟨S₁, S₂, S₃⟩ := S'
      intro e₁ e₂ e₃
      subst e₁ e₂
      exact congrArg (CategoricalPullback.CatCommSqOver.mk a b)
        (Iso.ext (simplexPath_injective e₃))
  suffices ∀ m, IsIso ((nerveToHoPullback F G).app m) from NatIso.isIso_of_isIso_app _
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun z => ?_⟩
  · refine SSet.yonedaEquiv.symm.injective
      ((key _ (SSet.yonedaEquiv.symm y ≫ nerveToHoPullback F G)).unique
      ?_ rfl)
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  · obtain ⟨ψ, hψ, -⟩ := key _ (SSet.yonedaEquiv.symm z)
    refine ⟨SSet.yonedaEquiv ψ, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hψ, Equiv.apply_symm_apply]

omit [IsGroupoid Z] in
/-- A strict cone of functors goes to the comparison by constant paths. -/
theorem nerveMap_comp_nerveToHoPullback {W : Type w} [Category.{w} W] (a : W ⥤ C) (b : W ⥤ D)
    (h : a ⋙ F = b ⋙ G) :
    nerveMap ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G W).obj
        ⟨a, b, eqToIso h⟩) ≫ nerveToHoPullback F G =
      hoPullback.lift (a := nerveMap a) (b := nerveMap b) (f := nerveMap F) (g := nerveMap G)
        (congrArg nerveMap h) := by
  refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
  · rw [nerveToHoPullback, Category.assoc, hoPullback.mk_fst]
    exact (hoPullback.lift_fst (congrArg nerveMap h)).symm
  · rw [nerveToHoPullback, Category.assoc, hoPullback.mk_snd]
    exact (hoPullback.lift_snd (congrArg nerveMap h)).symm
  · rw [nerveToHoPullback, Category.assoc, hoPullback.mk_path]
    erw [hoPullback.lift_path]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_natural_left,
      pathSpace.const, uncurry_curry]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨t, x⟩ := p
    change (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor x) ⋙
      (𝟭 (Fin 2)).prod ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G W
        ).obj ⟨a, b, eqToIso h⟩) ⋙ natTransCylinder (squareTransformation F G) = (x ⋙ a) ⋙ F
    have key : (𝟭 (Fin 2)).prod
          ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G W).obj
            ⟨a, b, eqToIso h⟩) ⋙ natTransCylinder (squareTransformation F G) =
        CategoryTheory.Prod.snd (Fin 2) W ⋙ a ⋙ F := by
      have hK : ComposableArrows.mk₁ (squareTransformation F G) ⋙
            (Functor.whiskeringLeft _ _ _).obj
              ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G W).obj
                ⟨a, b, eqToIso h⟩) =
          (Functor.const (Fin 2)).obj (a ⋙ F) :=
        ComposableArrows.ext₁ rfl h.symm (by
          ext i
          change (eqToIso h).hom.app i = _
          simp [eqToHom_app]
          erw [eqToHom_app, eqToHom_trans]
          rfl)
      refine Eq.trans ?_ (Eq.trans (congrArg Functor.uncurry.obj hK) ?_)
      · rfl
      · refine CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_
        simp
    exact congrArg (fun T => Functor.prod'
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor x ⋙ T) key

end FurtherTheory.RelativeMapping

end
