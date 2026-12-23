import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ClassifyingWeight
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.Weights
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.RationalWeights
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport

/-!
# Line bundles on `V × B𝔾ₘ` are detected on a curve

Let `N` be a line bundle of infinite order on a curve `X`.  A line bundle on `V × B𝔾ₘ`, for a
reduced scheme `V` of finite type, is trivial if it is so on `V × X` along `N`.  The same holds for
`V × B𝔾ₘ` in place of `V`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsSpectral.RankOne.eq_one_of_bundleMap_scheme`: for a scheme `V`.
* `LanglandsSpectral.RankOne.eq_one_of_bundleMap_timesGm`: for `V × B𝔾ₘ`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial DerivedGeometry
open DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open ClassicalLanglands (schemePrestack)
open LanglandsStatement.RankOne (gmSpec)
open LanglandsSpectral.RK1 (classifyingGm trivialPointGm finalScheme prodAtlas)
open LanglandsSpectral.CurveClasses (bundleMap)
open SatakeTheory.MainEquivalence (prodSecondMap)
open SatakeTheory.ModuleFibre (prodLiftMap)

noncomputable section

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

section Products

variable {k : Type u} [Field k] {Y X B T : ClassicalPrestack k}

/-- There is one map to the prestack with one point over each algebra. -/
theorem eq_toFinal (F : Y.toBasedCategory ⥤ᵇ (ClassicalPrestack.base k).toBasedCategory) :
    F = Y.toFinal := by
  obtain ⟨F, hF⟩ := F
  obtain rfl : F = Y.p := hF
  rfl

/-- The slice of `Y × B` at a point of `Y`. -/
abbrev slice (g : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (B : ClassicalPrestack k) : B.toBasedCategory ⥤ᵇ (Y.prod B).toBasedCategory :=
  prodLift (B.toFinal.comp g) (BasedFunctor.id _)

/-- The map of products given by a point of `Y` is the slice there. -/
theorem prodLift_eq_slice (g : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    prodLift ((fiberProductFst (ClassicalPrestack.base k).toFinal B.toFinal).comp g)
        (fiberProductSnd (ClassicalPrestack.base k).toFinal B.toFinal) =
      BasedFunctor.comp (fiberProductSnd (ClassicalPrestack.base k).toFinal B.toFinal)
        (slice g B) := by
  rw [eq_toFinal (fiberProductFst (ClassicalPrestack.base k).toFinal B.toFinal),
    ← eq_toFinal ((fiberProductSnd (ClassicalPrestack.base k).toFinal B.toFinal).comp B.toFinal)]
  rfl

/-- Slices are natural. -/
theorem comp_slice (b : X.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (g : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    b.comp (slice g B) = (slice g X).comp (prodSecondMap Y b) := by
  have e : b.comp (slice g B) = prodLift ((b.comp B.toFinal).comp g) b := rfl
  rw [e, eq_toFinal (b.comp B.toFinal)]
  rfl

variable [CharZero k]

/-- **Isomorphic morphisms** pull classes back alike. -/
theorem pullbackClass_toPrestackMap_eq {F G : Y.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α : F ⟶ G) : pullbackClass (toPrestackMap F) = pullbackClass (toPrestackMap G) :=
  pullbackClass_eq_of_areNaturallyEquivalentOver (areNaturallyEquivalentOver_toPrestackMap α)

/-- Classes pulled back in two steps. -/
theorem pullbackClass_toPrestackMap_comp (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : X.toBasedCategory ⥤ᵇ B.toBasedCategory) (c : SheafClasses B.toPrestack) :
    pullbackClass (toPrestackMap F) (pullbackClass (toPrestackMap G) c) =
      pullbackClass (toPrestackMap (F.comp G)) c :=
  (pullbackClass_pullbackClass _ _ c).trans
    (congrArg (fun f => pullbackClass f c) (toPrestackMap_comp F G).symm)

variable {b : X.toBasedCategory ⥤ᵇ B.toBasedCategory} {c : SheafClasses (Y.prod B).toPrestack}
  (h : pullbackClass (toPrestackMap (prodSecondMap Y b)) c = 1)
include h

/-- A class that is trivial along `Y × X ⟶ Y × B` is trivial along the points of `B` in the image of
`X`. -/
theorem pullbackClass_prodAtlas_eq_one
    {t : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ B.toBasedCategory}
    {x : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory} (α : t ⟶ x.comp b) :
    pullbackClass (toPrestackMap (prodAtlas Y t)) c = 1 := by
  have e : (prodAtlas Y x).comp (prodSecondMap Y b) = prodAtlas Y (x.comp b) := rfl
  have := pullbackClass_toPrestackMap_eq
    (prodLiftMap (𝟙 (BasedFunctor.id _)) (BasedCategory.whiskerLeft Y.toFinal α))
  refine (DFunLike.congr_fun this c).trans ?_
  refine (congrArg (fun F => pullbackClass (toPrestackMap F) c) e.symm).trans ?_
  rw [← pullbackClass_toPrestackMap_comp, h, map_one]

/-- It stays so after a change of `Y`. -/
theorem pullbackClass_prodSecondMap_eq_one (g : T.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    pullbackClass (toPrestackMap (prodSecondMap T b)) (pullbackClass (toPrestackMap (prodLift
      ((fiberProductFst T.toFinal B.toFinal).comp g) (fiberProductSnd T.toFinal B.toFinal))) c) =
        1 := by
  have e : (prodSecondMap T b).comp (prodLift
      ((fiberProductFst T.toFinal B.toFinal).comp g) (fiberProductSnd T.toFinal B.toFinal)) =
    (prodLift ((fiberProductFst T.toFinal X.toFinal).comp g)
      (fiberProductSnd T.toFinal X.toFinal)).comp (prodSecondMap Y b) := rfl
  rw [pullbackClass_toPrestackMap_comp, e, ← pullbackClass_toPrestackMap_comp, h, map_one]

/-- It is trivial along `X` on the slices. -/
theorem pullbackClass_slice_eq_one
    (g : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    pullbackClass (toPrestackMap b) (pullbackClass (toPrestackMap (slice g B)) c) = 1 := by
  rw [pullbackClass_toPrestackMap_comp, comp_slice, ← pullbackClass_toPrestackMap_comp, h, map_one]

end Products

section Lines

variable {k : Type u} [Field k]

/-- A line bundle at a rational point is trivial. -/
theorem nonempty_pullback_iso {V : Over (Spec (CommRingCat.of k))} {N : V.left.Modules}
    (hN : N.IsInvertible) (v : finalScheme (CommRingCat.of k) ⟶ V) :
    Nonempty ((Scheme.LineBundle.trivial (Spec (CommRingCat.of k))).1 ≅
      (Scheme.Modules.pullback v.left).obj N) := by
  obtain ⟨e⟩ := (Scheme.LineClass.mk_eq_one_iff (hL := hN.pullback v.left)).1
    (Scheme.LineClass.picEquiv.injective (Subsingleton.elim (α := CommRing.Pic k) _ _))
  exact ⟨e.symm⟩

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {N : X.left.Modules} (hN : N.IsInvertible)

/-- The weights of a class on `Y × B𝔾ₘ` that is trivial on `Y × X`. -/
theorem exists_weights_of_bundleMap {Y : ClassicalPrestack k}
    {c : SheafClasses (Y.prod (classifyingGm (CommRingCat.of k))).toPrestack}
    (h : pullbackClass (toPrestackMap (prodSecondMap Y (bundleMap hN))) c = 1) :
    ∃ δ : ∀ y : Y.obj, (Y.p.obj y)ˣ → (Y.p.obj y)ˣ,
      (∀ {y z : Y.obj} (φ : y ⟶ z) (t : (Y.p.obj y)ˣ),
        δ z (Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom t) =
          Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom (δ y t)) ∧
      ((∀ y t, δ y t = 1) → c = 1) ∧
      ∀ {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ Y.toBasedCategory),
        pullbackClass (toPrestackMap (prodLift ((fiberProductFst T.toFinal
          (classifyingGm (CommRingCat.of k)).toFinal).comp g) (fiberProductSnd T.toFinal
            (classifyingGm (CommRingCat.of k)).toFinal))) c = 1 →
          ∀ x t, δ (g.obj x) t = 1 := by
  obtain ⟨x⟩ := nonempty_curvePoint X
  obtain ⟨e⟩ := nonempty_pullback_iso hN x
  obtain ⟨α⟩ := nonempty_trivialPointGm_hom hN x e
  exact exists_weights (pullbackClass_prodAtlas_eq_one h α)

variable (hn : ∀ n : ℤ, Scheme.LineClass.mk N hN ^ n = 1 → n = 0)
include hn

/-- A line bundle on `Y × B𝔾ₘ` that is trivial on `Y × X` is trivial on the slices of `B𝔾ₘ`. -/
theorem pullbackClass_point_eq_one {Y : ClassicalPrestack k}
    {M : (QCoh (Y.prod (classifyingGm (CommRingCat.of k))).toPrestack : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle _ M)
    (h : pullbackClass (toPrestackMap (prodSecondMap Y (bundleMap hN))) (sheafClass M) = 1)
    (g : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    pullbackClass (toPrestackMap (prodLift ((fiberProductFst (ClassicalPrestack.base k).toFinal
      (classifyingGm (CommRingCat.of k)).toFinal).comp g) (fiberProductSnd
        (ClassicalPrestack.base k).toFinal (classifyingGm (CommRingCat.of k)).toFinal)))
          (sheafClass M) = 1 := by
  have h₁ := pullbackClass_slice_eq_one h g
  rw [pullbackClass_sheafClass] at h₁
  rw [prodLift_eq_slice, ← pullbackClass_toPrestackMap_comp, pullbackClass_sheafClass,
    eq_one_of_bundleMap hN hn (hM.pullback _) h₁, map_one]

/-- **A line bundle on `V × pt/𝔾ₘ`** that is trivial along a line bundle of infinite order on a
curve is trivial, for a scheme `V`. -/
theorem eq_one_of_bundleMap_scheme {V : Over (Spec (CommRingCat.of k))}
    [IsReduced (V ⊗ gmSpec (CommRingCat.of k)).left] [LocallyOfFiniteType V.hom]
    {M : (QCoh ((schemePrestack V).prod (classifyingGm (CommRingCat.of k))).toPrestack :
      SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle _ M)
    (h : pullbackClass (toPrestackMap (prodSecondMap (schemePrestack V) (bundleMap hN)))
      (sheafClass M) = 1) : sheafClass M = 1 := by
  obtain ⟨δ, hδ, h₁, h₃⟩ := exists_weights_of_bundleMap hN h
  exact h₁ (eq_one_of_rationalPoint δ hδ fun v =>
    h₃ (rationalPointMap v) (pullbackClass_point_eq_one hN hn hM h _))

/-- **A line bundle on `V × pt/𝔾ₘ × pt/𝔾ₘ`** that is trivial along a line bundle of infinite order
on a curve in the last component is trivial, for a scheme `V`. -/
theorem eq_one_of_bundleMap_timesGm {V : Over (Spec (CommRingCat.of k))}
    [IsReduced (V ⊗ gmSpec (CommRingCat.of k)).left] [LocallyOfFiniteType V.hom]
    {M : (QCoh (((schemePrestack V).prod (classifyingGm (CommRingCat.of k))).prod
      (classifyingGm (CommRingCat.of k))).toPrestack : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle _ M)
    (h : pullbackClass (toPrestackMap (prodSecondMap ((schemePrestack V).prod
      (classifyingGm (CommRingCat.of k))) (bundleMap hN))) (sheafClass M) = 1) :
    sheafClass M = 1 := by
  obtain ⟨δ, hδ, h₁, h₃⟩ := exists_weights_of_bundleMap hN h
  have h₂ := h₃ (prodAtlas (schemePrestack V) (trivialPointGm (CommRingCat.of k))) (by
    have h' := pullbackClass_prodSecondMap_eq_one h
      (prodAtlas (schemePrestack V) (trivialPointGm (CommRingCat.of k)))
    rw [pullbackClass_sheafClass] at h' ⊢
    exact eq_one_of_bundleMap_scheme hN hn (hM.pullback _) h')
  refine h₁ fun y t => ?_
  obtain ⟨y', m, ⟨φ⟩, -, hm⟩ := (unitPointGm (CommRingCat.of k)).exists_reach_prodAtlas y
  obtain ⟨χ, hχ, -⟩ := exists_prodAtlas_factor (trivialPointGm (CommRingCat.of k)) φ
  have h₄ (s) : δ y' s = 1 := by
    have e := unitsMap_eq_self (R := (schemePrestack V).p.obj (FiberProductPoint.fst y'))
      ((congrArg (schemePrestack V).p.map hχ).trans ((schemePrestack V).p.map_id _)) s
    exact (congrArg (δ y') e).symm.trans ((hδ χ s).trans ((congrArg _ (h₂ _ s)).trans (map_one _)))
  have h₅ := hδ m t
  rw [h₄] at h₅
  exact Units.map_injective hm.injective (h₅.symm.trans (map_one _).symm)

end Lines

end LanglandsSpectral.RankOne

end
