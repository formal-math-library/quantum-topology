import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# Comparison maps of duals

An isomorphism out of the inverse image of a module gives a map out of the inverse image of its
dual, and such maps along composable morphisms compose if the isomorphisms do.

## Main results

* `FurtherNotions.DualComparison.eq_dualPullback_dualMap`.
* `FurtherNotions.DualComparison.map_dualPullback_dualMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace FurtherNotions.DualComparison

variable {X Y Z : Scheme.{u}}

/-- The value of a functional on a module at a section over the same open. -/
private abbrev eval {M : X.Modules} {U : X.Opens} (φ : Γ(dual M, U)) (m : Γ(M, U)) : Γ(X, U) :=
  (show functionals M U from φ).1 ⟨U, le_rfl⟩ m

/-- The map of duals given by an isomorphism out of an inverse image is the one that respects
evaluation. -/
theorem eq_dualPullback_dualMap (g : X ⟶ Y) {L : Y.Modules} {L' : X.Modules}
    (u : (pullback g).obj L ⟶ L') [IsIso u] (v : (pullback g).obj (dual L) ⟶ dual L')
    (h : ∀ (U : Y.Opens) (φ : Γ(dual L, U)) (m : Γ(L, U)),
      g.app U (eval φ m) =
        eval (v.app (g ⁻¹ᵁ U) (pullbackSec g _ U φ)) (u.app (g ⁻¹ᵁ U) (pullbackSec g _ U m))) :
    v = dualPullback g L ≫ dualMap (inv u) := by
  have key := map_comp_dualPullback g
    (((pullbackPushforwardAdjunction g).homEquiv _ _) u)
    (((pullbackPushforwardAdjunction g).homEquiv _ _) v) (𝟙 (dual L)) (𝟙 (dual L')) fun U φ m => by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      exact h U φ m
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at key
  rw [key, Category.assoc]
  have e : dualMap u ≫ dualMap (inv u) = 𝟙 (dual L') :=
    (show dualMap u ≫ dualMap (inv u) = dualMap (inv u ≫ u) from rfl).trans
      (by rw [IsIso.inv_hom_id]; rfl)
  rw [e, Category.comp_id]

/-- The map of duals respects evaluation. -/
theorem eval_dualPullback_dualMap (g : X ⟶ Y) {L : Y.Modules} {L' : X.Modules}
    (u : (pullback g).obj L ⟶ L') [IsIso u] {U : Y.Opens} (φ : Γ(dual L, U)) (m : Γ(L, U)) :
    eval ((dualPullback g L ≫ dualMap (inv u)).app (g ⁻¹ᵁ U) (pullbackSec g _ U φ))
      (u.app (g ⁻¹ᵁ U) (pullbackSec g _ U m)) = g.app U (eval φ m) :=
  (congrArg (eval ((dualPullback g L).app (g ⁻¹ᵁ U) (pullbackSec g _ U φ)))
    congr(($(IsIso.hom_inv_id u)).app (g ⁻¹ᵁ U) (pullbackSec g _ U m))).trans
      (dualPullback_pullbackSec_apply g m φ)

/-- The maps of duals given by isomorphisms out of inverse images compose if these do. -/
theorem map_dualPullback_dualMap {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
    {L : Z.Modules} {L' : Y.Modules} {L'' : X.Modules} {b : (pullback g₂).obj L ⟶ L'}
    {a : (pullback g₁).obj L' ⟶ L''} {c : (pullback g₃).obj L ⟶ L''} [IsIso a] [IsIso b] [IsIso c]
    (h : (pullback g₁).map b ≫ a =
      (pullbackComp g₁ g₂).hom.app L ≫ (pullbackCongr e).hom.app L ≫ c) :
    (pullback g₁).map (dualPullback g₂ L ≫ dualMap (inv b)) ≫
        dualPullback g₁ L' ≫ dualMap (inv a) =
      (pullbackComp g₁ g₂).hom.app (dual L) ≫ (pullbackCongr e).hom.app (dual L) ≫
        dualPullback g₃ L ≫ dualMap (inv c) := by
  subst e
  have hc (M : Z.Modules) : (pullbackCongr (rfl : g₁ ≫ g₂ = g₁ ≫ g₂)).hom.app M = 𝟙 _ := by
    simp [pullbackCongr]
  rw [hc, Category.id_comp] at h ⊢
  refine (Iso.inv_comp_eq ((pullbackComp g₁ g₂).app (dual L))).1
    (eq_dualPullback_dualMap _ c _ fun U φ m => ?_)
  have hφ : ((pullbackComp g₁ g₂).app (dual L)).inv.app ((g₁ ≫ g₂) ⁻¹ᵁ U)
      (pullbackSec (g₁ ≫ g₂) (dual L) U φ) =
        pullbackSec g₁ _ (g₂ ⁻¹ᵁ U) (pullbackSec g₂ _ U φ) :=
    (congrArg (((pullbackComp g₁ g₂).app (dual L)).inv.app ((g₁ ≫ g₂) ⁻¹ᵁ U))
      (pullbackComp_pullbackSec g₁ g₂ (dual L) φ)).symm.trans
        congr(($(((pullbackComp g₁ g₂).app (dual L)).hom_inv_id)).app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U))
          (pullbackSec g₁ _ (g₂ ⁻¹ᵁ U) (pullbackSec g₂ _ U φ)))
  have hm : c.app ((g₁ ≫ g₂) ⁻¹ᵁ U) (pullbackSec (g₁ ≫ g₂) L U m) =
      a.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) (pullbackSec g₁ _ (g₂ ⁻¹ᵁ U)
        (b.app (g₂ ⁻¹ᵁ U) (pullbackSec g₂ _ U m))) :=
    (congrArg (c.app ((g₁ ≫ g₂) ⁻¹ᵁ U)) (pullbackComp_pullbackSec g₁ g₂ L m)).symm.trans
      ((congr(($h).app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) (pullbackSec g₁ _ (g₂ ⁻¹ᵁ U)
        (pullbackSec g₂ _ U m)))).symm.trans (pullback_map_comp_pullbackSec g₁ b a _))
  have hv := pullback_map_comp_pullbackSec g₁ (dualPullback g₂ L ≫ dualMap (inv b))
    (dualPullback g₁ L' ≫ dualMap (inv a)) (pullbackSec g₂ _ U φ)
  refine Eq.trans ?_ (congrArg₂ eval (((congrArg (((pullback g₁).map
    (dualPullback g₂ L ≫ dualMap (inv b)) ≫ dualPullback g₁ L' ≫ dualMap (inv a)).app _)
      hφ).trans hv).symm) hm.symm)
  refine Eq.trans ?_ (eval_dualPullback_dualMap g₁ a (U := g₂ ⁻¹ᵁ U) _ _).symm
  exact congrArg (g₁.app (g₂ ⁻¹ᵁ U)) (eval_dualPullback_dualMap g₂ b φ m).symm

end FurtherNotions.DualComparison
