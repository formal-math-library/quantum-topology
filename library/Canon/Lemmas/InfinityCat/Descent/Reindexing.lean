import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Maps out of a reindexed simplicial set

For an endofunctor `Q` of the simplex category, as the reversal or the edgewise doubling, a map
from `X ∘ Q ⊗ Z` is the same as a family of maps from `Δ[n] ∘ Q ⊗ Z`, one for every simplex of
`X`, compatible with the simplicial operators.

## Main definitions and results

* `SSet.reindexing Q`, `SSet.reindexing.desc`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

/-- The functor `X ↦ X ∘ Q` on simplicial sets. -/
abbrev reindexing (Q : SimplexCategory ⥤ SimplexCategory) : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj Q.op

namespace reindexing

variable {Q : SimplexCategory ⥤ SimplexCategory} {T Z X : SSet.{u}}

/-- The tautological simplex of the reindexed standard simplex. -/
def taut (Q : SimplexCategory ⥤ SimplexCategory) (d : SimplexCategory) :
    ((reindexing Q).obj (stdSimplex.{u}.obj (Q.obj d))).obj (op d) :=
  stdSimplex.objEquiv.symm (𝟙 (Q.obj d))

theorem map_taut {d e : SimplexCategory} (θ : e ⟶ d) :
    ((reindexing Q).obj (stdSimplex.{u}.obj (Q.obj d))).map θ.op (taut Q d) =
      ((reindexing Q).map (stdSimplex.{u}.map (Q.map θ))).app _ (taut Q e) := by
  refine stdSimplex.objEquiv.injective ?_
  change Q.map θ ≫ 𝟙 (Q.obj d) = 𝟙 (Q.obj e) ≫ Q.map θ
  rw [Category.comp_id, Category.id_comp]

variable (F : ∀ ⦃d : SimplexCategory⦄, T.obj (op d) →
    ((reindexing Q).obj (stdSimplex.{u}.obj d) ⊗ Z ⟶ X))

/-- The map of a compatible family. -/
def desc (hF : ∀ ⦃d e : SimplexCategory⦄ (θ : e ⟶ d) (x : T.obj (op d)),
      F (T.map θ.op x) = (reindexing Q).map (stdSimplex.map θ) ▷ Z ≫ F x) :
    (reindexing Q).obj T ⊗ Z ⟶ X where
  app d := ↾fun xz => (F (d := Q.obj d.unop) xz.1).app d (taut Q d.unop, xz.2)
  naturality {d e} θ := by
    ext ⟨x, z⟩
    change (F (T.map (Q.map θ.unop).op x)).app e (taut Q e.unop, Z.map θ z) =
      X.map θ ((F (d := Q.obj d.unop) x).app d (taut Q d.unop, z))
    rw [hF]
    let tz : ((reindexing Q).obj (stdSimplex.{u}.obj (Q.obj d.unop)) ⊗ Z).obj d :=
      (taut Q d.unop, z)
    refine Eq.trans ?_ (NatTrans.naturality_apply (F (d := Q.obj d.unop) x) θ tz)
    refine congrArg ((F (d := Q.obj d.unop) x).app e) (Prod.ext ?_ rfl)
    exact (map_taut θ.unop).symm

variable (hF : ∀ ⦃d e : SimplexCategory⦄ (θ : e ⟶ d) (x : T.obj (op d)),
  F (T.map θ.op x) = (reindexing Q).map (stdSimplex.map θ) ▷ Z ≫ F x)

/-- The map of a family restricts to it at every simplex. -/
theorem map_yoneda_desc {n : ℕ} (x : T _⦋n⦌) :
    (reindexing Q).map (yonedaEquiv.symm x) ▷ Z ≫ desc F hF = F x := by
  ext ⟨d⟩ ⟨w, z⟩
  change (F (d := Q.obj d) ((yonedaEquiv.symm x).app _ w)).app _ (taut Q d, z) = (F x).app _ (w, z)
  have hw : (yonedaEquiv.symm x).app _ w = T.map (stdSimplex.objEquiv w).op x := by
    conv_lhs => rw [← stdSimplex.objEquiv.symm_apply_apply w]
    exact yonedaEquiv_symm_app_objEquiv_symm x _
  refine (congrArg (fun y => (F y).app (op d) (taut Q d, z)) hw).trans ?_
  rw [hF]
  refine congrArg ((F x).app _) (Prod.ext ?_ rfl)
  refine stdSimplex.objEquiv.injective ?_
  exact Category.id_comp (stdSimplex.objEquiv w)

/-- Maps out of a reindexed simplicial set agree if they agree at every simplex. -/
theorem hom_ext {f g : (reindexing Q).obj T ⊗ Z ⟶ X}
    (h : ∀ (n : ℕ) (x : T _⦋n⦌),
      (reindexing Q).map (yonedaEquiv.symm x) ▷ Z ≫ f =
        (reindexing Q).map (yonedaEquiv.symm x) ▷ Z ≫ g) : f = g := by
  ext ⟨d⟩ ⟨x, z⟩
  let x' : T _⦋(Q.obj d).len⦌ := x
  let e₀ : (Δ[(Q.obj d).len] : SSet.{u}).obj (op (Q.obj d)) :=
    stdSimplex.objEquiv.symm (𝟙 ⦋(Q.obj d).len⦌)
  have hx : (yonedaEquiv.symm x').app (op (Q.obj d)) e₀ = x := by
    refine (yonedaEquiv_symm_app_objEquiv_symm x' (𝟙 _)).trans ?_
    exact Functor.map_id_apply T _ x
  let w : ((reindexing Q).obj (Δ[(Q.obj d).len] : SSet.{u}) ⊗ Z).obj (op d) := (e₀, z)
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (h (Q.obj d).len x') (op d)) w
  change f.app _ ((yonedaEquiv.symm x').app (op (Q.obj d)) e₀, z) =
    g.app _ ((yonedaEquiv.symm x').app (op (Q.obj d)) e₀, z) at this
  rwa [hx] at this

end reindexing

end SSet
