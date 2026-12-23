/-
A homotopy fixed point of a topological group that acts on a real vector space by translations.
-/
import Canon.HigherCat.Equivariant
import Canon.HigherCat.SingularAction
import Canon.HigherCat.SingularGroup
import Canon.Lemmas.HigherCat.Equivariant

/-!
# A homotopy fixed point for an action by translations

Let a topological group `G` act on a real topological vector space `V` by translations. The
singular simplices of `V` then have a homotopy fixed point of the simplicial group of `G` with
any given underlying point `v`: the universal space has as simplices the families
`(g_0, …, g_q)` of singular simplices of `G`, and the family goes to the singular simplex
`t ↦ ∑ i, t_i • (g_i t • v)` of `V`, the combination of the translates of `v` with the
coordinates of the point `t` of the extended simplex as weights. These sum to one, which makes
the map equivariant.

* `HigherCat.extSing.barycentricMap v`: this map of simplicial sets, for any continuous action.
* `HigherCat.extSing.translationFixedPoint τ hτ v`: the homotopy fixed point, for an action by
  the translations `g • w = τ g + w`.

That all homotopy fixed points of such an action lie in one path component is
`HigherCat.extSing.π₀_mk_eq_of_translation` in `Canon.Lemmas.HigherCat.AffineFixedPoint`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]

/-- The singular simplex `t ↦ ∑ i, t_i • (g_i t • v)` of `V` attached to a family `g` of
singular simplices of `G` indexed by the vertices of the simplex. -/
def extSing.barycentricSimplex (v : V) {n : SimplexCategoryᵒᵖ}
    (g : Fin (n.unop.len + 1) → C(HigherBord.ExtSimplex n.unop.len, G)) :
    C(HigherBord.ExtSimplex n.unop.len, V) :=
  ⟨fun t => ∑ i, t.1 i • (g i t • v),
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul
        ((g i).continuous.smul continuous_const)⟩

/-- The map of simplicial sets from the universal space of the simplicial group of `G` to the
singular simplices of `V` that sends a family `(g_0, …, g_q)` of singular simplices of `G` to
the singular simplex `t ↦ ∑ i, t_i • (g_i t • v)`. -/
def extSing.barycentricMap (v : V) :
    universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop V where
  app n := ↾fun g => extSing.barycentricSimplex v g
  naturality n m θ := by
    ext g
    refine ContinuousMap.ext fun s => ?_
    change ∑ j, s.1 j • (_ • v) =
      ∑ i, (HigherBord.ExtSimplex.map θ.unop.toOrderHom s).1 i • (_ • v)
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ =>
      (congrArg (· • _) (HigherBord.ExtSimplex.pushforward_apply _ _ i).symm))
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (Finset.sum_smul ..).symm)
    refine ((Finset.sum_fiberwise Finset.univ (fun j => θ.unop.toOrderHom j) _).symm).trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_)
    have hji := (Finset.mem_filter.1 hj).2
    subst hji
    rfl

/-- For an action of `G` on `V` by translations the barycentric map is equivariant: the
coordinates of a point of the extended simplex sum to one. -/
theorem extSing.isModHom_barycentricMap (τ : G → V) (hτ : ∀ (g : G) (w : V), g • w = τ g + w)
    (v : V) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (extSing.barycentricMap (G := G) v) := by
  rw [isModHom_iff_smulApp]
  intro c g x
  refine ContinuousMap.ext fun t => ?_
  let g' : C(HigherBord.ExtSimplex c.unop.len, G) := g
  let x' : Fin (c.unop.len + 1) → C(HigherBord.ExtSimplex c.unop.len, G) := x
  have h1 : ∀ i : Fin (c.unop.len + 1), t.1 i • ((g' t * x' i t) • v) =
      t.1 i • τ (g' t) + t.1 i • (x' i t • v) := fun i => by
    rw [mul_smul, hτ, smul_add]
  change ∑ i, t.1 i • ((g' t * x' i t) • v) = g' t • ∑ i, t.1 i • (x' i t • v)
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_smul, t.2,
    one_smul, hτ]

/-- A homotopy fixed point of a group acting by translations on a real vector space: the
equivariant map from the universal space that sends a family `(g_0, …, g_q)` of singular
simplices of `G` to the singular simplex `t ↦ ∑ i, t_i • (g_i t • v)`. -/
def extSing.translationFixedPoint (τ : G → V) (hτ : ∀ (g : G) (w : V), g • w = τ g + w)
    (v : V) :
    (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop V)) _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (extSing.barycentricMap v),
    (ofNatTrans_mem_equivariantHom_iff _ _ _ _ _).2 (extSing.isModHom_barycentricMap τ hτ v)⟩

/-- The point underlying the homotopy fixed point of an action by translations is `v`. -/
theorem extSing.forget_translationFixedPoint (τ : G → V)
    (hτ : ∀ (g : G) (w : V), g • w = τ g + w) (v : V) :
    (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (extSing.translationFixedPoint τ hτ v) =
      ContinuousMap.const _ v := by
  rw [homotopyFixedPoints.forget_app_apply]
  refine ContinuousMap.ext fun t => ?_
  change ∑ i, t.1 i • ((1 : G) • v) = v
  rw [one_smul, ← Finset.sum_smul, t.2, one_smul]

end HigherCat
