import Canon.HigherCat.EquivariantContinuousMaps
import Mathlib.Topology.CompactOpen

/-!
# Values of the simplicial set of continuous equivariant maps

* For a locally compact source it is the singular complex, on extended simplices, of the space
  of continuous equivariant maps with the compact-open topology.
* Passing to singular complexes is injective in every dimension.
* Out of the group itself both simplicial sets are the singular complex of the target: the
  continuous equivariant maps by evaluation at `1`, and passing to singular complexes is bijective
  in every dimension.

## Main results

* `HigherCat.equivariantContinuousMaps.nonempty_iso_singular`
* `HigherCat.equivariantContinuousMaps.toEquivariantHom_app_injective`
* `HigherCat.equivariantContinuousMaps.nonempty_iso_singular_self`
* `HigherCat.equivariantContinuousMaps.toEquivariantHom_app_bijective_self`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord

namespace HigherCat

/-- For a locally compact source the continuous equivariant maps form the singular complex of
the space of continuous equivariant maps with the compact-open topology. -/
theorem equivariantContinuousMaps.nonempty_iso_singular (G : Type u) [Group G] (P Y : Type u)
    [TopologicalSpace P] [LocallyCompactSpace P] [TopologicalSpace Y] [MulAction G P]
    [MulAction G Y] :
    Nonempty (equivariantContinuousMaps G P Y ≅ ContinuousMap.yonedaPresheaf extSimplexTop
      {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p}) := by
  refine ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun f => ((⟨fun s => ⟨(f.1.comp ContinuousMap.prodSwap).curry s,
          fun g p => f.2 g p s⟩,
              ((f.1.comp ContinuousMap.prodSwap).curry.continuous).subtype_mk _⟩ :
        C(ExtSimplex n.unop.len, {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p})))
      invFun := fun (u : C(ExtSimplex n.unop.len,
          {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p})) =>
        ⟨(ContinuousMap.uncurry ⟨fun s => (u s).1,
          continuous_subtype_val.comp u.continuous⟩).comp ContinuousMap.prodSwap,
          fun g p s => (u s).2 g p⟩
      left_inv := fun f => Subtype.ext (ContinuousMap.ext fun x => rfl)
      right_inv := fun u => ContinuousMap.ext fun s =>
          Subtype.ext (ContinuousMap.ext fun p => rfl) })
    fun θ => ?_⟩
  exact ConcreteCategory.hom_ext _ _ fun f => rfl

section Hom

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Passing to singular complexes is injective in every dimension: a family is recovered from
its values on the constant simplices. -/
theorem equivariantContinuousMaps.toEquivariantHom_app_injective (P Y : Type u)
    [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [MulAction G Y]
    [ContinuousSMul G P] [ContinuousSMul G Y] (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((equivariantContinuousMaps.toEquivariantHom G P Y).app n) := by
  intro f f' h
  refine Subtype.ext (ContinuousMap.ext fun ⟨p, s⟩ => ?_)
  have e := congrArg (fun a => (show C(ExtSimplex n.unop.len, Y) from
    a.1.app n (𝟙 n) (ContinuousMap.const (ExtSimplex n.unop.len) p)) s) h
  change f.1 (p, extSimplexMap (𝟙 n.unop) s) = f'.1 (p, extSimplexMap (𝟙 n.unop) s) at e
  rwa [extSimplexMap_id] at e

omit [IsTopologicalGroup G] in
/-- The continuous equivariant maps out of the group are the singular complex of the target, by
evaluation at `1`. -/
theorem equivariantContinuousMaps.nonempty_iso_singular_self (Y : Type u) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] :
    Nonempty (equivariantContinuousMaps G G Y ≅
      ContinuousMap.yonedaPresheaf extSimplexTop Y) := by
  refine ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun f => (f.1.comp ((ContinuousMap.const _ (1 : G)).prodMk (ContinuousMap.id _)) :
        C(ExtSimplex n.unop.len, Y))
      invFun := fun (y : C(ExtSimplex n.unop.len, Y)) =>
        ⟨⟨fun x => x.1 • y x.2, continuous_fst.smul (y.continuous.comp continuous_snd)⟩,
          fun g p s => (mul_smul g p (y s))⟩
      left_inv := fun f => Subtype.ext (ContinuousMap.ext fun x => by
        show x.1 • f.1 (1, x.2) = f.1 x
        rw [← f.2 x.1 1 x.2, smul_eq_mul, mul_one])
      right_inv := fun (y : C(ExtSimplex n.unop.len, Y)) => ContinuousMap.ext fun s =>
          one_smul G (y s) }) fun θ => ?_⟩
  exact ConcreteCategory.hom_ext _ _ fun f => rfl

/-- Out of the group itself passing to singular complexes is bijective in every dimension: an
equivariant map of singular complexes is determined by its value at the constant simplex at
`1`, and every singular simplex of the target occurs. -/
theorem equivariantContinuousMaps.toEquivariantHom_app_bijective_self (Y : Type u)
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((equivariantContinuousMaps.toEquivariantHom G G Y).app n) := by
  refine ⟨equivariantContinuousMaps.toEquivariantHom_app_injective G G Y n, fun a => ?_⟩
  let y : C(ExtSimplex n.unop.len, Y) :=
    a.1.app n (𝟙 n) (ContinuousMap.const (ExtSimplex n.unop.len) (1 : G))
  refine ⟨⟨⟨fun x => x.1 • y x.2, continuous_fst.smul (y.continuous.comp continuous_snd)⟩,
    fun g p s => mul_smul g p (y s)⟩, Subtype.ext (Functor.HomObj.ext (funext fun c =>
      funext fun b => ?_))⟩
  refine ConcreteCategory.hom_ext _ _ fun (σ : C(ExtSimplex c.unop.len, G)) =>
    ContinuousMap.ext fun (s : ExtSimplex c.unop.len) => ?_
  have hσ : σ = (show C(ExtSimplex c.unop.len, G) from
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop G) (n := c) σ
          (ContinuousMap.const (ExtSimplex c.unop.len) (1 : G))) :=
    ContinuousMap.ext fun s => (mul_one (σ s)).symm
  have hn := congrArg (fun f => f (ContinuousMap.const (ExtSimplex n.unop.len) (1 : G)))
    (congrArg ConcreteCategory.hom (a.1.naturality b (𝟙 n)))
  have hn' : (show C(ExtSimplex c.unop.len, Y) from
      a.1.app c (𝟙 n ≫ b) (ContinuousMap.const (ExtSimplex c.unop.len) (1 : G))) =
        y.comp (extSimplexMap b.unop) := hn
  rw [Category.id_comp] at hn'
  have he := a.2 c b σ (ContinuousMap.const (ExtSimplex c.unop.len) (1 : G))
  change σ s • y (extSimplexMap b.unop s) = _
  conv_rhs => rw [hσ]
  refine Eq.trans ?_ (congrArg (fun z : C(ExtSimplex c.unop.len, Y) => z s) he).symm
  show σ s • y (extSimplexMap b.unop s) = σ s • _
  refine congrArg (σ s • ·) ?_
  exact (congrArg (fun z : C(ExtSimplex c.unop.len, Y) => z s) hn').symm

end Hom

end HigherCat
