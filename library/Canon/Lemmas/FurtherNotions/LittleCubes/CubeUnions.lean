import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FurtherTheory.CubeNerve.Edges
import Canon.Lemmas.FurtherTheory.CubeNerve.SingleCubes
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeCategory

/-!
# The little cubes inside their symmetric monoidal envelope

The symmetric monoidal envelope of the little `n`-cubes consists of families of unions of cubes, and
the little cubes are the families of single cubes (Lurie, *Higher Algebra*, Proposition 5.1.0.3 and
Remark 5.1.0.5).  The operadic nerve of the cube lies in that of unions of cubes in the same way.

## Main definitions and results

* `FurtherNotions.SingleCube.littleToUnions n`: the little cubes inside their envelope.
* `FurtherNotions.SingleCube.nerveToUnions n`: the operadic nerve of the cube inside that of unions of
  cubes.
* `FurtherNotions.SingleCube.nerveToUnions_app_comp_ofLittle`: the two inclusions agree.
-/

open CategoryTheory Simplicial InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherNotions.SingleCube

variable {n : ℕ}

/-- The map of a union of one cube that a rectilinear embedding of the cube gives is injective. -/
theorem injective_rectMap (c : RectEmb n) : Function.Injective
    (rectMap (fun _ : Fin 1 => (0 : Fin 1)) fun _ => (rectHomeomorph n).symm c) :=
  fun _ _ h => Prod.ext (Subsingleton.elim _ _) (RectMap.apply_injective _ (congrArg Prod.snd h))

/-- The cube as a union of cubes, with one member. -/
def toUnions (n : ℕ) : SingleCube n ⥤ CubeObj n where
  obj _ := ⟨1⟩
  map c := ofCubeMaps (fun _ => 0) (fun _ => (rectHomeomorph n).symm c) (injective_rectMap c)
  map_id _ := FurtherTheory.CubeEdges.hom_ext fun p =>
    Prod.ext (Subsingleton.elim _ _) (RectMap.apply_one p.2)
  map_comp c c' := FurtherTheory.CubeEdges.hom_ext fun p => Prod.ext rfl
    (RectMap.apply_comp ((rectHomeomorph n).symm c') ((rectHomeomorph n).symm c) p.2)

/-- The functor from the cube to unions of cubes keeps embeddings injective and disjoint images
disjoint. -/
theorem keepsDisjoint_toUnions :
    ChainFactorization.KeepsDisjoint (points n) (CubeObj.points n) (toUnions n) := by
  refine ⟨fun c _ => ((toUnions n).map c).1.injective_map, fun c c' h => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 h ⟨⟨p.2.1, (mem_cube_iff_mem_openCube _).1 p.2.2⟩, rfl⟩
    ⟨⟨q.2.1, (mem_cube_iff_mem_openCube _).1 q.2.2⟩,
      Subtype.ext (congrArg (fun r : Fin 1 × Cube n => r.2.1) hq)⟩

/-- The map of unions of cubes depends continuously on the rectilinear embedding of the cube. -/
theorem continuous_toUnions_map (a b : SingleCube n) :
    Continuous fun c : a ⟶ b => (toUnions n).map c :=
  continuous_ofCubeMaps _ _ (fun _ => continuous_const)
    (fun _ => (rectHomeomorph n).symm.continuous) injective_rectMap

/-- The operadic nerve of the cube inside the operadic nerve of unions of cubes. -/
def nerveToUnions (n : ℕ) : OperadicNerve (points n) (continuous_comp (n := n)) ⟶
    OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n)) :=
  ChainFactorization.operadicNerveMap keepsDisjoint_toUnions continuous_toUnions_map

/-- A morphism of families of copies of the cube, seen among the unions of cubes, is the same
morphism of little cubes. -/
theorem toLittle_familyFunctor_map {m l : ℕ} (F : copies n m ⟶ copies n l) :
    FurtherTheory.SingleCubes.toLittle
      ((ChainFactorization.familyFunctor (hC' := CubeObj.continuous_comp)
        (keepsDisjoint_toUnions (n := n))).map F) = (homIso _ _).hom F := by
  refine Subtype.ext (funext fun i => ?_)
  refine (CubeObj.forget_apply (X := FurtherTheory.SingleCubes.obj n m)
    (Y := FurtherTheory.SingleCubes.obj n l) (FurtherTheory.SingleCubes.numbering n m)
    (FurtherTheory.SingleCubes.numbering n l) _ ⟨i, (0 : Fin 1)⟩).trans ?_
  change CubeObj.forgetSlot _ _ (ChainFactorization.componentMap (toUnions n) (F.1 i)) = F.1 i
  rcases F.1 i with u | ⟨j, c⟩
  · rfl
  · have hc : cubeMap ((toUnions n).map c) (0 : Fin 1) = (rectHomeomorph n).symm c :=
      cubeMap_eq fun _ => rfl
    exact congrArg Sum.inr (congrArg (Sigma.mk j)
      ((congrArg (rectHomeomorph n) hc).trans ((rectHomeomorph n).apply_symm_apply c)))

/-- The little cubes inside their symmetric monoidal envelope: `⟨m⟩` is the family of `m` single
cubes. -/
def littleToUnions (n : ℕ) : LittleCubesOperad.lift.{1} n ⟶ (cubeFamilies n : SSet) :=
  FurtherTheory.SingleCubes.nerveMap n ≫ (CubeObj.nerveIso n).hom ≫ RectFam.nerveIso.hom

/-- On the operadic nerve of unions of cubes, the two inclusions agree. -/
theorem nerveToUnions_app_comp_ofLittle {d : SimplexCategoryᵒᵖ}
    (S : (LittleCubesOperad.lift.{1} n).obj d) :
    (nerveToUnions n).app d (EnrichedFunctor.comp SSet S.down (ofLittle n)) =
      (FurtherTheory.SingleCubes.nerveMap n).app d S := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (S.down.map i j ≫ ·) ?_)
  refine (Functor.map_comp _ _ _).symm.trans (congrArg TopCat.toSSet.map ?_)
  ext f
  refine (FurtherTheory.SingleCubes.homeomorph n _ _).injective ?_
  exact (toLittle_familyFunctor_map _).trans (Equiv.apply_symm_apply _ f).symm

end FurtherNotions.SingleCube
