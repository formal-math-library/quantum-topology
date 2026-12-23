import Canon.Lemmas.Links2.CoherentDiagram.Realization
import Canon.Published2.CoherentDiagram.SimplicialFunctor

/-!
# Homotopy coherent diagrams are simplicial functors out of the simplicial thickening

* `CoherentDiagram.simplicialFunctorEquiv`: for a finite linear order `J` the homotopy coherent
  diagrams of shape `J` in a topological category `C` are the simplicial functors from the
  simplicial thickening of `J` to the singular simplicial category of `C`.
-/

universe v u

open CategoryTheory Opposite Simplicial Published2.TopologicalThickening

namespace Published2.CoherentDiagram

variable {J : Type v} [LinearOrder J] {C : Type u} [EnrichedCategory TopCat.{v} C]

attribute [local instance] topologicalThickening

theorem toSimplicialFunctor_map_apply (F : CoherentDiagram J C) (i j : SimplicialThickening J) {n : ℕ}
    (σ : (i ⟶[SSet.{v}] j) _⦋n⦌) (x : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv (F.obj i.as ⟶[TopCat.{v}] F.obj j.as) (op ⦋n⦌)
        ((F.toSimplicialFunctor.map i j).app _ σ) x = F.map i.as j.as (Cube.ofChain σ x) :=
  rfl

variable [Finite J] (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (SingularSimplicialCategory C))

/-- The map from the cube to the space of morphisms that a simplicial functor defines. -/
noncomputable def cubeMap (i j : SimplicialThickening J) :
    TopCat.of (Cube i.as j.as) ⟶
      (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) (S.obj i) (S.obj j)) :=
  TopCat.ofHom ⟨(cubeHomeomorph i j).symm, (cubeHomeomorph i j).symm.continuous⟩ ≫
    (sSetTopAdj.homEquiv _ _).symm (S.map i j)

theorem cubeMap_ofChain (i j : SimplicialThickening J) {n : ℕ} (σ : (i ⟶[SSet.{v}] j) _⦋n⦌)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    cubeMap S i j (Cube.ofChain σ x) =
      TopCat.toSSetObjEquiv (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) (S.obj i) (S.obj j)) (op ⦋n⦌)
        ((S.map i j).app _ σ) x := by
  rw [← cubeHomeomorph_simplexMap]
  change (sSetTopAdj.homEquiv _ _).symm (S.map i j) ((cubeHomeomorph i j).symm (cubeHomeomorph i j _)) = _
  rw [Homeomorph.symm_apply_apply, ← SSet.toSSetObjEquiv_homEquiv, Equiv.apply_symm_apply]

/-- Two points of cubes lie in simplices of chains with the same coordinates. -/
theorem exists_ofChain_pair {i j k : SimplicialThickening J} (p : Cube i.as j.as) (q : Cube j.as k.as) :
    ∃ (n : ℕ) (σ : (i ⟶[SSet.{v}] j) _⦋n⦌) (τ : (j ⟶[SSet.{v}] k) _⦋n⦌) (x : stdSimplex ℝ (Fin (n + 1))),
      Cube.ofChain σ x = p ∧ Cube.ofChain τ x = q := by
  obtain ⟨m, σ, y, rfl⟩ := exists_ofChain p
  obtain ⟨m', τ, z, rfl⟩ := exists_ofChain q
  obtain ⟨n, c, x, rfl, rfl⟩ := SSet.exists_chain y z
  let f : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom (OrderHom.fst.comp c)
  let g : ⦋n⦌ ⟶ ⦋m'⦌ := SimplexCategory.mkHom (OrderHom.snd.comp c)
  exact ⟨n, (i ⟶[SSet.{v}] j).map f.op σ, (j ⟶[SSet.{v}] k).map g.op τ, x,
    Cube.ofChain_map σ ((i ⟶[SSet.{v}] j).map f.op σ) f (fun _ => rfl) x,
    Cube.ofChain_map τ ((j ⟶[SSet.{v}] k).map g.op τ) g (fun _ => rfl) x⟩

/-- The homotopy coherent diagram of a simplicial functor. -/
noncomputable def ofSimplicialFunctor : CoherentDiagram J C :=
  { obj j := S.obj ⟨j⟩
    map i j := cubeMap S ⟨i⟩ ⟨j⟩
    map_id i := by
      ext y
      have h := congrArg (fun g => TopCat.toSSetObjEquiv
        (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) (S.obj ⟨i⟩) (S.obj ⟨i⟩)) (op ⦋0⦌)
          (g.app (op ⦋0⦌) PUnit.unit) default) (S.map_id ⟨i⟩)
      refine (congrArg (cubeMap S ⟨i⟩ ⟨i⟩) (Cube.eq_id (Cube.ofChain
        ((eId SSet.{v} (SimplicialThickening.mk i)).app (op ⦋0⦌) PUnit.unit) default)).symm).trans ?_
      exact (cubeMap_ofChain S ⟨i⟩ ⟨i⟩ _ _).trans h
    map_comp i j k := by
      ext p
      obtain ⟨n, σ, τ, x, hp, hq⟩ := exists_ofChain_pair (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) p.1 p.2
      have h := congrArg (fun g => TopCat.toSSetObjEquiv
        (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) (S.obj ⟨i⟩) (S.obj ⟨k⟩)) (op ⦋n⦌)
          (g.app (op ⦋n⦌) (σ, τ)) x) (S.map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩)
      have hp' : p = (Cube.ofChain σ x, Cube.ofChain τ x) := Prod.ext hp.symm hq.symm
      subst hp'
      refine (congrArg (cubeMap S ⟨i⟩ ⟨k⟩) (Cube.ofChain_comp σ τ
        ((eComp SSet.{v} (SimplicialThickening.mk i) ⟨j⟩ ⟨k⟩).app (op ⦋n⦌) (σ, τ))
          (fun _ => rfl) x).symm).trans ?_
      refine (cubeMap_ofChain S ⟨i⟩ ⟨k⟩ _ _).trans (h.trans ?_)
      refine (singular_eComp_apply (C := C) _ _ _ (op ⦋n⦌) ((S.map ⟨i⟩ ⟨j⟩).app _ σ)
        ((S.map ⟨j⟩ ⟨k⟩).app _ τ) x).trans ?_
      exact congrArg (eComp TopCat.{v} (C := C) (S.obj ⟨i⟩) (S.obj ⟨j⟩) (S.obj ⟨k⟩))
        (Prod.ext (cubeMap_ofChain S ⟨i⟩ ⟨j⟩ σ x).symm (cubeMap_ofChain S ⟨j⟩ ⟨k⟩ τ x).symm) }

variable (J C) in
/-- For a finite linear order `J` the homotopy coherent diagrams of shape `J` in `C` are the
simplicial functors from the simplicial thickening of `J` to the singular simplicial category of
`C`. -/
noncomputable def simplicialFunctorEquiv : CoherentDiagram J C ≃
    EnrichedFunctor SSet.{v} (SimplicialThickening J) (SingularSimplicialCategory C) where
  toFun := toSimplicialFunctor
  invFun := ofSimplicialFunctor
  left_inv F := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    ext p
    obtain ⟨n, σ, x, rfl⟩ := exists_ofChain (i := i) (j := j) p
    exact cubeMap_ofChain (toSimplicialFunctor F) ⟨i⟩ ⟨j⟩ σ x
  right_inv S := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    ext n σ
    exact (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun x => cubeMap_ofChain S i j σ x)

end Published2.CoherentDiagram
