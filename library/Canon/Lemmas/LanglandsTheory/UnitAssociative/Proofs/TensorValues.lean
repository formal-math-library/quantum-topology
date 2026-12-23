import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.FieldKunnethEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback

/-!
# Values of a tensor product of sections of modules

An arrow of sections of modules along a space over the algebras that is coCartesian over the
pointed sets is so at every point.  Over a field algebra its value is then a tensor product on
homology: nothing lies above the sum of bounds on the factors, and it is acyclic if one factor is.

## Main results

* `LanglandsTheory.isCoCartesianEdge_eval`, `LanglandsTheory.eval_algebra`: the values;
* `LanglandsTheory.isHomologyTensor_eval`, `LanglandsTheory.homologyVanishes_eval`,
  `LanglandsTheory.homologyVanishes_eval_of_acyclic`: over field algebras.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}

/-- The value at a point of an arrow of sections. -/
abbrev evalEdge {s t : (sectionsOn (moduleFamilyProj k) a) _⦋0⦌} (θ : SSet.Edge s t)
    (y : K _⦋0⦌) :=
  θ.map (coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y)

variable {s t : (sectionsOn (moduleFamilyProj k) a) _⦋0⦌} (θ : SSet.Edge s t)
  (hθ : IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) θ.edge)
  (y : K _⦋0⦌)

include hθ in
/-- A coCartesian arrow of sections is coCartesian at every point. -/
theorem isCoCartesianEdge_eval : IsCoCartesianEdge (moduleFamilyProj k) (evalEdge θ y).edge := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
    (coCartesianSectionsEval_app_one y θ.edge)).mpr
      (((isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj_iff θ.edge).1 hθ y)

omit [CharZero k] in
/-- The values at a point lie over its algebra. -/
theorem eval_comp_toAlgebra :
    coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y ≫ moduleFamilyToAlgebra k =
      SSet.const (a.app _ y) := by
  rw [show moduleFamilyToAlgebra k = moduleFamilyProj k ≫ fst _ _ from (lift_fst _ _).symm,
    ← Category.assoc, coCartesianSectionsEval_comp, Category.assoc, whiskerRight_fst,
    lift_fst_assoc, SSet.const_comp]

omit [CharZero k] in
/-- It does not move the algebra of the point. -/
theorem eval_algebra : (moduleFamilyToAlgebra k).app _ (evalEdge θ y).edge =
    (DGAlgebra k).σ 0 (a.app _ y) :=
  ((NatTrans.comp_app_apply _ (moduleFamilyToAlgebra k) (op ⦋1⦌) θ.edge).symm.trans
    (congrArg (fun f : (sectionsOn (moduleFamilyProj k) a : SSet.{u + 1}) ⟶ DGAlgebra k =>
      f.app (op ⦋1⦌) θ.edge) (eval_comp_toAlgebra (a := a) y))).trans
        (SSet.const_app_one_eq_σ _ _)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- A semifree algebra is determined by its vertex. -/
theorem algebraVertex_inj {R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : algebraVertex R = algebraVertex R') : R = R' :=
  congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) h

omit [CharZero k] in
/-- The algebra of the value of sections at a point is that of the point. -/
theorem algebraVertex_tupleOf_eval (s : (sectionsOn (moduleFamilyProj k) a) _⦋0⦌)
    (hy : a.app _ y = algebraVertex R) :
    algebraVertex (tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y).app _
      s)).alg = algebraVertex R := by
  let v := (coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y).app _ s
  have h : (moduleFamilyToAlgebra k).app _ (tupleVertex (tupleOf v)) =
      algebraVertex (tupleOf v).alg := rfl
  rw [tupleVertex_tupleOf] at h
  refine h.symm.trans (Eq.trans ?_ hy)
  refine (NatTrans.comp_app_apply _ (moduleFamilyToAlgebra k) (op ⦋0⦌) s).symm.trans ?_
  refine (congrArg (fun f : (sectionsOn (moduleFamilyProj k) a : SSet.{u + 1}) ⟶ DGAlgebra k =>
      f.app (op ⦋0⦌) s) (eval_comp_toAlgebra (a := a) y)).trans ?_
  exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map f.op (a.app _ y))
    (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans
      (Functor.map_id_apply (DGAlgebra k) (op ⦋0⦌) _)

omit [CharZero k] in
/-- At level zero a module of a tuple keeps the vanishing of its homology. -/
theorem homologyVanishes_level_iff {X : SemifreeTuple k} {c : Fin X.index.card} {n : ℤ} :
    ((X.level (op ⦋0⦌)).obj c).HomologyVanishes n ↔
      (X.obj c).toDGModule.HomologyVanishes n := by
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · exact SemifreePair.mem_boundaries_toLevel_zero_iff.1
      (h (SemifreePair.mem_cycles_toLevel_zero_iff.2 hz))
  · obtain ⟨z, rfl⟩ := DGModule.toLevel_bijective_zero.2 z
    exact SemifreePair.mem_boundaries_toLevel_zero_iff.2
      (h (SemifreePair.mem_cycles_toLevel_zero_iff.1 hz))

variable (hy : a.app _ y = algebraVertex R)
  (hR : IsFieldAlgebra R)

include hθ hy hR in
/-- **Over a field algebra it is a tensor product on homology.** -/
theorem isHomologyTensor_eval (l : Fin (vertexTuple _).index.card)
    (hl : (Koszul.fibre (levelEdgeMap (evalEdge θ y)).indexHom l).Nonempty) :
    IsHomologyTensor (levelEdgeMap (evalEdge θ y)) l :=
  by
  have hA := eval_algebra θ y
  have hv := algebraVertex_tupleOf_eval y s hy
  rw [hy, ← hv] at hA
  exact isHomologyTensor_levelEdgeMap _ (isCoCartesianEdge_eval θ hθ y) hA (algebraVertex_inj hv ▸ hR.1)
    (fun m hm x hx hd => by
      have := ((algebraVertex_inj hv).symm ▸ hR : IsFieldAlgebra _).2 m hm
      exact exists_primitive_of_subsingleton hx hd) l hl

include hθ hy hR in
/-- **Nothing lies above the sum of bounds on the factors.** -/
theorem homologyVanishes_eval (l : Fin (vertexTuple _).index.card)
    (hl : (Koszul.fibre (levelEdgeMap (evalEdge θ y)).indexHom l).Nonempty)
    (b : Fin (vertexTuple _).index.card → ℤ)
    (hb : ∀ c ∈ Koszul.fibre (levelEdgeMap (evalEdge θ y)).indexHom l, ∀ i, b c < i →
      ((tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y).app _ s)).obj c
        ).toDGModule.HomologyVanishes i) {n : ℤ}
    (hn : ∑ c ∈ Koszul.fibre (levelEdgeMap (evalEdge θ y)).indexHom l, b c < n) :
    ((tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y).app _ t)).obj l
      ).toDGModule.HomologyVanishes n :=
  homologyVanishes_level_iff.1 <| (isHomologyTensor_eval θ hθ y hy hR l hl).homologyVanishes b
    (fun c hc i hi => homologyVanishes_level_iff.2 (hb c hc i hi)) hn

include hθ hy hR in
/-- **It is acyclic if one factor is.** -/
theorem homologyVanishes_eval_of_acyclic (l : Fin (vertexTuple _).index.card)
    {c : Fin (vertexTuple _).index.card}
    (hc : c ∈ Koszul.fibre (levelEdgeMap (evalEdge θ y)).indexHom l)
    (h : ∀ i, ((tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y).app _
      s)).obj c).toDGModule.HomologyVanishes i) (n : ℤ) :
    ((tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) y).app _ t)).obj l
      ).toDGModule.HomologyVanishes n :=
  homologyVanishes_level_iff.1 <|
    (isHomologyTensor_eval θ hθ y hy hR l ⟨c, hc⟩).homologyVanishes_of_acyclic hc
      (fun i => homologyVanishes_level_iff.2 (h i)) n

end LanglandsTheory

end
