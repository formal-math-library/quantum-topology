import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.FurtherNotions.FormalSums.Families
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Spaces

/-!
# Formal sums are a symmetric monoidal functor

The formal sums of the simplices of a disjoint union are the product of those of its parts.  So they
are a symmetric monoidal functor from spaces under disjoint union to infinity-categories under
product.

## Main definitions and results

* `FurtherNotions.FormalSums.ofSpaces`: the functor.
* `FurtherNotions.FormalSums.isSymMonFunctor_ofSpaces`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

namespace FurtherNotions.FormalSums

open CoherentNerve InfinityCat

/-- The functor from families of spaces to families of infinity-categories. -/
def ofSpaces : objectFamNerve Kan.{0} ⟶ CatInftyTimes.{0} :=
  mapOfEnriched ofFamilies

/-- The functor lies over pointed finite sets. -/
theorem ofSpaces_proj : ofSpaces ≫ CatInftyTimes.proj = objectFamNerve.proj _ := by
  ext d S
  change up _ ⋙ orderFunctor _ (S.comp SSet ofFamilies) = up _ ⋙ orderFunctor _ S
  congr 1

/-- Formal sums on a disjoint union are families of formal sums on its parts. -/
theorem bijective_sum_mapDomain {ι B : Type} [Fintype ι] {A : ι → Type} (f : ∀ i, A i → B)
    (hf : Function.Bijective fun x : Σ i, A i => f x.1 x.2) :
    Function.Bijective fun x : ∀ i, A i →₀ ℤ => ∑ i, Finsupp.mapDomain (f i) (x i) := by
  refine (Function.Bijective.of_comp_iff _ Finsupp.sigmaFinsuppEquivPiFinsupp.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun w => ?_)).mpr
    ⟨Finsupp.mapDomain_injective hf.1, Finsupp.mapDomain_surjective hf.2⟩
  refine Eq.trans ?_ (Finsupp.sigma_sum w _).symm
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  have h := not_ne_iff.1 (mt (Finsupp.mem_splitSupport_iff_nonzero w i).2 hi)
  exact (congrArg _ h).trans Finsupp.mapDomain_zero

variable {X Y : ObjectFam Kan.{0}}

/-- The morphism of families of formal sums that a morphism of families of spaces gives. -/
theorem underlying_ofFamilies_map (e : X ⟶ Y) :
    (underlying ofFamilies).map e = sumsMap (d := op ⦋0⦌) e := by
  refine (underlying_map ofFamilies e).trans ((Equiv.symm_apply_eq _).2 ?_)
  exact (congrArg (fun f => sumsMap (X := X) (Y := Y) (d := op ⦋0⦌) f)
    (ObjectFam.homEquiv'_eq e)).trans ((SSet.unitHomEquiv _).apply_symm_apply _).symm

/-- A morphism of families of spaces that exhibits the members of its target as disjoint unions
gives a strictly coCartesian morphism of families of formal sums. -/
theorem isStrictlyCoCartesian_map (e : X ⟶ Y)
    (he : ∀ j c (φ : op ⦋0⦌ ⟶ c), Function.Bijective
      fun x : Σ i : {i // ObjectFam.index (d := op ⦋0⦌) e i = some j}, (X.mem i.1).obj.obj c =>
        (mapTo _ x.1.2).app c φ x.2) :
    IsStrictlyCoCartesian CatFamily.indexFunctor ((underlying ofFamilies).map e) := by
  let f (j : Fin Y.card) := (homEquiv' ((sumsFam X).inputs (ObjectFam.index (d := op ⦋0⦌) e) j)
    ((sumsFam Y).member j)).symm (operation (d := op ⦋0⦌) e j)
  have h : CatFamily.homMk (sumsFam X) (sumsFam Y) (ObjectFam.index (d := op ⦋0⦌) e) f =
      sumsMap (d := op ⦋0⦌) e :=
    Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ((homEquiv' _ _).apply_symm_apply _)))
  rw [underlying_ofFamilies_map, ← h]
  refine CartesianTuples.isStrictlyCoCartesian_homMk (X := sumsFam X) (Y := sumsFam Y) _ f
    fun (j : Fin Y.card) => ?_
  have : ∀ c, IsIso ((f j).app c) := fun c =>
    (isIso_iff_bijective _).2 (bijective_sum_mapDomain
      (fun i : {i // ObjectFam.index (d := op ⦋0⦌) e i = some j} => (mapTo _ i.2).app c _)
      (he j c _))
  exact NatIso.isIso_of_isIso_app (f j)

/-- The functor sends the edge of a morphism to that of the morphism of formal sums. -/
theorem ofSpaces_app_edge (e : X ⟶ Y) : ofSpaces.app (op ⦋1⦌) (ObjectFam.edge e) =
    (ofNerve CatFamily.{0}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((underlying ofFamilies).map e)) :=
  (congrArg (fun φ : nerve (ObjectFam Kan.{0}) ⟶ SimplicialNerve CatFamily.{0} =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ e)) (ofNerve_comp_mapOfEnriched ofFamilies)).trans
    (congrArg ((ofNerve CatFamily.{0}).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (underlying ofFamilies) e))

/-- **Formal sums are a symmetric monoidal functor**, from spaces under disjoint union to
infinity-categories under product. -/
theorem isSymMonFunctor_ofSpaces :
    IsSymMonFunctor (objectFamNerve.proj Kan.{0}) CatInftyTimes.proj.{0} ofSpaces := by
  have hp : IsSymmetricMonoidal (objectFamNerve.proj Kan.{0}) := inferInstance
  refine ⟨ofSpaces_proj, fun e he => ?_⟩
  obtain ⟨X, hX⟩ := CoherentNerve.exists_eq_vertexOf ((objectFamNerve Kan.{0}).δ 1 e)
  have hf : NFin.δ 1 ((objectFamNerve.proj Kan.{0}).app _ e) = NFin.pt X.card :=
    (SSet.δ_naturality_apply _ 1 e).symm.trans ((congrArg _ hX).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨l, α, hα⟩ := NFin.exists_mk₁_of_δ_one _ hf
  choose S inc hinc using fun j : Fin l =>
    ObjectFam.exists_disjointUnion fun i : {i // α i = some j} => X.mem i.1
  obtain ⟨w, hw, hj⟩ := ObjectFam.exists_hom X ⟨l, S⟩ α inc
  refine isCoCartesianEdge_app_of_same_source hp.isCoCartesianFibration
    CatInftyTimes.isCoCartesianFibration_proj.1 he
    (ObjectFam.isCoCartesianEdge_of_isCoproduct w hw inc hj fun j =>
      ObjectFam.isCoproduct_of_bijective _ (hinc j))
    (hX.trans (ObjectFam.δ_one_edge w).symm) ((ObjectFam.proj_app_edge w hw).trans hα.symm) ?_
  rw [ofSpaces_app_edge]
  refine isCoCartesianEdge_ofNerve_app_mk₁ CatFamily.indexFunctor
    CatFamily.isConstantOnEdges_indexFunctor CatInftyTimes.proj (fun _ _ => rfl) _
    (isStrictlyCoCartesian_map w fun j c φ => ?_)
  subst hw
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr (hinc j c)
  exact congrArg (fun m : (sHom (X.mem x.1) (S j)) _⦋0⦌ => m.app c φ x.2)
    (mapTo_eq x.1.2 (hj j x.1))

end FurtherNotions.FormalSums

end
