import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.LeftStraighten.ChainValues
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemSpan
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace
import Canon.Lemmas.InfinityCat.Straightening.Preserves
import Canon.Lemmas.InfinityCat.Straightening.Universe
import Canon.Lemmas.SSet.CompApply

/-!
# CoCartesian systems and the span of straightening

A simplex with a system is coCartesian if its family and its objects are coCartesian and its
transports preserve coCartesian edges.  Reading the transports in the fibres makes it a simplex
of the coherent nerve of coCartesian fibrations over the base, and forgetting all but the family
a simplex of the functors into the universe of coCartesian families.  Both maps are natural in
the base.

## Main definitions and results

* `InfinityCat.Straightening.coCartesianSystems`
* `InfinityCat.Straightening.coCartesianSystemsToFunctors`,
  `InfinityCat.Straightening.coCartesianSystemsToNerve`
* `InfinityCat.Straightening.coCartesianSystemsBaseChange`, with its two compatibilities.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed InfinityFoundations
open CoherentNerve (Chains chainValue sComp sId)

namespace InfinityCat.Straightening

open LeftStraighten

variable {S T : SSet.{u}}

/-- A simplex with a system is coCartesian if its family and objects are coCartesian and its
transports preserve coCartesian edges. -/
structure IsCoCartesianSimplex (n : SimplexCategory) (q : SystemSimplex S n) : Prop where
  /-- The family is coCartesian. -/
  family : IsCoCartesianFamily q.family
  /-- The objects are coCartesian fibrations. -/
  obj : ∀ i, IsCoCartesianFibration (q.obj i).hom
  /-- The transports preserve coCartesian edges. -/
  preserves : SystemPreserves q.system

/-- Being coCartesian is stable under restriction. -/
theorem IsCoCartesianSimplex.restrict {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex S n)
    (hq : IsCoCartesianSimplex n q) : IsCoCartesianSimplex m (q.restrict θ) :=
  ⟨hq.family.pull _, fun _ ↦ hq.obj _, hq.preserves.restrict hq.family θ⟩

/-- Being coCartesian is stable under change of base. -/
theorem IsCoCartesianSimplex.baseChange (f : T ⟶ S) (n : SimplexCategory) (q : SystemSimplex S n)
    (hq : IsCoCartesianSimplex n q) : IsCoCartesianSimplex n (q.baseChange f) where
  family := hq.family.pull _
  obj i := isCoCartesianFibration_pullbackOver f (hq.obj i)
  preserves i := by
    rintro ⟨x, I⟩ hx
    refine (isCoCartesianEdge_app_iff_of_isPullback hq.family
      (isPullback_pullMap q.family (f ▷ Δ[n.len])) _).1 ?_
    change IsCoCartesianEdge q.family.proj
      ((q.family.pullMap _).app _ ((q.baseChangeMap f i).app _ (x, I)))
    exact (congrArg (IsCoCartesianEdge _) (q.baseChangeMap_pullMap f i x I)).mpr
      (hq.preserves i _ ((isCoCartesianEdge_app_iff_of_isPullback (hq.obj i)
        (isPullback_fibreProduct f (q.obj i)) x).2 hx))

variable (S) in
/-- The simplicial set of coCartesian simplices with systems. -/
def coCartesianSystems : SSet.{u + 1} :=
  systemCategory (IsCoCartesianSimplex (S := S)) IsCoCartesianSimplex.restrict

variable (S) in
/-- Forgetting objects and transports of coCartesian systems. -/
def coCartesianSystemsToFamilies :
    coCartesianSystems S ⟶ Family.familyCategory (fun _ e ↦ IsCoCartesianFamily e) S :=
  systemCategoryForget _ _ fun _ q hq ↦ (onSimplices_isCoCartesianFamily_iff q.family).2 hq.family

variable (S) in
/-- The functor into the universe of coCartesian families of a coCartesian system. -/
noncomputable def coCartesianSystemsToFunctors :
    coCartesianSystems S ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj coCartesianUniverse.{u} :=
  coCartesianSystemsToFamilies S ≫ (Family.familyCategoryIso S).hom

/-- Change of base of coCartesian systems along a map. -/
def coCartesianSystemsBaseChange (f : T ⟶ S) : coCartesianSystems S ⟶ coCartesianSystems T :=
  systemCategoryBaseChange _ _ _ _ f (IsCoCartesianSimplex.baseChange f)

/-- Change of base commutes with forgetting. -/
theorem coCartesianSystemsBaseChange_toFamilies (f : T ⟶ S) :
    coCartesianSystemsBaseChange f ≫ coCartesianSystemsToFamilies T =
      coCartesianSystemsToFamilies S ≫ Family.familyCategoryPull f :=
  rfl

/-- Change of base of coCartesian systems is restriction of functors. -/
theorem coCartesianSystemsBaseChange_toFunctors (f : T ⟶ S) :
    coCartesianSystemsBaseChange f ≫ coCartesianSystemsToFunctors T =
      coCartesianSystemsToFunctors S ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map f)).app coCartesianUniverse.{u} := by
  rw [coCartesianSystemsToFunctors, coCartesianSystemsToFunctors]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (coCartesianSystemsBaseChange_toFamilies f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (coCartesianSystemsToFamilies S ≫ ·)
        (Family.familyCategoryIso_hom_pre f).symm).trans (Category.assoc _ _ _).symm)))

/-! ### The simplex of the coherent nerve -/

section Nerve

variable {n : SimplexCategory} {q : SystemSimplex S n} (hq : IsCoCartesianSimplex n q)

include hq in
/-- The value of a coCartesian system on a chain of paths is in the mapping complex. -/
theorem value_mem_coCartesianMappingSpace {a b : ULift.{u} (Fin (n.len + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    q.system.value a b d s ∈
      (coCartesianMappingSpace (q.obj a.down) (q.obj b.down)).obj d := by
  refine (mem_coCartesianMappingSpace_iff (hq.obj _) _).2 ?_
  rintro ⟨x, t⟩ hx
  have hx' : IsCoCartesianEdge (q.obj a.down).hom x := by
    obtain hx | ⟨y, rfl⟩ := hx
    · exact hx
    · exact isCoCartesianEdge_degenerateEdge (hq.obj _) y
  change IsCoCartesianEdge (q.obj b.down).hom
    (q.system.along ((Chains a b).map (stdSimplex.objEquiv t).op s) x)
  rw [System.along, isCoCartesianEdge_point hq.family]
  exact hq.preserves a.down _ hx'

/-- The object of a vertex of a coCartesian simplex. -/
def vertexObj (a : Fin (n.len + 1)) : (coCartesianSubcategory S).Obj :=
  (⟨q.obj a, hq.obj a⟩ : {X : Over S // IsCoCartesianFibration X.hom})

/-- The simplicial functor of the values of a coCartesian system. -/
noncomputable def toNerve : (coCartesianFibrationCategory S).obj (op ⦋n.len⦌) :=
  CoherentNerve.Diagram.toFunctor
    (obj := fun a : ULift.{u} (Fin (n.len + 1)) ↦ vertexObj hq a.down)
    { app := fun a b d s ↦ ⟨q.system.value a b d s, value_mem_coCartesianMappingSpace hq s⟩
      app_map := fun _ _ _ _ θ s ↦ Subtype.ext (q.system.value_map θ s)
      app_id := fun a d ↦ Subtype.ext ((q.system.value_id a d).trans rfl)
      app_comp := fun _ _ _ _ s t ↦ Subtype.ext (q.system.value_comp s t) }

/-- The simplex of a restricted system is the restricted simplex. -/
theorem toNerve_restrict {m : SimplexCategory} (θ : m ⟶ n) :
    toNerve (hq.restrict θ q) = (coCartesianFibrationCategory S).map θ.op (toNerve hq) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s ↦ ?_
  refine Eq.trans ?_ (CoherentNerve.chainValue_map (C := (coCartesianSubcategory S).Obj)
    (toNerve hq) θ d (i := i.as) (j := j.as) s).symm
  refine congrArg (fun v ↦ (⟨vertexObj hq (θ.toOrderHom i.as.down),
    vertexObj hq (θ.toOrderHom j.as.down), v⟩ : Σ A B : (coCartesianSubcategory S).Obj,
      (coCartesianMappingSpace A.1 B.1 : SSet.{u}).obj d)) (Subtype.ext ?_)
  change (q.system.restrict θ).value i.as j.as d s =
    q.system.value (θ.toOrderHom.uliftMap i.as) (θ.toOrderHom.uliftMap j.as) d
      (Chains.push θ.toOrderHom.uliftMap s)
  refine System.value_ext fun k f x ↦ ?_
  exact (q.system.along_restrict θ _ x).trans rfl

/-- The transports along chains of paths after change of base. -/
theorem along_baseChange (f : T ⟶ S) {a b : ULift.{u} (Fin (n.len + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (x : (pullbackOver f (q.obj a.down)).left.obj d) :
    ((q.baseChange f).system.along s x).1 = (q.system.along s x.1.1, x.1.2) := by
  have hx : (q.obj a.down).hom.app d x.1.1 = f.app d x.1.2 := x.2
  have hy : ((q.system.along s x.1.1, x.1.2) : ((q.obj b.down).left ⊗ T).obj d) ∈
      (fibreProduct f (q.obj b.down)).obj d := (q.system.hom_along s x.1.1).trans hx
  refine congrArg Subtype.val (show (q.baseChange f).system.along s x =
    (⟨_, hy⟩ : (pullbackOver f (q.obj b.down)).left.obj d) from ?_)
  refine (q.baseChange f).system.point_eq _ _ _ ?_
  refine q.family.pull_total_ext _ ?_ ?_
  · exact Prod.ext rfl ((out.maxMap_single b.down).trans (out.maxMap_ofPath s).symm)
  · refine (q.baseChangeMap_pullMap f b.down _ _).trans
      (Eq.trans ?_ (q.baseChangeMap_pullMap f a.down x _).symm)
    exact q.system.map_point b.down _ (q.system.proj_ofPath x.1.1 s)

/-- The simplex of a system after change of base is the pullback of its simplex. -/
theorem toNerve_baseChange (f : T ⟶ S) :
    toNerve (hq.baseChange f n q) =
      EnrichedFunctor.comp SSet (toNerve hq) (coCartesianPullbackFunctor f) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s ↦ ?_
  refine congrArg (fun v ↦ (⟨vertexObj (hq.baseChange f n q) i.as.down,
    vertexObj (hq.baseChange f n q) j.as.down, v⟩ : Σ A B : (coCartesianSubcategory T).Obj,
      (coCartesianMappingSpace A.1 B.1 : SSet.{u}).obj d)) (Subtype.ext ?_)
  refine System.value_ext fun k g x ↦ Subtype.ext ?_
  exact along_baseChange f _ x

end Nerve

variable (S) in
/-- The simplex of the coherent nerve of a coCartesian system. -/
noncomputable def coCartesianSystemsToNerve :
    coCartesianSystems S ⟶ coCartesianFibrationCategory S where
  app _ := ↾fun q ↦ toNerve q.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun q ↦ toNerve_restrict q.2 θ.unop

/-- Change of base of coCartesian systems is pullback of coCartesian fibrations. -/
theorem coCartesianSystemsBaseChange_toNerve (f : T ⟶ S) :
    coCartesianSystemsBaseChange f ≫ coCartesianSystemsToNerve T =
      coCartesianSystemsToNerve S ≫ coCartesianFibrationPullback f := by
  refine NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun q ↦
    (comp_app_apply _ _ _).trans (Eq.trans ?_ (comp_app_apply _ _ _).symm)
  have h : (coCartesianSystemsToNerve T).app n ((coCartesianSystemsBaseChange f).app n q) =
      toNerve (q.2.baseChange f _ q.1) := rfl
  exact h.trans (toNerve_baseChange q.2 f)

end InfinityCat.Straightening
