/-
The ∞-operad of little intervals is the associative one.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.IntervalOrder
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Rectilinear
import Canon.Lemmas.FoundationalLemmas.LittleCubesComparison
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SingularContraction

/-!
# Little intervals and linear orders

A morphism of little intervals orders every fibre of its map of pointed sets from left to right.
The morphisms with given orders form a contractible space, because the end points of the
intervals move along segments, so the ∞-operad of little intervals is equivalent to the
associative one (Lurie, *Higher algebra*, Example 5.1.0.7).

## Main definitions and results

* `FurtherTheory.LittleIntervals.orders`: the functor to finite sets with ordered fibres.
* `FurtherTheory.LittleIntervals.exists_contraction`: the morphisms with given orders.
* `FurtherTheory.LittleIntervals.toAssoc`, `isEquivalence_toAssoc`: the equivalence.
* `FurtherTheory.LittleIntervals.toAssoc_comp`: it lies over pointed finite sets.
* `FurtherTheory.LittleIntervals.exists_isEquivalence_assNerve`: the same in every universe.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open Operad (LittleCube)
open Operad.LittleCubesTensor (toAss toAssMap segment segmentAt cubeLerp)
open FoundationalLemmas.LittleCubes (homHomeo cube index)
open scoped unitInterval

noncomputable section

namespace FurtherTheory.LittleIntervals

variable {m l : ℕ}

/-- The linear orders that a morphism of little intervals puts on the fibres of its map of
pointed sets. -/
def orderMap (f : CubeFam.Hom 1 m l) : Ass.Hom m l :=
  toAssMap (homHomeo 1 m l f)

/-- The functor that remembers only the order of the intervals. -/
def orders : CubeFam 1 ⥤ Assoc where
  obj m := (m : ℕ)
  map f := orderMap f
  map_id m := (congrArg toAssMap (FoundationalLemmas.LittleCubes.homHomeo_id 1 m)).trans
    (toAss.map_id m)
  map_comp f g := (congrArg toAssMap (FoundationalLemmas.LittleCubes.homHomeo_comp f g)).trans
    (toAss.map_comp _ _)

/-- The orders are locally constant on the space of morphisms. -/
theorem isLocallyConstant_orderMap (m l : ℕ) :
    IsLocallyConstant (orderMap : CubeFam.Hom 1 m l → Ass.Hom m l) :=
  ((IsLocallyConstant.iff_eventually_eq _).2 Operad.LittleCubesTensor.eventually_toAssMap
    ).comp_continuous (homHomeo 1 m l).continuous

/-- The interval at a time on the segment between two intervals depends continuously on the
first interval and the time. -/
theorem continuous_cubeLerp_uncurry (d : LittleCube 1) :
    Continuous fun p : LittleCube 1 × I => cubeLerp p.1 d p.2 := by
  have h : Continuous fun c : LittleCube 1 => (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube 1 => c.lo := continuous_fst.comp h
  have hhi : Continuous fun c : LittleCube 1 => c.hi := continuous_snd.comp h
  refine continuous_induced_rng.2 (.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_))
  · change Continuous fun p : LittleCube 1 × I => (1 - (p.2 : ℝ)) * p.1.lo i + p.2 * d.lo i
    fun_prop
  · change Continuous fun p : LittleCube 1 × I => (1 - (p.2 : ℝ)) * p.1.hi i + p.2 * d.hi i
    fun_prop

/-- The segments to a fixed morphism form a homotopy. -/
theorem continuous_segment_uncurry (g : Operad.LittleCubesTensor.Hom 1 m l) :
    Continuous fun p : {f // toAssMap f = toAssMap g} × I => segment p.1.1 g p.1.2 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
  have key : ∀ p : {f // toAssMap f = toAssMap g} × I, segmentAt p.1.1 g p.2 a =
      (index g a).map fun j => (j, cubeLerp (cube p.1.1 a) (cube g a) p.2) := fun p => by
    have h : index p.1.1 a = index g a :=
      Operad.LittleCubesTensor.fibreOf_eq_of_toAssMap_eq p.1.2 a
    unfold segmentAt
    rw [FoundationalLemmas.LittleCubes.eq_map_cube p.1.1 a,
      FoundationalLemmas.LittleCubes.eq_map_cube g a, h]
    cases index g a <;> rfl
  have hc : Continuous fun p : {f // toAssMap f = toAssMap g} × I =>
      cubeLerp (cube p.1.1 a) (cube g a) p.2 :=
    (continuous_cubeLerp_uncurry (cube g a)).comp ((((continuous_apply a).comp
      FoundationalLemmas.LittleCubes.continuous_cube).comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  change Continuous fun p : {f // toAssMap f = toAssMap g} × I =>
    Equiv.optionEquivSumPUnit.{0} _ (segmentAt p.1.1 g p.2 a)
  simp only [key]
  rcases index g a with _ | j
  · exact continuous_const
  · exact continuous_inl.comp (continuous_const.prodMk hc)

/-- The morphisms that put given orders on the fibres are deformed to one of them. -/
theorem exists_contraction (g : CubeFam.Hom 1 m l) :
    ∃ H : C({f | orderMap f = orderMap g} × I, CubeFam.Hom 1 m l),
      (∀ f, H (f, 0) = f.1) ∧ ∀ f, H (f, 1) = g := by
  let e := homHomeo 1 m l
  refine ⟨⟨fun p => e.symm (segment (e p.1.1) (e g) p.1.2 p.2), e.symm.continuous.comp
    ((continuous_segment_uncurry (e g)).comp ((((e.continuous.comp (continuous_subtype_val.comp
      continuous_fst)).subtype_mk fun p => p.1.2)).prodMk continuous_snd))⟩, fun f => ?_,
    fun f => ?_⟩
  · exact (congrArg e.symm (Operad.LittleCubesTensor.segment_zero _ _ f.2)).trans
      (e.symm_apply_apply _)
  · exact (congrArg e.symm (Operad.LittleCubesTensor.segment_one _ _ f.2)).trans
      (e.symm_apply_apply _)

/-- On one simplex of the space of morphisms the orders do not change. -/
theorem orderMap_eq (d : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l))).obj d)
    (t t' : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    orderMap (TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom 1 m l)) d s t) =
      orderMap (TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom 1 m l)) d s t') := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  exact ((isLocallyConstant_orderMap m l).comp_continuous
    (TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom 1 m l)) d s).continuous
    ).apply_eq_of_preconnectedSpace _ _

/-- The orders are constant on the edges of the simplicial sets of morphisms. -/
theorem isConstantOnEdges_orders : CoherentNerve.IsConstantOnEdges orders := by
  intro m l e
  rw [CubeFam.homEquiv'_symm_eq, CubeFam.homEquiv'_symm_eq]
  exact orderMap_eq (m := m) (l := l) (op ⦋1⦌) e _ _

/-- The values of a sphere of positive dimension in a space of morphisms have the same orders. -/
theorem orderMap_boundary {n : ℕ}
    (β : (∂Δ[n + 2] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l)))
    (d : SimplexCategoryᵒᵖ) (a : (∂Δ[n + 2] : SSet.{0}).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    orderMap (TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom 1 m l)) d (β.app d a) t) =
      orderMap (TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) 0))) := by
  let X := TopCat.of (CubeFam.Hom 1 m l)
  have hface : ∀ (d d' : SimplexCategoryᵒᵖ) (g : d ⟶ d') (a : (∂Δ[n + 2] : SSet.{0}).obj d) t,
      TopCat.toSSetObjEquiv X d' (β.app d' ((∂Δ[n + 2] : SSet.{0}).map g a)) t =
        TopCat.toSSetObjEquiv X d (β.app d a) (stdSimplex.map g.unop t) := by
    intro d d' g a t
    rw [NatTrans.naturality_apply β g a]
    rfl
  have hvert : ∀ (v : (∂Δ[n + 2] : SSet.{0}) _⦋0⦌) s,
      TopCat.toSSetObjEquiv X (op ⦋0⦌) (β.app _ v) s = TopCat.toSSetObj₀Equiv (β.app _ v) :=
    fun v s => congrArg (TopCat.toSSetObjEquiv X (op ⦋0⦌) (β.app _ v)) (Subsingleton.elim _ _)
  obtain ⟨i, hi⟩ : ∃ i, boundaryVertex (n + 1) i =
      (∂Δ[n + 2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op a :=
    ⟨stdSimplex.obj₀Equiv ((∂Δ[n + 2] : SSet.{0}).map
      (SimplexCategory.const ⦋0⦌ d.unop 0).op a).1, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
  refine (orderMap_eq d (β.app d a) t (stdSimplex.vertex 0)).trans ?_
  have h₁ := hface d (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ d.unop 0).op a (stdSimplex.vertex 0)
  rw [← hi, hvert, stdSimplex.map_vertex] at h₁
  refine (congrArg orderMap h₁.symm).trans ?_
  let e : (∂Δ[n + 2] : SSet.{0}) _⦋1⦌ :=
    ⟨stdSimplex.edge (n + 2) 0 i (Fin.zero_le _), by simp [boundary_obj_eq_univ]⟩
  have he : ∀ j : Fin 2, (∂Δ[n + 2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
      boundaryVertex (n + 1) (![0, i] j) := fun j => by
    refine Subtype.ext (stdSimplex.obj₀Equiv.injective ?_)
    fin_cases j <;> rfl
  have h₂ := fun j : Fin 2 => hface (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e
    (stdSimplex.vertex 0)
  simp only [he, hvert, stdSimplex.map_vertex] at h₂
  exact (congrArg orderMap (h₂ 1)).trans
    ((orderMap_eq (op ⦋1⦌) (β.app _ e) _ _).trans (congrArg orderMap (h₂ 0)).symm)

/-- The map from the ∞-operad of little intervals to the associative one. -/
def toAssoc : LittleCubesOperad 1 ⟶ nerve Assoc where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_orders d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_orders g.unop S

/-- Every choice of orders comes from little intervals. -/
theorem orderMap_surjective : Function.Surjective (orderMap : CubeFam.Hom 1 m l → _) := fun φ => by
  obtain ⟨f, hf⟩ := Operad.LittleCubesTensor.toAssMap_surjective φ
  exact ⟨(homHomeo 1 m l).symm f,
    (congrArg toAssMap ((homHomeo 1 m l).apply_symm_apply f)).trans hf⟩

/-- Morphisms with the same orders are joined by an edge. -/
theorem exists_edge {f g : CubeFam.Hom 1 m l} (h : orderMap f = orderMap g) :
    ∃ e : (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l))) _⦋1⦌,
      (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l))).δ 1 e = TopCat.toSSetObj₀Equiv.symm f ∧
        (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l))).δ 0 e =
          TopCat.toSSetObj₀Equiv.symm g := by
  obtain ⟨H, h₀, h₁⟩ := exists_contraction g
  refine (FactorizationHomology.exists_edge_toSSet_iff_joined (TopCat.of (CubeFam.Hom 1 m l))
    f g).2 ⟨⟨⟨fun t => H (⟨f, h⟩, t), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩, h₀ _, h₁ _⟩⟩

/-- A sphere of positive dimension in a space of morphisms is filled. -/
theorem exists_filler {n : ℕ}
    (β : (∂Δ[n + 2] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l))) :
    ∃ τ : Δ[n + 2] ⟶ TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 m l)), ∂Δ[n + 2].ι ≫ τ = β := by
  obtain ⟨H, h₀, h₁⟩ := exists_contraction
    (TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) 0)))
  exact FieldTheoryResults.DefectTriple.exists_extension_of_contraction _ _ H h₀ h₁ ∂Δ[n + 2].ι β
    (orderMap_boundary β)

/-- **The ∞-operad of little intervals is the associative one.** -/
theorem isEquivalence_toAssoc : IsEquivalence toAssoc := by
  have : ∀ X Y : CubeFam 1, KanComplex (SimplicialCategory.sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  have : orders.EssSurj := ⟨fun Z => ⟨(Z : ℕ), ⟨Iso.refl _⟩⟩⟩
  refine CoherentNerve.isEquivalence_of_toNerveApp (C := CubeFam 1) isConstantOnEdges_orders
    (fun _ _ => orderMap_surjective) (fun X Y f g h => ?_) (fun _ _ _ => exists_filler)
    fun _ _ => rfl
  rw [CubeFam.homEquiv'_eq, CubeFam.homEquiv'_eq]
  exact exists_edge h

/-- Forgetting the orders gives the map of pointed sets. -/
theorem forgetOrders_map_orderMap (f : CubeFam.Hom 1 m l) (i : Fin m) :
    (orderMap f).toFinPointed.hom.toFun (some i) = f.index i :=
  FoundationalLemmas.LittleCubes.homHomeo_index f i

/-- The equivalence lies over pointed finite sets. -/
theorem toAssoc_comp :
    toAssoc ≫ nerveMap AssociativeCut.forgetOrders = LittleCubesOperad.proj 1 := by
  ext d S
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f =>
    heq_of_eq (funext fun a => forgetOrders_map_orderMap _ a)

/-- In every universe the ∞-operad of little intervals is equivalent, over pointed finite sets, to
the associative one. -/
theorem exists_isEquivalence_assNerve :
    ∃ φ : LittleCubesOperad.lift.{u} 1 ⟶ assNerve.{u}, IsEquivalence φ ∧
      φ ≫ AssociativeCut.forgetMap = LittleCubesOperad.liftProj.{u} 1 := by
  refine ⟨SSet.uliftFunctor.{u, 0}.map toAssoc, CatTransfer.isEquivalence_uliftMap
    isEquivalence_toAssoc, ?_⟩
  ext d ⟨S⟩
  exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (ConcreteCategory.congr_hom (NatTrans.congr_app toAssoc_comp d) S)

end FurtherTheory.LittleIntervals

end
