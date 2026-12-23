import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.Links2.OperadicNerve.OfCoherentNerve

/-!
# The fibre of an operadic nerve over the pointed set `⟨1⟩`

Let `C` be a topological category with underlying sets and maps `U`, in which the underlying maps
of the morphisms are injective.  The one-member families map the homotopy coherent nerve of `C`
isomorphically to the fibre of the operadic nerve over `⟨1⟩`.

## Main results

* `Published2.OperadicNerve.isIso_lift_ofCoherentNerve`: the map to the fibre is an isomorphism.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory InfinityCat InfinityCat.OperadicNerve Opposite

namespace Published2.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

variable (hC) in
/-- The simplicial category of `C`. -/
abbrev Simplicial : Type (u + 1) :=
  letI := EnrichedCategory.ofContinuousComp C hC
  ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u} C)

variable (hC) in
/-- The simplicial functor of one-member families. -/
noncomputable abbrev singleFunctor : EnrichedFunctor SSet.{u} (Simplicial hC) (Fam U hC) :=
  letI := EnrichedCategory.ofContinuousComp C hC
  letI := EnrichedCategory.ofContinuousComp (Fam U hC) Fam.continuous_comp_hom
  (EnrichedFunctor.ofContinuousMap hC Fam.continuous_comp_hom (Fam.single hinj)
    (continuous_single_map hinj)).transport TopCat.toSSet

/-- The space of morphisms of `C` is a subspace of the space of morphisms of one-member
families. -/
theorem isEmbedding_single_map (X Y : C) :
    Topology.IsEmbedding fun f : X ⟶ Y => (Fam.single (hC := hC) hinj).map f :=
  .of_comp (continuous_single_map hinj X Y) ((continuous_apply (0 : Fin 1)).comp
    continuous_subtype_val) (Topology.IsEmbedding.inr.comp
      (Topology.IsEmbedding.sigmaMk (σ := fun _ : Fin 1 => (X ⟶ Y)) (i := 0)))

/-- A morphism of one-member families that keeps the member is a morphism of `C`. -/
theorem exists_single_map_eq {X Y : C} {F : Fam.singleObj U hC X ⟶ Fam.singleObj U hC Y}
    (h : Fam.Hom.index F (0 : Fin 1) = some 0) :
    ∃ f : X ⟶ Y, (Fam.single (hC := hC) hinj).map f = F := by
  obtain ⟨f, hf⟩ := Fam.Hom.exists_of_index_eq_some F h
  refine ⟨f, Subtype.ext (funext fun (i : Fin 1) => ?_)⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hf.symm

/-- The simplicial functor is injective on the simplices of morphisms. -/
theorem singleFunctor_map_injective (X Y : C) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (((singleFunctor hC hinj).map X Y).app d) := fun _ _ h =>
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective (ContinuousMap.ext fun t =>
    (isEmbedding_single_map (hC := hC) hinj X Y).injective
      (congrArg (fun x => Fam.simplexMap (X := Fam.singleObj U hC X) (Y := Fam.singleObj U hC Y)
        x t) h))

/-- A simplex of morphisms of one-member families that keep the member comes from one of
morphisms of `C`. -/
theorem exists_singleFunctor_map_eq (X Y : C) {d : SimplexCategoryᵒᵖ}
    {x : (sHom (Fam.singleObj U hC X) (Fam.singleObj U hC Y)).obj d}
    (hx : ∀ t, Fam.Hom.index (Fam.simplexMap x t) (0 : Fin 1) = some 0) :
    ∃ w, ((singleFunctor hC hinj).map X Y).app d w = x := by
  choose f hf using fun t => exists_single_map_eq hinj (hx t)
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm ⟨f, ?_⟩, ?_⟩
  · exact (isEmbedding_single_map (hC := hC) hinj X Y).continuous_iff.2
      ((Fam.simplexMap x).continuous.congr fun t => (hf t).symm)
  · exact Fam.simplexMap_injective (ContinuousMap.ext hf)

/-- Transporting a simplex of morphisms that keep the members. -/
theorem index_simplexMap_sCast {A B : Fam U hC} {X Y : C} (hA : A = Fam.singleObj U hC X)
    (hB : B = Fam.singleObj U hC Y) (hAB : A.1 = B.1) {d : SimplexCategoryᵒᵖ}
    {x : (sHom A B).obj d}
    (hx : ∀ t i, Fam.Hom.index (Fam.simplexMap x t) i = some (Fin.cast hAB i))
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Fam.Hom.index (Fam.simplexMap (CoherentNerve.sCast hA hB x) t) (0 : Fin 1) = some 0 := by
  subst hA hB
  exact hx t 0

/-- The homotopy coherent nerve of `C` is the fibre of the operadic nerve over `⟨1⟩`. -/
theorem isIso_lift_ofCoherentNerve :
    letI := EnrichedCategory.ofContinuousComp C hC
    IsIso (SSet.Subcomplex.lift (ofCoherentNerve (hC := hC) hinj)
      (range_le_fibre _ _ _ (ofCoherentNerve_comp_proj hinj))) := by
  let _ := EnrichedCategory.ofContinuousComp C hC
  have : ∀ d, IsIso ((SSet.Subcomplex.lift (ofCoherentNerve (hC := hC) hinj)
      (range_le_fibre _ _ _ (ofCoherentNerve_comp_proj hinj))).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => CoherentNerve.comp_injective (G := singleFunctor hC hinj)
      (fun M N h => congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1))
      (singleFunctor_map_injective hinj) (congrArg Subtype.val h), fun ⟨S, hS⟩ => ?_⟩
    obtain ⟨card, index⟩ := isOver_of_mem_ofSimplex (m := 1) hS
    have hobj : ∀ a : ULift.{u} (Fin (d.unop.len + 1)),
        ∃ M : C, S.obj ⟨a⟩ = Fam.singleObj U hC M := fun a => by
      have h := card a
      generalize S.obj ⟨a⟩ = X at h
      obtain ⟨k, X⟩ := X
      obtain rfl : k = 1 := h
      exact ⟨X 0, congrArg (Sigma.mk 1) (funext fun i => congrArg X (Subsingleton.elim i 0))⟩
    choose M hM using hobj
    obtain ⟨T, hT⟩ := CoherentNerve.exists_comp_eq (G := singleFunctor hC hinj)
      (singleFunctor_map_injective hinj) S M hM fun a b d' s =>
        exists_singleFunctor_map_eq hinj (M a) (M b) (index_simplexMap_sCast (hM a) (hM b) _
          (index a b d' s))
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

end Published2.OperadicNerve
