/-
Cartesian morphisms of topological categories.
-/
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoherentRightFibration
import Canon.Lemmas.InfinityCat.TopologicalFunctor

/-!
# Cartesian morphisms of topological categories

If the morphisms to the source of `e` are the morphisms to its target with a factorisation of their
images, and the factor depends continuously on them, then the edge of `e` is Cartesian.

## Main results

* `InfinityCat.OperadicNerve.Objects.isCartesianEdge_nerveEdge`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite MonoidalCategory CoherentNerve
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.OperadicNerve.Objects

variable {C D : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  [Category.{u} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (F : Objects hC ⥤ Objects hD)
  (hF : ∀ X Y : Objects hC, Continuous fun f : X ⟶ Y => F.map f)

/-- The simplicial functor applies the functor to morphisms. -/
theorem underlying_functor_map {X Y : Objects hC} (f : X ⟶ Y) :
    (CoherentNerve.underlying (functor F hF)).map f = F.map f := by
  rw [CoherentNerve.underlying_map, homEquiv'_eq]
  refine (homEquiv' _ _).symm_apply_eq.2 (Eq.trans ?_ (homEquiv'_eq (F.map f)).symm)
  rfl

/-- The morphisms to the source of `e` are continuously those to its target with a factorisation of
their images. -/
theorem isStrictlyCoCartesianRel_op {X Y : Objects hC} (e : X ⟶ Y)
    (hinj : ∀ (Z : Objects hC) (y y' : Z ⟶ X), F.map y = F.map y' → y ≫ e = y' ≫ e → y = y')
    (hφ : ∀ Z : Objects hC, ∃ φ : {q : (Z ⟶ Y) × (F.obj Z ⟶ F.obj X) //
      F.map q.1 = q.2 ≫ F.map e} → (Z ⟶ X), Continuous φ ∧
        ∀ q, F.map (φ q) = q.1.2 ∧ φ q ≫ e = q.1.1) :
    IsStrictlyCoCartesianRel (oppositeFunctor (functor F hF)) e.op := by
  intro Z d x g h
  change (sHom Z.unop Y).obj d at x
  change (sHom (F.obj Z.unop) (F.obj X)).obj d at g
  obtain ⟨φ, hφ, hφ'⟩ := hφ Z.unop
  have he : ∀ t, F.map (simplexMap x t) = simplexMap g t ≫ F.map e := fun t => by
    have h₁ : ((functor F hF).map Z.unop Y).app d x =
        sComp (Y := F.obj X) g (constSimplex ((CoherentNerve.underlying (functor F hF)).map e) d) :=
      h
    have h' := congrArg (fun z : (sHom (F.obj Z.unop) (F.obj Y)).obj d => simplexMap z t) h₁
    refine h'.trans ((simplexMap_sComp _ _ t).trans ?_)
    refine congrArg (simplexMap g t ≫ ·) ((simplexMap_constSimplex _ d t).trans ?_)
    exact underlying_functor_map F hF e
  let y : C(stdSimplex ℝ (Fin (d.unop.len + 1)), Z.unop ⟶ X) :=
    ⟨fun t => φ ⟨(simplexMap x t, simplexMap g t), he t⟩, hφ.comp (Continuous.subtype_mk
      ((simplexMap x).continuous.prodMk (simplexMap g).continuous) _)⟩
  let s : (sHom Z.unop X).obj d := (TopCat.toSSetObjEquiv (TopCat.of (Z.unop ⟶ X)) d).symm y
  have hs : ∀ t, F.map (simplexMap s t) = simplexMap g t ∧ simplexMap s t ≫ e = simplexMap x t :=
    fun t => hφ' ⟨(simplexMap x t, simplexMap g t), he t⟩
  have hcomp : ∀ (s' : (sHom Z.unop X).obj d) t,
      simplexMap (sComp s' (constSimplex e d)) t = simplexMap s' t ≫ e := fun s' t => by
    rw [simplexMap_sComp, simplexMap_constSimplex]
  have key : ∃! s' : (sHom Z.unop X).obj d, ((functor F hF).map Z.unop X).app d s' = g ∧
      sComp s' (constSimplex e d) = x := by
    refine ⟨s, ⟨simplexMap_injective (ContinuousMap.ext fun t => (hs t).1),
      simplexMap_injective (ContinuousMap.ext fun t => (hcomp s t).trans (hs t).2)⟩, fun s' hs' =>
        simplexMap_injective (ContinuousMap.ext fun t => hinj _ _ _ ?_ ?_)⟩
    · exact (congrArg (fun z : (sHom (F.obj Z.unop) (F.obj X)).obj d => simplexMap z t) hs'.1).trans
        (hs t).1.symm
    · exact (hcomp s' t).symm.trans ((congrArg (fun z : (sHom Z.unop Y).obj d => simplexMap z t)
        hs'.2).trans (hs t).2.symm)
  exact key

/-- A morphism with continuous unique factorisations has a Cartesian edge. -/
theorem isCartesianEdge_nerveEdge (hG : ∀ X Y : Objects hC, Fibration ((functor F hF).map X Y))
    {X Y : Objects hC} (e : X ⟶ Y)
    (hinj : ∀ (Z : Objects hC) (y y' : Z ⟶ X), F.map y = F.map y' → y ≫ e = y' ≫ e → y = y')
    (hφ : ∀ Z : Objects hC, ∃ φ : {q : (Z ⟶ Y) × (F.obj Z ⟶ F.obj X) //
      F.map q.1 = q.2 ≫ F.map e} → (Z ⟶ X), Continuous φ ∧
        ∀ q, F.map (φ q) = q.1.2 ∧ φ q ≫ e = q.1.1) :
    SSet.IsCartesianEdge (mapOfEnriched (functor F hF)) (nerveEdge e).edge :=
  isCartesianEdge_mapOfEnriched _ hG e
    (isStrictlyCoCartesianRel_op F hF e hinj hφ).isLiftingCoCartesianRel

omit F in
/-- A path of morphisms as an edge of the mapping object. -/
theorem exists_edge_of_joined {X Y : Objects hC} {f g : X ⟶ Y} (h : Joined f g) :
    ∃ s : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 s = homEquiv' X Y f ∧
      (sHom X Y).δ 0 s = homEquiv' X Y g := by
  obtain ⟨γ⟩ := h
  let e := TopCat.toSSetObjEdgeEquiv.symm ((TopCat.pathEquiv (X := TopCat.of (X ⟶ Y))).symm γ)
  exact ⟨e.edge, e.src_eq.trans (homEquiv'_eq f).symm, e.tgt_eq.trans (homEquiv'_eq g).symm⟩

omit F in
/-- A morphism with an inverse up to paths of morphisms has an invertible edge. -/
theorem isInvertibleEdge_nerveEdge {X Y : Objects hC} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Joined (𝟙 X) (f ≫ g)) (h' : Joined (𝟙 Y) (g ≫ f)) : IsInvertibleEdge (nerveEdge f) := by
  obtain ⟨s, hs, hs'⟩ := exists_edge_of_joined h
  obtain ⟨t, ht, ht'⟩ := exists_edge_of_joined h'
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_homotopies f g s hs hs' t ht ht'
  obtain rfl : e = nerveEdge f := SSet.Edge.ext he
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat.OperadicNerve.Objects
