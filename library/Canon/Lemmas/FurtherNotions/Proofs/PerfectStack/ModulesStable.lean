import Canon.Bridge.Proofs.DerivedGeometry.ModuleQuotientSquares
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.FibreModel
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.ModuleColimits

/-!
# The modules over a semifree algebra are stable

Let `k` be any commutative `ℚ`-algebra.  Every map of semifree modules over a semifree dg algebra
over `k` is equivalent, as an arrow, to an inclusion of cells and to a projection by cells, and the
squares of these with a zero object are both pushouts and pullbacks.  So the modules form a stable
infinity-category.

## Main results

* `FurtherNotions.PerfectStack.isStableCategory_moduleCategory`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open DerivedGeometry
open DerivedGeometry.DGModule (LevelHom levelHom levelMod)

attribute [local instance 2000] Preorder.smallCategory

namespace FurtherNotions.PerfectStack

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section

variable {L K P Z : (semifreeModules R).Obj}
  [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))]

/-- Simplices of maps out of a module without generators agree. -/
theorem levelHom_eq_of_isEmpty {T : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (a b : LevelHom (Z : SemifreeModule R.1.obj) T d) : a = b :=
  (levelMod (Z : SemifreeModule R.1.obj) d).hom_ext fun i => isEmptyElim (α := SemifreeModule.basis
    (Z : SemifreeModule R.1.obj)) i

/-- Simplices of maps into a module without generators agree. -/
theorem levelHom_eq_of_isEmpty_target {T : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (a b : LevelHom T (Z : SemifreeModule R.1.obj) d) : a = b :=
  (levelMod (T : SemifreeModule R.1.obj) d).hom_ext fun _ =>
    Finsupp.ext fun i => isEmptyElim (α := SemifreeModule.basis (Z : SemifreeModule R.1.obj)) i

/-- A module without generators is a zero object. -/
theorem isZeroVertex_of_isEmpty (x : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌)
    (hx : EnrichedFunctor.obj x ⟨0⟩ = Z) :
    IsZeroVertex (SimplicialNerve (semifreeModules R).Obj) x :=
  CoherentNerve.isZeroVertex_of_unique
    (fun _ _ => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective (levelHom_eq_of_isEmpty _ _) })
    (fun _ _ => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective (levelHom_eq_of_isEmpty_target _ _) })
    x hx

omit [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] in
/-- Postcomposition with a strict map, on simplices of maps. -/
theorem toMapSimplex_eHomWhiskerLeft {A B : (semifreeModules R).Obj}
    (g : SemifreeModule.toDGModule (A : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (B : SemifreeModule R.1.obj)) (T : (semifreeModules R).Obj)
    {d : SimplexCategoryᵒᵖ} (F : (sHom T A).obj d) :
    toMapSimplex ((eHomWhiskerLeft SSet T (moduleHom g)).app d F) =
      toMapSimplex F ≫ levelHom g d :=
  (congrArg toMapSimplex (CoherentNerve.eHomWhiskerLeft_app T (moduleHom g) d F)).trans
    ((toMapSimplex_sComp _ _).trans
      (congrArg (toMapSimplex F ≫ ·) (toMapSimplex_constSimplex_moduleHom g)))

variable {i : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (K : SemifreeModule R.1.obj)}
  {q : SemifreeModule.toDGModule (K : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)}
  {h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
    SemifreeModule.basis (K : SemifreeModule R.1.obj)}
  {e : SemifreeModule.basis (P : SemifreeModule R.1.obj) →
    SemifreeModule.basis (K : SemifreeModule R.1.obj)}
  (hq : SemifreeModule.IsCellQuotient i q h e)

omit [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] in
include hq in
/-- The square of a quotient commutes. -/
theorem quotient_w : moduleHom (M := L) (N := K) i ≫ moduleHom (N := P) q =
    moduleHom (M := L) (N := Z) 0 ≫ moduleHom (N := P) 0 := by
  rw [← moduleHom_comp, ← moduleHom_comp, hq.incl_comp_proj]
  exact congrArg moduleHom (DGModule.hom_ext fun _ => rfl)

/-- The square of a quotient by cells. -/
noncomputable abbrev quotientSquare : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj :=
  CoherentNerve.squareOf (quotient_w (Z := Z) hq)

include hq

/-- The maps out of a quotient form a pullback of mapping objects. -/
theorem isPullback_eHomWhiskerRight_quotient (T : (semifreeModules R).Obj) :
    IsPullback (eHomWhiskerRight SSet (moduleHom (M := K) (N := P) q) T)
      (eHomWhiskerRight SSet (moduleHom (M := Z) (N := P) 0) T)
      (eHomWhiskerRight SSet (moduleHom (M := L) (N := K) i) T)
      (eHomWhiskerRight SSet (moduleHom (M := L) (N := Z) 0) T) := by
  refine isPullback_eHomWhiskerRight (D := P) ?_ T fun d x y hxy => ?_
  · rw [hq.incl_comp_proj]
    exact DGModule.hom_ext fun _ => rfl
  obtain ⟨z, hz, huniq⟩ := (DGModule.isCellQuotient_levelHom hq d).existsUnique_desc y (by
    rw [← hxy]
    exact (congrArg (· ≫ x) (levelHom_eq_of_isEmpty_target (Z := Z) (T := L) _ 0)).trans
      Limits.zero_comp)
  exact ⟨z, ⟨levelHom_eq_of_isEmpty _ _, hz⟩, fun z' hz' => huniq z' hz'.2⟩

/-- The maps into a quotient square form a pullback of mapping objects. -/
theorem isPullback_eHomWhiskerLeft_quotient (T : (semifreeModules R).Obj) :
    IsPullback (eHomWhiskerLeft SSet T (moduleHom (M := L) (N := K) i))
      (eHomWhiskerLeft SSet T (moduleHom (M := L) (N := Z) 0))
      (eHomWhiskerLeft SSet T (moduleHom (M := K) (N := P) q))
      (eHomWhiskerLeft SSet T (moduleHom (M := Z) (N := P) 0)) := by
  have hlz : ∀ d, levelHom (0 : SemifreeModule.toDGModule (Z : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)) d = 0 := fun d =>
    levelHom_eq_of_isEmpty _ _
  have hiq : ∀ d, levelHom i d ≫ levelHom q d = 0 := fun d =>
    (DGModule.isCellQuotient_levelHom hq d).incl_comp_proj
  refine IsPullback.of_forall_isPullback_app fun d =>
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy => ?_, fun y z hyz => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun F => ?_
    apply toMapSimplex_injective
    show toMapSimplex ((eHomWhiskerLeft SSet T (moduleHom q)).app d
        ((eHomWhiskerLeft SSet T (moduleHom i)).app d F)) =
      toMapSimplex ((eHomWhiskerLeft SSet T (moduleHom (M := Z) (N := P) 0)).app d
        ((eHomWhiskerLeft SSet T (moduleHom (M := L) (N := Z) 0)).app d F))
    simp only [toMapSimplex_eHomWhiskerLeft, Category.assoc, hiq, hlz, Limits.comp_zero]
  · refine toMapSimplex_injective ?_
    obtain ⟨c, -, huniq⟩ := (DGModule.isCellQuotient_levelHom hq d).existsUnique_lift
      (toMapSimplex x ≫ levelHom i d) (by rw [Category.assoc, hiq, Limits.comp_zero])
    refine (huniq _ rfl).trans (huniq _ ?_).symm
    exact ((toMapSimplex_eHomWhiskerLeft i T y).symm.trans
      (congrArg toMapSimplex hxy.1).symm).trans (toMapSimplex_eHomWhiskerLeft i T x)
  · have hy : toMapSimplex y ≫ levelHom q d = 0 := by
      refine ((toMapSimplex_eHomWhiskerLeft q T y).symm.trans
        ((congrArg toMapSimplex hyz).trans (toMapSimplex_eHomWhiskerLeft _ T z))).trans ?_
      rw [hlz, Limits.comp_zero]
    obtain ⟨c, hc, -⟩ := (DGModule.isCellQuotient_levelHom hq d).existsUnique_lift
      (toMapSimplex y) hy
    obtain ⟨F, rfl⟩ := toMapSimplex_surjective c
    exact ⟨F, toMapSimplex_injective ((toMapSimplex_eHomWhiskerLeft i T F).trans hc),
      toMapSimplex_injective (levelHom_eq_of_isEmpty_target _ _)⟩

omit [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] in
/-- Composition with a quotient by cells is a Kan fibration of mapping objects. -/
theorem fibration_eHomWhiskerLeft_quotient [Algebra ℚ k] (T : (semifreeModules R).Obj) :
    Fibration (eHomWhiskerLeft SSet T (moduleHom (M := K) (N := P) q)) := by
  have hF := DGModule.fibration_postcompMap_cellQuotient (T := T) hq
  rw [fibration_iff] at hF ⊢
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (mapSpaceIso T K) (mapSpaceIso T P) ?_)).2 hF
  ext d F
  exact (toMapSimplex_eHomWhiskerLeft q T F).symm

/-- The square of a quotient by cells is a pullback square. -/
theorem isPullbackSquare_quotientSquare [Algebra ℚ k] :
    IsPullbackSquare
      ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq)))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq))) :=
  CoherentNerve.isPullbackSquare_strictSquare _
    (fun T => by
      rw [CoherentNerve.squareOf_first, CoherentNerve.squareOf_second,
        CoherentNerve.squareOf_third, CoherentNerve.squareOf_fourth]
      exact isPullback_eHomWhiskerLeft_quotient (Z := Z) hq T)
    (fun T => by
      rw [CoherentNerve.squareOf_third]
      exact fibration_eHomWhiskerLeft_quotient hq T)

/-- The square of a quotient by cells is a pushout square. -/
theorem isPushoutSquare_quotientSquare [Algebra ℚ k] :
    IsPushoutSquare
      ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq)))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq))) :=
  CoherentNerve.isPushoutSquare_strictSquare _
    (fun T => by
      rw [CoherentNerve.squareOf_first, CoherentNerve.squareOf_second,
        CoherentNerve.squareOf_third, CoherentNerve.squareOf_fourth]
      exact isPullback_eHomWhiskerRight_quotient (Z := Z) hq T)
    (fun T => by
      rw [CoherentNerve.squareOf_first]
      have hF := fibration_eHomWhiskerRight_mapBasis (L := L) (K := K) h hq.injective hq.degree
        hq.differential_eq T
      rw [← hq.incl_eq_mapBasis] at hF
      exact hF)

end

section

variable [Algebra ℚ k]

/-- A quotient by cells gives a null square that is both a pushout and a pullback, with the
inclusion as upper and the projection as right edge. -/
theorem exists_biCartesian_quotient {L K P : (semifreeModules R).Obj}
    {i : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (K : SemifreeModule R.1.obj)}
    {q : SemifreeModule.toDGModule (K : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)}
    {h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj)}
    {e : SemifreeModule.basis (P : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj)}
    (hq : SemifreeModule.IsCellQuotient i q h e) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve (semifreeModules R).Obj,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 0 0 1 0).edge) =
        CoherentNerve.edgeMap (moduleHom i) ∧
      SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 1 0 1 1).edge) =
        CoherentNerve.edgeMap (moduleHom q) := by
  let Z : (semifreeModules R).Obj :=
    SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
  have : IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj)) :=
    ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  refine ⟨CoherentNerve.strictSquare (quotientSquare (Z := Z) hq),
    isZeroVertex_of_isEmpty (Z := Z) _ rfl, isPushoutSquare_quotientSquare hq,
    isPullbackSquare_quotientSquare hq, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      ((CoherentNerve.comp_strictSquare_eq_edgeMap _
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0))
        (by rw [Equiv.apply_symm_apply]; rfl) (by rw [Equiv.apply_symm_apply]; rfl)).trans
        (congrArg CoherentNerve.edgeMap (CoherentNerve.squareOf_first _ _)))
  · exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      ((CoherentNerve.comp_strictSquare_eq_edgeMap _
        (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1))
        (by rw [Equiv.apply_symm_apply]; rfl) (by rw [Equiv.apply_symm_apply]; rfl)).trans
        (congrArg CoherentNerve.edgeMap (CoherentNerve.squareOf_third _ _)))

variable (R) in
/-- **The modules over a semifree algebra form a stable infinity-category.** -/
theorem isStableCategory_moduleCategory : IsStableCategory (moduleCategory R) := by
  have := quasicategory_moduleCategory R
  refine isStableCategory_of_iso (moduleNerveIso R)
    (isStableCategory_of_biCartesian ?_ (fun g => ?_) fun f => ?_)
  · let Z : (semifreeModules R).Obj :=
      SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
    have : IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj)) :=
      ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
    exact ⟨_, isZeroVertex_of_isEmpty (Z := Z) (CoherentNerve.vertexOf Z) rfl⟩
  · -- cofibres: the mapping cylinder
    obtain ⟨L, N, g', hg⟩ := exists_eq_edgeMap (SSet.yonedaEquiv.symm g.edge)
    obtain ⟨g', rfl⟩ := (moduleHom_bijective _ _).2 g'
    obtain ⟨K, P, i, q, h, e, r, hq, hr, hr'⟩ := SemifreeModule.exists_cylinder_quotient g'
    obtain ⟨z, hz, hpo, hpb, htop, -⟩ := exists_biCartesian_quotient (L := L)
      (K := (show (semifreeModules R).Obj from K))
      (P := (show (semifreeModules R).Obj from P)) hq
    refine ⟨z, hz, hpo, hpb, ?_⟩
    rw [htop, hg]
    refine CoherentNerve.exists_invertibleEdge_edgeMap (s := 𝟙 L)
      (t := moduleHom (M := (show (semifreeModules R).Obj from K)) r) ?_
      (CoherentNerve.invertsEdge_id L) (invertsEdge_moduleHom hr')
    rw [← moduleHom_comp, hr, Category.id_comp]
  · -- fibres: the fibre model
    obtain ⟨N, P, f', hf⟩ := exists_eq_edgeMap (SSet.yonedaEquiv.symm f.edge)
    obtain ⟨f', rfl⟩ := (moduleHom_bijective _ _).2 f'
    obtain ⟨L, K, h, e, hdeg, hδ, q, s, hinj, he, hrange, hqh, hqe, hdege, hs, hsq⟩ :=
      SemifreeModule.exists_fibreModel f'
    have hq : SemifreeModule.IsCellQuotient (SemifreeModule.mapBasis h hdeg hδ) q h e :=
      ⟨hinj, he, hrange, hdeg, hdege, SemifreeModule.mapBasis_gen h hdeg hδ, hqh, hqe⟩
    obtain ⟨z, hz, hpo, hpb, -, hright⟩ := exists_biCartesian_quotient
      (L := (show (semifreeModules R).Obj from L)) (K := (show (semifreeModules R).Obj from K))
      (P := P) hq
    refine ⟨z, hz, hpo, hpb, ?_⟩
    rw [hright, hf]
    obtain ⟨b, hb⟩ := CoherentNerve.exists_invertibleEdge_edgeMap (g := moduleHom f')
      (g' := moduleHom (M := (show (semifreeModules R).Obj from K)) (N := P) q)
      (s := moduleHom (N := (show (semifreeModules R).Obj from K)) s) (t := 𝟙 P)
      (by rw [Category.comp_id, ← moduleHom_comp, hsq]) (invertsEdge_moduleHom hs)
      (CoherentNerve.invertsEdge_id P)
    obtain ⟨I⟩ := hb
    let J : (b.ofEq rfl rfl).InvStruct := I.ofEq rfl
    exact ⟨J.inv, ⟨({ inv := b.ofEq rfl rfl, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩⟩

end

end FurtherNotions.PerfectStack
