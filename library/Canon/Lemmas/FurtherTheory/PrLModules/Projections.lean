import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra

/-!
# Projections of families are coCartesian

In the operad of presentable infinity-categories a morphism of families over an inert map whose
operations are isomorphisms out of the members that are kept is strictly coCartesian, so its edge
is coCartesian (Lurie, *Higher algebra*, Proposition 4.8.1.3).

## Main results

* `FurtherTheory.isCoCartesianEdge_of_projections`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

namespace FurtherTheory

variable {X Y : PresentableFamily.subcategory.{w, u}.Obj}

/-- A morphism over an inert map whose operations are projections followed by isomorphisms is
strictly coCartesian. -/
theorem isStrictlyCoCartesian_of_projections (f : X ⟶ Y)
    (hα : ∀ j : Fin Y.1, ∃! i : Fin X.1, CatFamily.index f.1 i = some j)
    (e : ∀ (i : Fin X.1) (j : Fin Y.1), CatFamily.index f.1 i = some j →
      ((X.2 i).carrier ≅ (Y.2 j).carrier))
    (hop : ∀ (j : Fin Y.1) (i : {i // CatFamily.index f.1 i = some j}),
      CatFamily.operation f.1 j =
        piSSetProj (X := fun i : {i // CatFamily.index f.1 i = some j} => (X.2 i.1).carrier) i ≫
          (e i.1 j i.2).hom) :
    CoherentNerve.IsStrictlyCoCartesian Conjunction.index.{w, u} f := by
  intro Z β d x hx
  obtain ⟨⟨γ, s⟩, hs⟩ := x
  let α := CatFamily.index f.1
  obtain rfl : γ = CatFamily.compIndex α β := hx 0
  choose σ hσ using fun k => Conjunction.exists_index (f := α) (β := β) (k := k)
  let R : ∀ k, (PresentableFamily.toCatFamily Y).inputs β k ⟶
      (PresentableFamily.toCatFamily X).inputs (CatFamily.compIndex α β) k :=
    fun k => piSSetLift fun i => piSSetProj
      (X := fun p : {j // β j = some k} => (Y.2 p.1).carrier) (σ k i) ≫
        (e i.1 (σ k i).1 (hσ k i)).inv
  have hcore : ∀ k, (CatFamily.precompSimplices (R k) _).app d (s k).1 ∈ (core _).obj d :=
    fun k g => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom ((PresentableFamily.toCatFamily X).inputs
        (CatFamily.compIndex α β) k) ((PresentableFamily.toCatFamily Z).member k)).map g.op
          (s k).1)) rfl ((s k).2 g)).map (CatFamily.precompSimplices (R k) _))
    exact NatTrans.naturality_apply (CatFamily.precompSimplices (R k) _) g.op _
  let t : (CatFamily.mapObj (PresentableFamily.toCatFamily Y)
      (PresentableFamily.toCatFamily Z)).obj d := ⟨β, fun k => ⟨_, hcore k⟩⟩
  have hmem : t ∈ (PresentableFamily.subcategory.{w, u}.hom Y Z).obj d := by
    intro v k
    have hk := hs v k
    intro q y
    obtain ⟨i, hi, -⟩ := hα q.1
    obtain ⟨i', rfl⟩ : ∃ i', σ k i' = q := ⟨⟨i, by
      change (α i).bind β = some k
      rw [show α i = some q.1 from hi]
      exact q.2⟩, Subtype.ext (Option.some.inj ((hσ k _).symm.trans hi))⟩
    have hinj : Function.Injective (σ k) := fun a b h => Subtype.ext
      ((hα (σ k a).1).unique (hσ k a) (h ▸ hσ k b))
    let x' : ∀ i : {i // CatFamily.compIndex α β i = some k}, i ≠ i' → (X.2 i.1).carrier _⦋0⦌ :=
      fun i hi => (e i.1 (σ k i).1 (hσ k i)).inv.app _ (y (σ k i) fun h => hi (hinj h))
    have hR : piSSetInsert (σ k i') y ≫ R k = (e i'.1 (σ k i').1 (hσ k i')).inv ≫
        piSSetInsert (X := fun i : {i // CatFamily.compIndex α β i = some k} => (X.2 i.1).carrier)
          i' x' := by
      refine piSSet_hom_ext fun i => ?_
      refine ((Category.assoc _ _ _).trans ((congrArg (piSSetInsert (σ k i') y ≫ ·)
        (piSSetLift_proj _ i)).trans (Category.assoc _ _ _).symm)).trans
          (Eq.trans ?_ (Category.assoc _ _ _).symm)
      by_cases h : i = i'
      · subst h
        exact ((congrArg (· ≫ (e i.1 (σ k i).1 (hσ k i)).inv) (piSSetInsert_proj_self _ y)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
            (congrArg ((e i.1 (σ k i).1 (hσ k i)).inv ≫ ·) (piSSetInsert_proj_self
              (X := fun i : {i // CatFamily.compIndex α β i = some k} => (X.2 i.1).carrier) i
                _).symm)
      · exact ((congrArg (· ≫ (e i.1 (σ k i).1 (hσ k i)).inv)
            (piSSetInsert_proj_of_ne _ y fun h' => h (hinj h'))).trans
          ((SSet.const_comp _ _).trans (SSet.comp_const _ _).symm)).trans
            (congrArg ((e i'.1 (σ k i').1 (hσ k i')).inv ≫ ·) (piSSetInsert_proj_of_ne
              (X := fun i : {i // CatFamily.compIndex α β i = some k} => (X.2 i.1).carrier) i'
                x' h).symm)
    have hop' : CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily Y)
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op t)) k =
        R k ≫ CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily X)
          (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
            ⟨CatFamily.compIndex α β, s⟩)) k := by
      rfl
    rw [hop']
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily X)
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
          ⟨CatFamily.compIndex α β, s⟩)) k) hR).trans (Category.assoc _ _ _)))).mpr
      (PresentableObj.preservesSmallColimits_comp
        (have : IsIso (e i'.1 (σ k i').1 (hσ k i')).inv := Iso.isIso_inv _
         (isEquivalence_of_isIso (e i'.1 (σ k i').1 (hσ k i')).inv).preservesSmallColimits)
         (hk i' _))
  refine ⟨⟨t, hmem⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g z => ?_)
    refine congrArg (CatFamily.evalSimplex (s k).1 c g) (funext fun i => ?_)
    refine (congrArg (fun φ => (e i.1 (σ k i).1 (hσ k i)).inv.app c
      (φ.app c ((CatFamily.restrictInputs (PresentableFamily.toCatFamily X) α β k
        (σ k i)).app c z))) (hop (σ k i).1 ⟨i.1, hσ k i⟩)).trans ?_
    exact ConcreteCategory.congr_hom (congr_app (e i.1 (σ k i).1 (hσ k i)).hom_inv_id c) _
  · rintro ⟨⟨β', t'⟩, ht'⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := hβ 0
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g y => ?_)
    have h := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ht)).2) k
    refine Eq.trans ?_ (congrArg (fun r => CatFamily.evalSimplex r.1 c g ((R k).app c y)) h)
    refine congrArg (CatFamily.evalSimplex (t' k).1 c g) (funext fun p => ?_)
    obtain ⟨i, hi, -⟩ := hα p.1
    refine Eq.trans ?_ (congrArg (fun φ => φ.app c ((CatFamily.restrictInputs
      (PresentableFamily.toCatFamily X) α β' k p).app c ((R k).app c y)))
        (hop p.1 ⟨i, hi⟩)).symm
    have key : ∀ (p' : {j // β' j = some k}) (h' : α i = some p'.1), p' = p →
        (e i p.1 hi).hom.app c ((e i p'.1 h').inv.app c (y p')) = y p := by
      intro p' h' hp
      subst hp
      exact ConcreteCategory.congr_hom (congr_app (e i p'.1 h').inv_hom_id c) _
    let i₀ : {i // CatFamily.compIndex α β' i = some k} := ⟨i, by
      change (α i).bind β' = some k
      rw [show α i = some p.1 from hi]
      exact p.2⟩
    exact (key (σ k i₀) (hσ k i₀) (Subtype.ext (Option.some.inj
      ((hσ k i₀).symm.trans hi)))).symm

/-- The edge of a morphism of families over an inert map whose operations are projections
followed by isomorphisms is coCartesian. -/
theorem isCoCartesianEdge_of_projections (f : X ⟶ Y)
    (hα : ∀ j : Fin Y.1, ∃! i : Fin X.1, CatFamily.index f.1 i = some j)
    (e : ∀ (i : Fin X.1) (j : Fin Y.1), CatFamily.index f.1 i = some j →
      ((X.2 i).carrier ≅ (Y.2 j).carrier))
    (hop : ∀ (j : Fin Y.1) (i : {i // CatFamily.index f.1 i = some j}),
      CatFamily.operation f.1 j =
        piSSetProj (X := fun i : {i // CatFamily.index f.1 i = some j} => (X.2 i.1).carrier) i ≫
          (e i.1 j i.2).hom) :
    IsCoCartesianEdge PrLTensor.proj.{w, u}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _
        (ComposableArrows.mk₁ f)) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ Conjunction.index
    Conjunction.isConstantOnEdges_index PrLTensor.proj.{w, u} Conjunction.proj_app f
    (isStrictlyCoCartesian_of_projections f hα e hop)

end FurtherTheory
