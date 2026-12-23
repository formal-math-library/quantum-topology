/-
Simplices of the operadic nerve with given simplices of members.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSimplex
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSum

/-!
# Simplices of families with given simplices of members

Simplicial functors `τ i` over the pointed set `⟨1⟩`, for `i < m`, from the simplicial
thickening of a linear order to the simplicial category of finite families of objects of a
topological category are the simplicial functors of the members of a simplicial functor over
the pointed set `⟨m⟩` (`OperadicNerve.exists_memberSimplex_eq`).
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- The index map of a morphism of families that comes from an equality of families is the
identification of the index sets. -/
theorem index_eqToHom_apply {x y : Fam U hC} (h : x = y) (i : Fin x.1) :
    Hom.index (eqToHom h) i = some (Fin.cast (congrArg Sigma.fst h) i) := by
  subst h
  rfl

/-- A family with one member is the one-member family of this member. -/
theorem eq_singleObj_of_fst_eq_one (x : Fam U hC) (h : x.1 = 1) :
    x = singleObj U hC (x.2 (Fin.cast h.symm 0)) := by
  obtain ⟨k, M⟩ := x
  obtain rfl : k = 1 := h
  exact congrArg (Sigma.mk 1) (funext fun j => congrArg M (Subsingleton.elim _ _))

/-- Two simplices of the mapping object between two families with `m` members, all of whose
morphisms have the identity as index map, are equal as soon as they induce the same simplices
between the one-member families of the members of index `i`, for every `i`. -/
theorem sHom_ext_of_memberIncl_memberHom {m : ℕ} {d : SimplexCategoryᵒᵖ}
    {X Y : Fin m → C} (W W' : (sHom (ofFn U hC X) (ofFn U hC Y)).obj d)
    (hW : ∀ t i, Hom.index (simplexMap W t) i = some i)
    (hW' : ∀ t i, Hom.index (simplexMap W' t) i = some i)
    (h : ∀ i, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn U hC X) i) d)
        (CoherentNerve.sComp W (CoherentNerve.constSimplex (memberHom (ofFn U hC Y) i) d)) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn U hC X) i) d)
        (CoherentNerve.sComp W' (CoherentNerve.constSimplex (memberHom (ofFn U hC Y) i) d))) :
    W = W' := by
  refine sHom_ext_memberHom W W' fun j => ?_
  have a := sComp_memberHom_absorb W j j fun t i => by
    rw [hW t i]
    exact Option.some_inj
  have a' := sComp_memberHom_absorb W' j j fun t i => by
    rw [hW' t i]
    exact Option.some_inj
  rw [← a, ← a', ← CoherentNerve.sComp_constSimplex, CoherentNerve.sComp_assoc,
    CoherentNerve.sComp_assoc, h j]

end Fam

variable {m : ℕ} {J : Type u} [LinearOrder J]

/-- A simplicial functor over the pointed set `⟨1⟩` is the simplicial functor of a coherent
diagram of one-member families all of whose morphisms have the identity as index map. -/
theorem exists_diagram_singleObj_of_isOver
    (τ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC))
    (hτ : IsOver 1 τ) :
    ∃ (X : J → C) (D : CoherentNerve.Diagram fun a => Fam.singleObj U hC (X a)),
      (∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
        (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (j : Fin 1),
        Fam.Hom.index (Fam.simplexMap (D.app a b d v) t) j = some j) ∧ D.toFunctor = τ := by
  have hobj : ∀ a, Fam.singleObj U hC ((τ.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0)) =
      τ.obj ⟨a⟩ :=
    fun a => (Fam.eq_singleObj_of_fst_eq_one _ (hτ.card a)).symm
  let R : CoherentNerve.RetractData τ :=
    { obj := fun a => Fam.singleObj U hC ((τ.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0))
      incl := fun a => eqToHom (hobj a)
      proj := fun a => eqToHom (hobj a).symm
      incl_proj := fun a => by rw [eqToHom_trans, eqToHom_refl]
      absorb := fun a b d v => by
        rw [eqToHom_trans, eqToHom_refl, CoherentNerve.constSimplex_id,
          CoherentNerve.sId_comp] }
  refine ⟨_, R.diagram, fun a b d v t j => ?_,
    R.functor_eq_self hobj (fun _ => rfl) (fun _ => rfl)⟩
  change Fam.Hom.index (Fam.simplexMap (CoherentNerve.sComp
    (CoherentNerve.constSimplex (eqToHom (hobj a)) d) (CoherentNerve.sComp
      ((τ.map ⟨a⟩ ⟨b⟩).app d v) (CoherentNerve.constSimplex (eqToHom (hobj b).symm) d))) t) j = _
  rw [Fam.simplexMap_sComp, Fam.simplexMap_sComp, Fam.simplexMap_constSimplex,
    Fam.simplexMap_constSimplex, Fam.Hom.index_comp, Fam.index_eqToHom_apply, Option.bind_some,
    Fam.Hom.index_comp, hτ.index a b d v t, Option.bind_some, Fam.index_eqToHom_apply]
  exact congrArg some (Subsingleton.elim _ _)

/-- Coherent diagrams `D i`, for `i < m`, of one-member families, all of whose morphisms have
the identity as index map, are induced by a coherent diagram of the families of the `m`
members all of whose morphisms have the identity as index map. -/
theorem exists_diagram_ofFn_of_members (X : Fin m → J → C)
    (D : ∀ i, CoherentNerve.Diagram fun a => Fam.singleObj U hC (X i a))
    (hD : ∀ (i : Fin m) (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
      (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (j : Fin 1),
      Fam.Hom.index (Fam.simplexMap ((D i).app a b d v) t) j = some j) :
    ∃ E : CoherentNerve.Diagram fun a => Fam.ofFn U hC fun i => X i a,
      (∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
        (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (i : Fin m),
        Fam.Hom.index (Fam.simplexMap (E.app a b d v) t) i = some i) ∧
      ∀ (i : Fin m) (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d),
        CoherentNerve.sComp
          (CoherentNerve.constSimplex (Fam.memberIncl (Fam.ofFn U hC fun i => X i a) i) d)
          (CoherentNerve.sComp (E.app a b d v)
            (CoherentNerve.constSimplex (Fam.memberHom (Fam.ofFn U hC fun i => X i b) i) d)) =
          (D i).app a b d v := by
  choose W hW1 hW2 using fun (a b : J) (d : SimplexCategoryᵒᵖ)
      (v : (CoherentNerve.Chains a b).obj d) =>
    Fam.exists_sHom_of_members (U := U) (hC := hC) (fun i => X i a) (fun i => X i b)
      (fun i => (D i).app a b d v) (fun i t j => hD i a b d v t j)
  refine ⟨⟨W, ?_, ?_, ?_⟩, hW1, fun i a b d v => hW2 a b d v i⟩
  · intro a b d d' θ s
    refine Fam.sHom_ext_of_memberIncl_memberHom _ _ (hW1 a b d' _)
      (fun t i => hW1 a b d s (stdSimplex.map θ.unop t) i) fun i => ?_
    rw [hW2, (D i).app_map, ← hW2 a b d s i, CoherentNerve.sComp_map, CoherentNerve.sComp_map,
      CoherentNerve.map_constSimplex, CoherentNerve.map_constSimplex]
  · intro a d
    refine Fam.sHom_ext_of_memberIncl_memberHom _ _ (hW1 a a d _) (fun t i => ?_) fun i => ?_
    · rw [← CoherentNerve.constSimplex_id, Fam.simplexMap_constSimplex]
      rfl
    · rw [hW2, (D i).app_id, CoherentNerve.sId_comp, CoherentNerve.sComp_constSimplex,
        Fam.memberIncl_comp_memberHom, CoherentNerve.constSimplex_id]
  · intro a c b d s t
    refine Fam.sHom_ext_of_memberIncl_memberHom _ _ (hW1 a b d _) (fun t' i => ?_) fun i => ?_
    · rw [Fam.simplexMap_sComp, Fam.Hom.index_comp, hW1, Option.bind_some, hW1]
    · have ab := Fam.sComp_memberHom_absorb (W c b d t) i i fun t' k => by
        rw [hW1 c b d t t' k]
        exact Option.some_inj
      rw [hW2, (D i).app_comp, ← hW2 a c d s i, ← hW2 c b d t i]
      conv_rhs => rw [CoherentNerve.sComp_assoc (W a c d s), ← ab,
        ← CoherentNerve.sComp_constSimplex]
      simp only [CoherentNerve.sComp_assoc]

/-- The simplicial functor of a coherent diagram of families with `m` members all of whose
morphisms have the identity as index map lies over the pointed set `⟨m⟩`. -/
theorem isOver_toFunctor_ofFn {X : Fin m → J → C}
    (E : CoherentNerve.Diagram fun a => Fam.ofFn U hC fun i => X i a)
    (hE : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
      (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (i : Fin m),
      Fam.Hom.index (Fam.simplexMap (E.app a b d v) t) i = some i) :
    IsOver m E.toFunctor :=
  ⟨fun _ => rfl, fun a b d v t i => hE a b d v t i⟩

/-- Simplicial functors `τ i` over the pointed set `⟨1⟩`, for `i < m`, are the simplicial
functors of members of a simplicial functor over the pointed set `⟨m⟩`. -/
theorem exists_memberSimplex_eq
    (τ : Fin m → EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC))
    (hτ : ∀ i, IsOver 1 (τ i)) :
    ∃ (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC))
      (hσ : IsOver m σ), ∀ i, memberSimplex hσ i = τ i := by
  choose X D hD hDτ using fun i => exists_diagram_singleObj_of_isOver (τ i) (hτ i)
  obtain ⟨E, hE1, hE2⟩ := exists_diagram_ofFn_of_members X D hD
  refine ⟨E.toFunctor, isOver_toFunctor_ofFn E hE1, fun i => ?_⟩
  rw [← hDτ i]
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun a b => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  exact hE2 i a.as b.as d v

end OperadicNerve

end InfinityCat
