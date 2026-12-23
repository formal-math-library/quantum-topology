import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationClasses

/-!
# The core of a coherent nerve

Let `C` be a simplicial category whose mapping objects are Kan complexes.  The components of the
mapping objects that are invertible in the coherent nerve form a simplicial subcategory, and the
coherent nerve of this subcategory is the core of the coherent nerve of `C`.

## Main definitions

* `CoherentNerve.equivalences C`: the simplicial subcategory of invertible morphisms.

## Main results

* `CoherentNerve.isIso_equivalencesToCore`: its coherent nerve is the core of that of `C`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite SSet InfinityCat

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Invertible

variable [Quasicategory (SimplicialNerve C)] {X Y Z : C}

/-- A morphism is invertible exactly when its class in the homotopy category is an isomorphism. -/
theorem isInvertibleEdge_nerveEdge_iff_isIso (f : X ⟶ Y) :
    IsInvertibleEdge (nerveEdge f) ↔
      IsIso (Truncated.HomotopyCategory.homMk (nerveEdge f).toTruncated) :=
  (isInvertibleEdge_iff_edge _).trans (SSet.isInvertibleEdge_iff_isIso_homMk _)

/-- The composite of invertible morphisms is invertible. -/
theorem isInvertibleEdge_nerveEdge_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsInvertibleEdge (nerveEdge f)) (hg : IsInvertibleEdge (nerveEdge g)) :
    IsInvertibleEdge (nerveEdge (f ≫ g)) := by
  rw [isInvertibleEdge_nerveEdge_iff_isIso] at hf hg ⊢
  rw [FurtherNotions.homMk_nerveEdge_comp]
  infer_instance

/-- A morphism is invertible if its composite with an invertible one is. -/
theorem isInvertibleEdge_nerveEdge_of_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsInvertibleEdge (nerveEdge g)) (hfg : IsInvertibleEdge (nerveEdge (f ≫ g))) :
    IsInvertibleEdge (nerveEdge f) := by
  rw [isInvertibleEdge_nerveEdge_iff_isIso] at hg hfg ⊢
  rw [FurtherNotions.homMk_nerveEdge_comp] at hfg
  exact IsIso.of_isIso_comp_right _ (Truncated.HomotopyCategory.homMk (nerveEdge g).toTruncated)

/-- Morphisms joined by an edge of the mapping object are invertible together. -/
theorem isInvertibleEdge_nerveEdge_iff_of_edge (e : (sHom X Y) _⦋1⦌) :
    IsInvertibleEdge (nerveEdge ((homEquiv' X Y).symm ((sHom X Y).δ 1 e))) ↔
      IsInvertibleEdge (nerveEdge ((homEquiv' X Y).symm ((sHom X Y).δ 0 e))) := by
  rw [isInvertibleEdge_nerveEdge_iff_isIso, isInvertibleEdge_nerveEdge_iff_isIso,
    (homMk_nerveEdge_eq_iff ((homEquiv' X Y).symm ((sHom X Y).δ 1 e))
      ((homEquiv' X Y).symm ((sHom X Y).δ 0 e))).2 ⟨e, ((homEquiv' X Y).apply_symm_apply _).symm,
        ((homEquiv' X Y).apply_symm_apply _).symm⟩]

end Invertible

variable (C) [∀ X Y : C, KanComplex (sHom X Y)]

/-- The simplicial subcategory of the morphisms that are invertible in the coherent nerve. -/
def equivalences : SimplicialSubcategory C C where
  obj X := X
  hom X Y := InfinityCat.fullSubcomplex (sHom X Y)
    {v | IsInvertibleEdge (nerveEdge ((homEquiv' X Y).symm v))}
  id_mem X v := by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    refine isInvertibleEdge_of_edge_eq ?_ (InfinityCat.isInvertibleEdge_id (objVertex X))
    refine (nerveEdge_id X).symm.trans (congrArg (fun k => (nerveEdge k).edge) ?_)
    exact ((Equiv.symm_apply_eq _).2 (ConcreteCategory.congr_hom ((sHom X X).map_id _) _)).symm
  comp_mem {X Y Z d a b} ha hb v := by
    change IsInvertibleEdge (nerveEdge ((homEquiv' X Z).symm _))
    rw [CoherentNerve.map_sHomComp]
    have h := isInvertibleEdge_nerveEdge_comp (ha v) (hb v)
    rwa [← (homEquiv' X Z).symm_apply_apply ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _),
      homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

instance (X Y : (equivalences C).Obj) : KanComplex (sHom X Y) :=
  have : KanComplex (sHom ((equivalences C).obj X) ((equivalences C).obj Y)) := inferInstance
  InfinityCat.kanComplex_fullSubcomplex _

variable {C}

/-- The vertices of the mapping objects of the subcategory are the invertible morphisms. -/
theorem mem_equivalences_hom_iff {X Y : C} (f : X ⟶ Y) :
    homEquiv' X Y f ∈ ((equivalences C).hom X Y).obj (op ⦋0⦌) ↔ IsInvertibleEdge (nerveEdge f) := by
  have h : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, (homEquiv' X Y).symm ((sHom X Y).map v.op (homEquiv' X Y f)) = f := by
    intro v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    exact (Equiv.symm_apply_eq _).2 (ConcreteCategory.congr_hom ((sHom X Y).map_id _) _)
  exact ⟨fun hf => h (𝟙 _) ▸ hf (𝟙 _), fun hf v => (congrArg (fun k =>
    IsInvertibleEdge (nerveEdge k)) (h v)).mpr hf⟩

/-- The inclusion of the invertible morphisms takes a morphism to itself. -/
theorem underlying_inclusion_map {X Y : (equivalences C).Obj} (f : X ⟶ Y) :
    (underlying (equivalences C).inclusion).map f = f.1 :=
  (underlying_map (equivalences C).inclusion f).trans ((homEquiv' _ _).symm_apply_eq.2
    (congrArg Subtype.val ((SSet.unitHomEquiv
      ((equivalences C).hom X Y : SSet.{v})).apply_symm_apply ⟨homEquiv' _ _ f.1, f.2⟩)))

section Simplices

variable {n : ℕ} (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The edge of a simplex of the coherent nerve from one vertex to another is that of the value on
the path without intermediate vertex. -/
theorem map_eq_nerveEdge (e : ⦋1⦌ ⟶ ⦋n⦌) :
    (SimplicialNerve C).map e.op S = (nerveEdge ((underlying S).map (edgePath
      (⟨e.toOrderHom 0⟩ : ULift.{v} (Fin (n + 1))) ⟨e.toOrderHom 1⟩
        (e.toOrderHom.monotone (Fin.zero_le 1))))).edge := by
  refine (eq_ofOrderFunctor_mk₁ ((SimplicialThickening.functor e.toOrderHom.uliftMap).comp SSet
    S)).trans (congrArg (fun k => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ k)) ?_)
  exact (underlying_comp_map _ _ _).trans
    (congrArg (underlying S).map (underlying_functor_map_edgePath _ _ _ _))

/-- A simplex of the core takes invertible values on all paths. -/
theorem isInvertibleEdge_of_mem_core (hS : S ∈ (core (SimplicialNerve C)).obj (op ⦋n⦌))
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1)))} (p : i ⟶ j) :
    IsInvertibleEdge (nerveEdge ((underlying S).map p)) := by
  have hij := SimplicialThickening.Path.le p
  have h₀ : IsInvertibleEdge (nerveEdge ((underlying S).map (edgePath i.as j.as hij))) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' ((SimplicialNerve C).map
      (SimplexCategory.mkOfLe i.as.down j.as.down hij).op S)) (map_eq_nerveEdge S _) (hS _)
  let q : edgePath i.as j.as hij ⟶ p := ⟨⟨⟨by
    rintro t (rfl | rfl)
    exacts [p.left, p.right]⟩⟩⟩
  have h := isInvertibleEdge_nerveEdge_iff_of_edge ((S.map i j).app _ (ComposableArrows.mk₁ q))
  have h1 : (homEquiv' _ _).symm ((sHom (S.obj i) (S.obj j)).δ 1
      ((S.map i j).app _ (ComposableArrows.mk₁ q))) =
        (underlying S).map (edgePath i.as j.as hij) := by
    rw [underlying_map]
    exact congrArg _ ((SSet.δ_naturality_apply (S.map i j) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)))
  have h0 : (homEquiv' _ _).symm ((sHom (S.obj i) (S.obj j)).δ 0
      ((S.map i j).app _ (ComposableArrows.mk₁ q))) = (underlying S).map p := by
    rw [underlying_map]
    exact congrArg _ ((SSet.δ_naturality_apply (S.map i j) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)))
  rw [h1, h0] at h
  exact h.1 h₀

end Simplices

variable (C)

/-- The coherent nerve of the invertible morphisms, in the core of the coherent nerve. -/
def equivalencesToCore : SimplicialNerve (equivalences C).Obj ⟶
    (core (SimplicialNerve C) : SSet.{max u v}) :=
  Subcomplex.lift (mapOfEnriched (equivalences C).inclusion) (by
    rintro d _ ⟨T, rfl⟩ e
    let T' : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (equivalences C).Obj := T
    refine isInvertibleEdge_of_edge_eq ?_ ((mem_equivalences_hom_iff _).1
      ((underlying T').map (edgePath ⟨e.toOrderHom 0⟩ ⟨e.toOrderHom 1⟩
        (e.toOrderHom.monotone (Fin.zero_le 1)))).2)
    refine Eq.symm ((map_eq_nerveEdge (T'.comp SSet (equivalences C).inclusion) e).trans ?_)
    rw [underlying_comp_map, underlying_inclusion_map]
    rfl)

instance isIso_equivalencesToCore : IsIso (equivalencesToCore C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ⟨fun T T' h => comp_injective
    (G := (equivalences C).inclusion) Function.injective_id (fun _ _ _ _ _ h => Subtype.ext h)
      (congrArg Subtype.val h), fun x => ?_⟩
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C :=
    x.1
  obtain ⟨T, hT⟩ := exists_comp_eq (G := (equivalences C).inclusion)
    (fun _ _ _ _ _ h => Subtype.ext h) S (fun a => S.obj ⟨a⟩) (fun _ => rfl) fun a b e s =>
      ⟨⟨(S.map ⟨a⟩ ⟨b⟩).app e s, fun v => by
        have h := isInvertibleEdge_of_mem_core S x.2 (((Chains a b).map v.op s).obj 0)
        rw [underlying_map] at h
        refine (congrArg (fun k => IsInvertibleEdge (nerveEdge ((homEquiv' _ _).symm k))) ?_).mpr h
        have hv : (Chains a b).map v.op s = homEquiv' _ _ (((Chains a b).map v.op s).obj 0) :=
          ComposableArrows.ext₀ rfl
        exact (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) v.op s).symm.trans
          (congrArg ((S.map ⟨a⟩ ⟨b⟩).app _) hv)⟩, rfl⟩
  exact ⟨T, Subtype.ext hT⟩

end CoherentNerve

end
