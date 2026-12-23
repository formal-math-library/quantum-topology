import Canon.AlgebraicTopology.SimplicialCategory.Rigidification
import Canon.Lemmas.FurtherNotions.YonedaRigid.FreeHomotopies

/-!
# The simplicial category of a small simplicial set is free

The simplicial category `ℭ[K]` of a small simplicial set `K` is free for maps to the coherent nerves
of small simplicial categories.  It is free for large ones too: a map from `K` has few values, and
they span a small simplicial category.

## Main definitions and results

* `FurtherNotions.YonedaRigid.Reindexed`: the simplicial category of a family of objects.
* `FurtherNotions.YonedaRigid.Large`: a simplicial category with its objects in a larger universe.
* `FurtherNotions.YonedaRigid.toNerve`: the map adjoint to a simplicial functor on `ℭ[K]`.
* `FurtherNotions.YonedaRigid.largeUnit`, `FurtherNotions.YonedaRigid.isFree_largeUnit`: the map from `K` to
  the coherent nerve of `ℭ[K]` is free.
-/

universe t v u w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace FurtherNotions.YonedaRigid

section

variable {E : Type u} {S : Type t}

/-- The objects of a category, indexed by a map. -/
structure Reindexed (o : S → E) : Type t where
  /-- The index. -/
  index : S

namespace Reindexed

variable [Category.{v} E] [SimplicialCategory E] (o : S → E)

/-- The maps between two indices are those between the objects. -/
instance : Category.{v} (Reindexed o) where
  Hom a b := o a.index ⟶ o b.index
  id a := 𝟙 (o a.index)
  comp f g := f ≫ g

/-- The mapping objects between two indices are those between the objects. -/
instance : SimplicialCategory (Reindexed o) where
  Hom a b := o a.index ⟶[SSet.{v}] o b.index
  id a := eId SSet.{v} (o a.index)
  comp a b c := eComp SSet.{v} (o a.index) (o b.index) (o c.index)
  id_comp a b := e_id_comp SSet.{v} (o a.index) (o b.index)
  comp_id a b := e_comp_id SSet.{v} (o a.index) (o b.index)
  assoc a b c d := e_assoc SSet.{v} (o a.index) (o b.index) (o c.index) (o d.index)
  homEquiv {a b} := eHomEquiv SSet.{v} (X := o a.index) (Y := o b.index)
  homEquiv_id a := eHomEquiv_id SSet.{v} (o a.index)
  homEquiv_comp f g := eHomEquiv_comp SSet.{v} (C := E) f g

/-- The simplicial functor that sends an index to its object. -/
def value : EnrichedFunctor SSet.{v} (Reindexed o) E where
  obj a := o a.index
  map _ _ := 𝟙 _
  map_id _ := by rw [Category.comp_id]; rfl
  map_comp _ _ _ := by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl

variable {o} {T : Type w} [Category.{v} T] [SimplicialCategory T]

/-- A simplicial functor whose values are indexed is one to the indices. -/
theorem exists_comp_value (G : EnrichedFunctor SSet.{v} T E) (h : ∀ t, ∃ s, o s = G.obj t) :
    ∃ G' : EnrichedFunctor SSet.{v} T (Reindexed o), G'.comp SSet.{v} (value o) = G := by
  choose k hk using h
  obtain ⟨obj, map, h₁, h₂⟩ := G
  obtain rfl : (fun t => o (k t)) = obj := funext hk
  exact ⟨⟨fun t => ⟨k t⟩, map, h₁, h₂⟩, EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun s t =>
    (Category.comp_id _).trans (Category.comp_id (map s t))⟩

/-- If different indices have different objects, a simplicial functor to the indices is determined
by its values. -/
theorem comp_value_injective (ho : Function.Injective o) :
    Function.Injective fun G : EnrichedFunctor SSet.{v} T (Reindexed o) =>
      G.comp SSet.{v} (value o) := by
  rintro ⟨obj, map, h₁, h₂⟩ ⟨obj', map', h₁', h₂'⟩ h
  obtain ⟨hobj, hmap⟩ := EnrichedFunctor.mk.inj h
  obtain rfl : obj = obj' := funext fun t =>
    congrArg Reindexed.mk (ho (congrFun hobj t))
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun s t => ?_
  rw [eqToHom_refl, Category.comp_id]
  have h := congrFun (congrFun (eq_of_heq hmap) s) t
  exact (Category.comp_id (map s t)).symm.trans (h.trans (Category.comp_id (map' s t)))

end Reindexed

end

section

variable (C : Type w) [Category.{w} C] [SimplicialCategory C]

/-- A simplicial category with its objects in a larger universe. -/
abbrev Large : Type (w + 1) :=
  Reindexed (ULift.down : ULift.{w + 1} C → C)

/-- The simplicial functor to the larger universe. -/
def raise : EnrichedFunctor SSet.{w} C (Large C) where
  obj x := ⟨⟨x⟩⟩
  map _ _ := 𝟙 _
  map_id _ := by rw [Category.comp_id]; rfl
  map_comp _ _ _ := by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl

end

variable {K : SSet.{w}} (R : Rigidification K)

/-- The map from a small simplicial set to the coherent nerve of a large simplicial category that is
adjoint to a simplicial functor on `ℭ[K]`. -/
def toNerve {E : Type (w + 1)} [Category.{w} E] [SimplicialCategory E]
    (F : EnrichedFunctor SSet.{w} R.carrier E) :
    uliftFunctor.{w + 1, w}.obj K ⟶ SimplicialNerve E where
  app d := ↾fun s => (R.unit.app d s.down).comp SSet.{w} F
  naturality d d' θ := by
    ext s
    exact congrArg (fun z : EnrichedFunctor SSet.{w} _ R.carrier => z.comp SSet.{w} F)
      (NatTrans.naturality_apply R.unit θ s.down)

/-- The map from a small simplicial set to the coherent nerve of its simplicial category, in a
larger universe. -/
def largeUnit : uliftFunctor.{w + 1, w}.obj K ⟶ SimplicialNerve (Large R.carrier) :=
  toNerve R (raise R.carrier)

/-- Every map to a coherent nerve takes the simplices to simplicial functors with values at its
vertices. -/
theorem exists_vertex_obj_eq {E : Type (w + 1)} [Category.{w} E] [SimplicialCategory E]
    (f : uliftFunctor.{w + 1, w}.obj K ⟶ SimplicialNerve E) {d : SimplexCategoryᵒᵖ} (s : K.obj d)
    (t : SimplicialThickening (ULift.{w} (Fin (d.unop.len + 1)))) :
    ∃ k : K _⦋0⦌, (show EnrichedFunctor SSet.{w} (SimplicialThickening (ULift.{w} (Fin 1))) E from
      f.app _ ⟨k⟩).obj ⟨⟨0⟩⟩ = (show EnrichedFunctor SSet.{w} _ E from f.app d ⟨s⟩).obj t :=
  let θ := (SimplexCategory.const ⦋0⦌ d.unop t.as.down).op
  ⟨K.map θ s, congrArg
    (fun z : EnrichedFunctor SSet.{w} (SimplicialThickening (ULift.{w} (Fin 1))) E => z.obj ⟨⟨0⟩⟩)
    (NatTrans.naturality_apply f θ ⟨s⟩)⟩

/-- A map to a coherent nerve comes from one to a small family of objects with all its values. -/
theorem exists_map_comp_value {E : Type (w + 1)} [Category.{w} E] [SimplicialCategory E]
    (f : uliftFunctor.{w + 1, w}.obj K ⟶ SimplicialNerve E) {S : Type w} {o : S → E}
    (ho : Function.Injective o) (h : ∀ k : K _⦋0⦌, ∃ s, o s = (show EnrichedFunctor SSet.{w}
      (SimplicialThickening (ULift.{w} (Fin 1))) E from f.app _ ⟨k⟩).obj ⟨⟨0⟩⟩) :
    ∃ q : K ⟶ SimplicialNerve (Reindexed o), ∀ (d : SimplexCategoryᵒᵖ) (s : K.obj d),
      (q.app d s).comp SSet.{w} (Reindexed.value o) = f.app d ⟨s⟩ := by
  choose q hq using fun (d : SimplexCategoryᵒᵖ) (s : K.obj d) =>
    Reindexed.exists_comp_value (o := o)
      (show EnrichedFunctor SSet.{w} (SimplicialThickening (ULift.{w} (Fin (d.unop.len + 1)))) E
        from f.app d ⟨s⟩) fun t => by
      obtain ⟨k, hk⟩ := exists_vertex_obj_eq f s t
      exact hk ▸ h k
  refine ⟨⟨fun d => ↾q d, fun d d' g => ConcreteCategory.hom_ext _ _ fun s =>
    Reindexed.comp_value_injective ho ?_⟩, hq⟩
  refine (hq d' (K.map g s)).trans ((NatTrans.naturality_apply f g ⟨s⟩).trans ?_)
  exact congrArg ((SimplicialNerve E).map g) (hq d s).symm

section

variable {A B : Type w} [Category.{w} A] [SimplicialCategory A] [Category.{w} B]
  [SimplicialCategory B] {E : Type u} [Category.{w} E] [SimplicialCategory E] {T : Type t}
  [Category.{w} T] [SimplicialCategory T]

/-- Passing to the larger universe and back does not change a composite. -/
theorem comp_raise_comp_value (P : EnrichedFunctor SSet.{w} T A) (Q : EnrichedFunctor SSet.{w} A B)
    (V : EnrichedFunctor SSet.{w} B E) :
    (P.comp SSet.{w} (raise A)).comp SSet.{w}
      (((Reindexed.value _).comp SSet.{w} Q).comp SSet.{w} V) =
        (P.comp SSet.{w} Q).comp SSet.{w} V :=
  enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- A simplicial functor out of the larger universe is determined by its values. -/
theorem raise_comp_injective : Function.Injective fun F : EnrichedFunctor SSet.{w} (Large A) E =>
    (raise A).comp SSet.{w} F := by
  rintro ⟨obj, map, h₁, h₂⟩ ⟨obj', map', h₁', h₂'⟩ h
  obtain ⟨hobj, hmap⟩ := EnrichedFunctor.mk.inj h
  obtain rfl : obj = obj' := funext fun x => congrFun hobj x.index.down
  refine EnrichedFunctor.ext SSet.{w} (fun _ => rfl) fun s t => ?_
  rw [eqToHom_refl, Category.comp_id]
  have h := congrFun (congrFun (eq_of_heq hmap) s.index.down) t.index.down
  exact (Category.id_comp (map s t)).symm.trans (h.trans (Category.id_comp (map' s t)))

end

/-- **The simplicial category of a small simplicial set is free**, also for large targets. -/
theorem isFree_largeUnit : IsFree (largeUnit R) := by
  intro E _ _ f
  refine existsUnique_of_exists_of_unique ?_ fun F F' hF hF' => raise_comp_injective ?_
  · let v : K _⦋0⦌ → E := fun k => (show EnrichedFunctor SSet.{w}
      (SimplicialThickening (ULift.{w} (Fin 1))) E from f.app _ ⟨k⟩).obj ⟨⟨0⟩⟩
    let o : Shrink.{w} (Set.range v) → E := fun s => ((equivShrink _).symm s).1
    have ho : Function.Injective o := Subtype.val_injective.comp (equivShrink _).symm.injective
    obtain ⟨q, hq⟩ := exists_map_comp_value f ho fun k =>
      ⟨equivShrink _ ⟨v k, k, rfl⟩, congrArg Subtype.val ((equivShrink _).symm_apply_apply _)⟩
    refine ⟨((Reindexed.value _).comp SSet.{w} (R.desc q)).comp SSet.{w} (Reindexed.value o),
      NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)⟩
    refine (comp_raise_comp_value (R.unit.app d s.down) (R.desc q) (Reindexed.value o)).trans ?_
    exact (congrArg (fun z : EnrichedFunctor SSet.{w} _ (Reindexed o) =>
      z.comp SSet.{w} (Reindexed.value o)) (R.fac q d s.down)).trans (hq d s.down)
  · let v : R.carrier ⊕ R.carrier → E := Sum.elim (fun x => F.obj ⟨⟨x⟩⟩) fun x => F'.obj ⟨⟨x⟩⟩
    let o : Shrink.{w} (Set.range v) → E := fun s => ((equivShrink _).symm s).1
    have ho : Function.Injective o := Subtype.val_injective.comp (equivShrink _).symm.injective
    have hv : ∀ x, ∃ s, o s = v x := fun x =>
      ⟨equivShrink _ ⟨v x, x, rfl⟩, congrArg Subtype.val ((equivShrink _).symm_apply_apply _)⟩
    obtain ⟨G, hG⟩ := Reindexed.exists_comp_value (o := o) ((raise _).comp SSet.{w} F) fun x =>
      hv (.inl x)
    obtain ⟨G', hG'⟩ := Reindexed.exists_comp_value (o := o) ((raise _).comp SSet.{w} F') fun x =>
      hv (.inr x)
    refine hG.symm.trans (Eq.trans ?_ hG')
    have h : G = G' := (R.uniq (R.unit ≫ mapOfEnriched G) G fun _ _ => rfl).trans
      (R.uniq _ G' fun d s => Reindexed.comp_value_injective ho ?_).symm
    · rw [h]
    · have key : ∀ {G : EnrichedFunctor SSet.{w} R.carrier (Reindexed o)}
          {F : EnrichedFunctor SSet.{w} (Large R.carrier) E},
          G.comp SSet.{w} (Reindexed.value o) = (raise _).comp SSet.{w} F →
          largeUnit R ≫ mapOfEnriched F = f →
          ((R.unit.app d s).comp SSet.{w} G).comp SSet.{w} (Reindexed.value o) = f.app d ⟨s⟩ := by
        rintro G F h rfl
        refine Eq.trans (?_ : _ = (R.unit.app d s).comp SSet.{w} (G.comp SSet.{w}
          (Reindexed.value o))) ?_
        · exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
        · rw [h]
          exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
      exact (key hG' hF').trans (key hG hF).symm

end FurtherNotions.YonedaRigid
