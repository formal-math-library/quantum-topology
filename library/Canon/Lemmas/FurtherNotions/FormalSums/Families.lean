import Canon.Lemmas.FurtherNotions.FreeSimplicialGroup
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Basic
import Canon.Lemmas.FurtherNotions.SpacesInCat

/-!
# Formal sums of simplices turn disjoint unions into products

The formal sums of the simplices of the members of a finite family of spaces are a finite family of
infinity-categories.  A morphism of families of spaces, which sends some of the members to members
of the target, adds up the images of formal sums: this is a functor from spaces under disjoint union
to infinity-categories under product.

## Main definitions

* `FurtherNotions.FormalSums.ofFamilies`: the functor.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

namespace FurtherNotions.FormalSums

open InfinityCat

variable {d d' : SimplexCategoryᵒᵖ} {X Y Z : ObjectFam Kan.{0}}

/-- The formal sums of the simplices of a space, as an infinity-category. -/
def sums (K : Kan.{0}) : CatObj.{0} :=
  SpacesInCat.kanToCat.obj (freeKan.obj K.obj)

/-- The formal sums of the simplices of the members of a family. -/
def sumsFam (X : ObjectFam Kan.{0}) : CatFamily.{0} :=
  ⟨X.card, fun i => sums (X.mem i)⟩

/-- The simplex of maps to the member to which a part sends. -/
def mapTo {i : Fin X.card} {j : Fin Y.card} (p : ObjectFam.Part X Y i d)
    (h : Option.map Sigma.fst p = some j) : (sHom (X.mem i) (Y.mem j)).obj d :=
  match p, h with
  | some q, h => Option.some.inj h ▸ q.2

/-- A part that goes to the member `j` is given by its map to that member. -/
theorem eq_some_mapTo {i : Fin X.card} {j : Fin Y.card} (p : ObjectFam.Part X Y i d)
    (h : Option.map Sigma.fst p = some j) : p = some ⟨j, mapTo p h⟩ := by
  obtain _ | ⟨k, x⟩ := p
  · cases h
  · obtain rfl : k = j := Option.some.inj h
    rfl

/-- The map to the member `j` can be read off the part. -/
theorem mapTo_eq {i : Fin X.card} {j : Fin Y.card} {p : ObjectFam.Part X Y i d}
    (h : Option.map Sigma.fst p = some j) {x : (sHom (X.mem i) (Y.mem j)).obj d}
    (hx : p = some ⟨j, x⟩) : mapTo p h = x :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj ((eq_some_mapTo p h).symm.trans hx))).2

/-- The images of formal sums, added up. -/
def addImages (f : (sHom X Y).obj d) (j : Fin Y.card) (c : SimplexCategoryᵒᵖ) (φ : d ⟶ c)
    (x : ∀ i : {i // ObjectFam.index f i = some j}, (X.mem i.1).obj.obj c →₀ ℤ) :
    (Y.mem j).obj.obj c →₀ ℤ :=
  ∑ i, Finsupp.mapDomain ((mapTo _ i.2).app c φ) (x i)

/-- The images of formal sums are compatible with the simplicial operators. -/
theorem addImages_map (f : (sHom X Y).obj d) (j : Fin Y.card) {c c' : SimplexCategoryᵒᵖ}
    (a : c ⟶ c') (φ : d ⟶ c)
    (x : ∀ i : {i // ObjectFam.index f i = some j}, (X.mem i.1).obj.obj c →₀ ℤ) :
    addImages f j c' (φ ≫ a) (fun i => (x i).mapDomain ((X.mem i.1).obj.map a)) =
      (addImages f j c φ x).mapDomain ((Y.mem j).obj.map a) := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (map_sum (Finsupp.mapDomain.addMonoidHom ((Y.mem j).obj.map a)) _ _).symm
  refine Finsupp.mapDomain_comp.symm.trans (Eq.trans ?_ Finsupp.mapDomain_comp)
  exact congrArg (fun g => Finsupp.mapDomain g (x i))
    (funext (ConcreteCategory.congr_hom ((mapTo _ i.2).naturality a φ)))

/-- The operation with index `j` that a simplex of morphisms of families gives. -/
def operation (f : (sHom X Y).obj d) (j : Fin Y.card) :
    (sHom ((sumsFam X).inputs (ObjectFam.index f) j) ((sumsFam Y).member j)).obj d where
  app c φ := ↾fun x => addImages f j c φ x
  naturality a φ := ConcreteCategory.hom_ext _ _ fun x => addImages_map f j a φ x

/-- The operation of a map of families lies in the core: its target is a Kan complex. -/
theorem operation_mem_core (f : (sHom X Y).obj d) (j : Fin Y.card) :
    operation f j ∈ (core (sHom ((sumsFam X).inputs (ObjectFam.index f) j)
      ((sumsFam Y).member j))).obj d := fun e => by
  have : SSet.KanComplex ((sumsFam Y).member j) := (freeKan.obj (Y.mem j).obj).property
  have : SSet.KanComplex (sHom ((sumsFam X).inputs (ObjectFam.index f) j)
    ((sumsFam Y).member j)) := inferInstanceAs (SSet.KanComplex ((ihom _).obj _))
  exact isInvertibleEdge_of_kanComplex _

/-- The simplex of morphisms of families of formal sums that a simplex of morphisms of families of
spaces gives. -/
def sumsMap (f : (sHom X Y).obj d) : (CatFamily.mapObj (sumsFam X) (sumsFam Y)).obj d :=
  ⟨ObjectFam.index f, fun j => ⟨operation f j, operation_mem_core f j⟩⟩

/-- Formal sums are added up in the same way by simplices that do the same with the members. -/
theorem addImages_congr {f : (sHom X Y).obj d} {g : (sHom X Y).obj d'}
    (h : ObjectFam.index f = ObjectFam.index g) {j : Fin Y.card} {c : SimplexCategoryᵒᵖ}
    {φ : d ⟶ c} {ψ : d' ⟶ c}
    (hfg : ∀ i (hi : ObjectFam.index f i = some j), (mapTo _ hi).app c φ =
      (mapTo _ ((congrFun h i).symm.trans hi)).app c ψ)
    (x : ∀ i : {i // ObjectFam.index g i = some j}, (X.mem i.1).obj.obj c →₀ ℤ) :
    addImages f j c φ (fun i => x ⟨i.1, (congrFun h i).symm.trans i.2⟩) = addImages g j c ψ x :=
  Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => by rw [h]) _ _ fun i =>
    congrArg (fun k => Finsupp.mapDomain k.hom _) (hfg i.1 i.2)

/-- The map to a member of a composite. -/
theorem mapTo_sComp (f : (sHom X Y).obj d) (g : (sHom Y Z).obj d) {i : Fin X.card}
    {j : Fin Y.card} {k : Fin Z.card} (hf : ObjectFam.index f i = some j)
    (hg : ObjectFam.index g j = some k) (h : ObjectFam.index (CoherentNerve.sComp f g) i = some k) :
    mapTo _ h = CoherentNerve.sComp (mapTo _ hf) (mapTo _ hg) :=
  mapTo_eq h ((ObjectFam.sComp_apply g (eq_some_mapTo _ hf)).trans
    (congrArg (Option.map _) (eq_some_mapTo _ hg)))

/-- Formal sums are added up in two steps for a composite. -/
theorem addImages_sComp (f : (sHom X Y).obj d) (g : (sHom Y Z).obj d) {k : Fin Z.card}
    {c : SimplexCategoryᵒᵖ} (φ : d ⟶ c) (x : ∀ i : {i // CatFamily.compIndex (ObjectFam.index f)
      (ObjectFam.index g) i = some k}, (X.mem i.1).obj.obj c →₀ ℤ) :
    addImages (CoherentNerve.sComp f g) k c φ
        (fun i => x ⟨i.1, (ObjectFam.index_sComp f g i).symm.trans i.2⟩) =
      addImages g k c φ fun p => addImages f p.1 c φ fun i =>
        x ⟨i.1, (congrArg (fun o => o.bind (ObjectFam.index g)) i.2).trans p.2⟩ := by
  have hx (q : Σ p : {p // ObjectFam.index g p = some k}, {i // ObjectFam.index f i = some p.1}) :
      CatFamily.compIndex (ObjectFam.index f) (ObjectFam.index g) q.2.1 = some k :=
    (congrArg (fun o => o.bind (ObjectFam.index g)) q.2.2).trans q.1.2
  let e : (Σ p : {p // ObjectFam.index g p = some k}, {i // ObjectFam.index f i = some p.1}) →
      {i // ObjectFam.index (CoherentNerve.sComp f g) i = some k} := fun q =>
    ⟨q.2.1, (ObjectFam.index_sComp f g q.2.1).trans (hx q)⟩
  have he : Function.Bijective e := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨⟨p, hp⟩, i, hi⟩ ⟨⟨p', hp'⟩, i', hi'⟩ h
      obtain rfl : i = i' := congrArg Subtype.val h
      obtain rfl : p = p' := Option.some.inj (hi.symm.trans hi')
      rfl
    · obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.1 ((ObjectFam.index_sComp f g i).symm.trans i.2)
      exact ⟨⟨⟨p, hk⟩, i.1, hp⟩, rfl⟩
  refine (Fintype.sum_bijective e he (fun q => Finsupp.mapDomain ((mapTo _ q.1.2).app c φ)
    (Finsupp.mapDomain ((mapTo _ q.2.2).app c φ) (x ⟨q.2.1, hx q⟩))) _ fun q => ?_).symm.trans ?_
  · refine Finsupp.mapDomain_comp.symm.trans ?_
    exact congrArg (fun m : (sHom (X.mem q.2.1) (Z.mem k)).obj d =>
      Finsupp.mapDomain (m.app c φ) (x ⟨q.2.1, hx q⟩))
      (mapTo_sComp f g q.2.2 q.1.2 ((ObjectFam.index_sComp f g q.2.1).trans (hx q))).symm
  · refine (Fintype.sum_sigma (M := (Z.mem k).obj.obj c →₀ ℤ) _).trans
      (Finset.sum_congr rfl fun p _ => ?_)
    exact (map_sum (Finsupp.mapDomain.addMonoidHom (M := ℤ) ((mapTo _ p.2).app c φ)) _ _).symm

/-- Formal sums are mapped if one member only goes to a member. -/
theorem addImages_eq (f : (sHom X Y).obj d) {j : Fin Y.card}
    (i : {i // ObjectFam.index f i = some j}) (h : ∀ i', ObjectFam.index f i' = some j → i' = i)
    {c : SimplexCategoryᵒᵖ} (φ : d ⟶ c)
    (x : ∀ i : {i // ObjectFam.index f i = some j}, (X.mem i.1).obj.obj c →₀ ℤ) :
    addImages f j c φ x = (x i).mapDomain ((mapTo _ i.2).app c φ) :=
  have : Subsingleton {i // ObjectFam.index f i = some j} :=
    ⟨fun a b => Subtype.ext ((h a a.2).trans (h b b.2).symm)⟩
  Fintype.sum_subsingleton _ i

/-- The functor that sends a family of spaces to the family of the formal sums of simplices. -/
def ofFamilies : EnrichedFunctor SSet.{0} (ObjectFam Kan.{0}) CatFamily.{0} where
  obj := sumsFam
  map X Y :=
    { app := fun _ => ↾fun f => sumsMap f
      naturality := fun _ d' θ => ConcreteCategory.hom_ext _ _ fun f =>
        CatFamily.mapObj_ext (ObjectFam.index_map θ f) fun j c φ x =>
          addImages_congr (ObjectFam.index_map θ f) (fun i hi =>
            congrArg (fun m : (sHom (X.mem i) (Y.mem j)).obj d' => m.app c φ) (mapTo_eq hi
              (congrArg (ObjectFam.Part.map θ) (eq_some_mapTo _
                ((congrFun (ObjectFam.index_map θ f) i).symm.trans hi))))) x }
  map_id X := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p =>
    CatFamily.mapObj_ext (s := sumsMap (ObjectFam.idSimplex X d))
      (t := (eId SSet (sumsFam X)).app d p) rfl fun j _ φ x =>
        (addImages_eq (ObjectFam.idSimplex X d) ⟨j, rfl⟩ (fun _ => Option.some.inj) φ x).trans
          Finsupp.mapDomain_id)
  map_comp _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    CatFamily.mapObj_ext (funext fun i => ObjectFam.index_sComp f.1 f.2 i) fun _ _ φ x =>
      addImages_sComp f.1 f.2 φ x)

end FurtherNotions.FormalSums

end
