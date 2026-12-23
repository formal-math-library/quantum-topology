import Canon.LanglandsStatement.GlobalAutomorphicPoints

/-!
# Operations with one label for all marked points

The labels of the module of a tuple may be merged to one, which is natural in the tuple.  A chain on
the curve is so put to an operation whose output has at most one label.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.mergeLabels`: tuples with one label for all marked points,
  with the map `HeckeActionOperad.mergeTuple` to them.
* `LanglandsStatement.HeckeChain.mergedOperation χ hχ`: the operation of a chain with the labels of
  its output merged, where the output is the module.
-/

universe w u

open CategoryTheory Limits InfinityCat ClassicalLanglands AlgebraicGeometry

noncomputable section

namespace LanglandsStatement

namespace HeckeActionOperad

/-- All labels go to one. -/
def mergeLabel {n : ℕ} (i : Fin n) : Fin (min n 1) :=
  ⟨0, lt_min i.pos one_pos⟩

/-- There is at most one merged label. -/
instance {n : ℕ} : Subsingleton (Fin (min n 1)) :=
  ⟨fun i j => Fin.ext (by omega)⟩

variable {X Y Z : HeckeActionOperad.{w}}

/-- A map of tuples with merged labels. -/
def mergeMap (f : X ⟶ Y) : (⟨X.points, X.scalars, min X.size 1⟩ : HeckeActionOperad.{w}) ⟶
    ⟨Y.points, Y.scalars, min Y.size 1⟩ where
  points := f.points
  scalars := f.scalars
  act a := (f.act a).map fun l i => mergeLabel (l i)
  index_of_act a ha := f.index_of_act a (Option.isSome_map.symm.trans ha)
  cluster_of_act a ha := f.cluster_of_act a (Option.isSome_map.symm.trans ha)
  label i := mergeLabel (f.label ⟨i, i.isLt.trans_le (min_le_left _ _)⟩)
  before := f.before
  acting_of_before a a' ha := (f.acting_of_before a a' ha).imp
    (And.imp_left Option.isSome_map.trans) (And.imp_left Option.isSome_map.trans)
  before_irrefl := f.before_irrefl
  before_trans := f.before_trans
  before_total a a' ha ha' := f.before_total a a'
    ⟨Option.isSome_map.symm.trans ha.1, ha.2⟩ ⟨Option.isSome_map.symm.trans ha'.1, ha'.2⟩

/-- The labels at which a colour acts under a composite are merged with those of its parts. -/
lemma compAct_mergeMap (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X.points.index.card) :
    compAct (mergeMap f) (mergeMap g) a = (compAct f g a).map fun l i => mergeLabel (l i) := by
  rcases hb : f.points.index a with _ | b
  · rw [compAct_of_none (mergeMap f) (mergeMap g) hb, compAct_of_none f g hb, Option.map_map]
    exact (Option.map_map _ _ _).trans (congrArg (fun k => Option.map k _)
      (funext₂ fun l i => Subsingleton.elim _ _))
  · rw [compAct_of_index (mergeMap f) (mergeMap g) hb, compAct_of_index f g hb, Option.map_map]
    exact Option.map_map _ _ _

/-- Merging the labels keeps the order in which colours act under a composite. -/
lemma compBefore_mergeMap (f : X ⟶ Y) (g : Y ⟶ Z) (a a' : Fin X.points.index.card) :
    compBefore (mergeMap f) (mergeMap g) a a' ↔ compBefore f g a a' := by
  simp only [compBefore, IsActingHecke, compAct_mergeMap, Option.isSome_map]
  simp only [mergeMap, Option.isSome_map]

/-- **Tuples with one label for all marked points.** -/
def mergeLabels : HeckeActionOperad.{w} ⥤ HeckeActionOperad.{w} where
  obj X := ⟨X.points, X.scalars, min X.size 1⟩
  map := mergeMap
  map_id _ := Hom.ext_of rfl rfl (fun _ => rfl) (Subsingleton.elim _ _) fun _ _ => Iff.rfl
  map_comp f g := Hom.ext_of rfl rfl (fun a => (compAct_mergeMap f g a).symm)
    (Subsingleton.elim _ _) fun a a' => (compBefore_mergeMap f g a a').symm

/-- The labels of a tuple are merged. -/
def mergeTuple (X : HeckeActionOperad.{w}) : X ⟶ mergeLabels.obj X :=
  { 𝟙 X with
    act := fun _ => none
    index_of_act := nofun
    cluster_of_act := nofun
    label := mergeLabel
    acting_of_before := nofun
    before_total := nofun }

/-- After a map the labels at which a colour acts are merged. -/
lemma compAct_mergeTuple (f : X ⟶ Y) (a : Fin X.points.index.card) :
    compAct f (mergeTuple Y) a = (mergeMap f).act a := by
  rcases hb : f.points.index a with _ | b
  · exact compAct_of_none _ _ hb
  · rw [compAct_of_index _ _ hb]
    refine Eq.symm (Option.map_eq_none_iff.2 ?_)
    exact Option.not_isSome_iff_eq_none.1 (not_isSome_act f hb)

/-- Before a map of merged tuples the labels at which a colour acts are those of that map. -/
lemma mergeTuple_compAct (f : X ⟶ Y) (a : Fin X.points.index.card) :
    compAct (mergeTuple X) (mergeMap f) a = (mergeMap f).act a := by
  rw [compAct_of_index (mergeTuple X) (mergeMap f) (b := a) rfl]
  rcases (mergeMap f).act a with _ | l <;> rfl

/-- It is natural in the tuple. -/
lemma comp_mergeTuple (f : X ⟶ Y) : f ≫ mergeTuple Y = mergeTuple X ≫ mergeLabels.map f := by
  refine Hom.ext_of ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (fun a => (compAct_mergeTuple f a).trans (mergeTuple_compAct f a).symm)
    (funext fun _ => Fin.ext rfl) fun a a' => ?_
  have h₁ : ∀ {a}, IsActingHecke (compAct f (mergeTuple Y)) a ↔ IsActingHecke f.act a :=
    fun {a} => Iff.of_eq (congrArg (fun b : Bool => (b : Prop) ∧ _)
      ((congrArg Option.isSome (compAct_mergeTuple f a)).trans Option.isSome_map))
  have h₂ : ∀ {a}, IsActingHecke (compAct (mergeTuple X) (mergeMap f)) a ↔
      IsActingHecke f.act a := fun {a} => Iff.of_eq (congrArg (fun b : Bool => (b : Prop) ∧ _)
      ((congrArg Option.isSome (mergeTuple_compAct f a)).trans Option.isSome_map))
  refine Iff.trans (b := f.before a a') ⟨?_, fun h => ?_⟩ ⟨fun h => ?_, ?_⟩
  · rintro ⟨h, h', ⟨-, -, hlt⟩ | ⟨-, hn⟩ | ⟨b, -, hb, -⟩⟩
    · exact hlt
    · exact absurd (h₁.1 h').1 hn
    · exact absurd (h₁.1 h).1 (not_isSome_act f hb)
  · obtain ⟨h', h''⟩ := f.acting_of_before a a' h
    exact ⟨h₁.2 h', h₁.2 h'', Or.inl ⟨h'.1, h''.1, h⟩⟩
  · obtain ⟨h', h''⟩ := f.acting_of_before a a' h
    exact ⟨h₂.2 h', h₂.2 h'', Or.inr (Or.inr ⟨a, a', rfl, rfl, Or.inl h⟩)⟩
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', hb, hb', h⟩⟩
    · exact nomatch h
    · exact nomatch h
    · obtain rfl : a = b := Option.some_injective _ hb
      obtain rfl : a' = b' := Option.some_injective _ hb'
      exact h.resolve_right fun h => h.2.elim fun _ h => h

end HeckeActionOperad

open HeckeActionOperad

/-- No labels are merged to none alone. -/
lemma HeckeActionOperad.eq_moduleObject_zero {X : HeckeActionOperad.{w}}
    (h : mergeLabels.obj X = moduleObject 0) : X = moduleObject 0 := by
  obtain ⟨hP, hs, hn⟩ := HeckeActionOperad.mk.inj h
  exact (HeckeActionOperad.mk.injEq ..).mpr ⟨hP, hs, by omega⟩

/-- An operation with the module as output, its labels merged. -/
abbrev ModuleOperation.mergedObj (ρ : ModuleOperation.{w}) : Operation toFinPtd.{w} :=
  ⟨ρ.src, mergeLabels.obj ρ.tgt, ρ.hom ≫ mergeTuple ρ.tgt, modulePosition _⟩

/-- A part of an operation with the module as output is one with the labels merged. -/
def ModuleOperation.toPart {ρ : ModuleOperation.{w}} {ρ' : Operation toFinPtd.{w}}
    (f : ρ.toOperationObj ⟶ ρ') : ρ.mergedObj ⟶ ρ' :=
  ⟨f.pre, f.post ≫ mergeTuple _, by
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ mergeTuple ρ.tgt) ((Category.assoc _ _ _).trans f.fac))), by
    rw [positionMap_comp, f.map_root, Option.bind_some]
    exact positionsMap_modulePosition _⟩

/-- **Operations with the module as output, their labels merged.** -/
def ModuleOperation.merged : ModuleOperation.{w} ⥤ Operation toFinPtd.{w} where
  obj := mergedObj
  map f := ⟨f.pre, mergeLabels.map f.post, by
    rw [Category.assoc, ← comp_mergeTuple, ← Category.assoc, ← Category.assoc, Category.assoc f.pre,
      f.fac], positionsMap_modulePosition _⟩
  map_id ρ := Operation.Hom.ext rfl (mergeLabels.map_id _)
  map_comp f g := Operation.Hom.ext rfl (mergeLabels.map_comp _ _)

/-- It is natural in the whole. -/
lemma ModuleOperation.toPart_comp_left {ρ ρ₁ : ModuleOperation.{w}}
    {ρ' : Operation toFinPtd.{w}} (g : ρ ⟶ ρ₁) (f : ρ₁.toOperationObj ⟶ ρ') :
    toPart (toOperation.map g ≫ f) = merged.map g ≫ toPart f :=
  Operation.Hom.ext rfl ((Category.assoc _ _ _).trans
    ((congrArg (f.post ≫ ·) (comp_mergeTuple g.post)).trans (Category.assoc _ _ _).symm))

/-- It is natural in the part. -/
lemma ModuleOperation.toPart_comp {ρ : ModuleOperation.{w}} {ρ' ρ'' : Operation toFinPtd.{w}}
    (f : ρ.toOperationObj ⟶ ρ') (g : ρ' ⟶ ρ'') : toPart (f ≫ g) = toPart f ≫ g :=
  Operation.Hom.ext rfl (Category.assoc _ _ _)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The operation of a chain with the labels of its output merged**, where that is the module. -/
def HeckeChain.mergedOperation : HeckeChain χ hχ ⥤ HeckeOperation.{u} :=
  Collage.mkFunctor (RootedGlobalChain.toOperation L ⋙ ModuleOperation.merged)
    ((RootedColourChain.toOperation k H X ⋙ KeptOperation.toWhole _).sum'
      (CategoryTheory.Prod.fst _ _ ⋙ KeptOperation.toWhole _))
    (fun A B x => match B, x with
      | .inl _, x => ModuleOperation.toPart x.chain.operation
      | .inr _, x => ModuleOperation.toPart x.1)
    (fun {A A'} f B x => by
      rcases B with B | B
      · exact ModuleOperation.toPart_comp_left _ _
      · exact ModuleOperation.toPart_comp_left _ _)
    (fun A {B B'} h x => by
      induction h with
      | inl B B' h => exact ModuleOperation.toPart_comp _ _
      | inr B B' h => exact ModuleOperation.toPart_comp _ _)

/-- The operations of chains with the labels of the module as output merged. -/
def HeckeChain.mergedOperations : nerve (HeckeChain χ hχ) ⟶ nerve HeckeOperation.{u} where
  app _ := ↾fun c => c ⋙ mergedOperation χ hχ

/-- The chains on discs keep their operations. -/
lemma globalAutomorphicPoints.keptColour_merged :
    keptColour χ hχ ≫ toChains χ hχ ≫ HeckeChain.mergedOperations χ hχ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) :=
  pullback.lift_snd_assoc _ _ _ _

/-- The scalars keep their operations. -/
lemma globalAutomorphicPoints.keptScalar_merged :
    keptScalar χ hχ ≫ toChains χ hχ ≫ HeckeChain.mergedOperations χ hχ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.scalarEmbedding.{u + 1}) :=
  pullback.lift_snd_assoc _ _ _ _

variable {χ hχ}

/-- A chain is over the module without labels alone if it is after merging. -/
lemma HeckeChain.isBunLevel_of_merged {c : HeckeChain χ hχ}
    (h₁ : ((mergedOperation χ hχ).obj c).src = moduleObject 0)
    (h₂ : ((mergedOperation χ hχ).obj c).tgt = moduleObject 0) : IsBunLevel χ hχ c := by
  rcases c with A | B | s
  · exact ⟨h₁, eq_moduleObject_zero h₂⟩
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₁, h₂⟩

end LanglandsStatement

end
