import Canon.Lemmas.LanglandsStatement.HeckePointPair

/-!
# Colours that act in their order at the rational point

Any number of Hecke colours act in their order on trivial bundles at the rational point, and each
of them is a part of the action.  Only this colour lies below its part, so the nodes on the curve
under those of the part have the colours before it.  For comparison, both steps of a convolution
lie below its part.

## Main results

* `LanglandsStatement.HeckePointCrossing.mem_lift_partOf`
* `LanglandsStatement.HeckePointCrossing.inputs_lift_pairPart`
-/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.HeckePointCrossing

open HeckeExamples HeckeActionOperad

/-- Colours act in their order. -/
def inOrder (n : ℕ) : obj.{w} n true 0 0 ⟶ obj 0 true 0 n where
  points := forget n true true
  scalars := allAct.{w} 0
  act a := some fun _ => a
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before a a' := a.val < a'.val
  acting_of_before _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  before_irrefl _ h := lt_irrefl _ h
  before_trans _ _ _ h h' := lt_trans h h'
  before_total _ _ _ _ h := lt_or_gt_of_ne fun e => h (Fin.ext e)

/-- The action of colours in their order. -/
abbrev orderedAction (n : ℕ) : ModuleOperation.{w} :=
  ⟨obj n true 0 0, obj 0 true 0 n, inOrder n⟩

variable {n : ℕ}

/-- A colour as an input of the action. -/
abbrev input (r : Fin n) : Fin (obj.{w} n true 0 0).points.index.card :=
  r

variable (r : Fin n)

/-- One of the colours, unchanged. -/
abbrev oneOf : ColourOperation.{w} :=
  ⟨obj n true 0 0, obj n true 0 0, 𝟙 _, input r⟩

/-- Each colour is a part of the action. -/
def partOf : CrossMap (orderedAction.{w} n) (oneOf r) where
  pre := 𝟙 _
  post := inOrder n
  fac := by simp
  map_root := by
    have h : ∀ {X Y : HeckeActionOperad.{w}} (g : X ⟶ Y) (b) (_ : (g.act b).isSome),
        positionsMap g (Fin.castAdd _ b) = some (ModuleOperation.modulePosition Y) :=
      fun g b hb => by rw [positionsMap, Fin.addCases_left, if_pos hb]
    exact h (inOrder n) r rfl

/-- The step of one of the colours, which is the only input over it. -/
def runOf : RootSet (ColourOperation.toFactorisation.obj (oneOf.{w} r)) where
  carrier := FactorisationOperation.heckeInputs _
  subset_heckeInputs := subset_rfl
  nonempty := ⟨r, rfl, rfl⟩
  mem_of_between _ _ h _ := by
    obtain ⟨_, -, hc⟩ := Relation.TransGen.tail'_iff.1 h
    exact (FactorisationOperation.mem_heckeInputs_of_precedes hc).2

variable {r} in
/-- The nodes on the curve have the colours before the one whose part it is, and this colour when
its step is made. -/
theorem mem_lift_partOf {a : Fin n}
    {m : ChainNode (ColourOperation.toFactorisation.obj (oneOf.{w} r))} :
    input a ∈ ((partOf r).lift m).inputs ↔ a < r ∨ a = r ∧ input r ∈ m.inputs := by
  have below {a : Fin n} : input a ∈ (partOf.{w} r).inputsBelow ↔ a = r :=
    ⟨fun ⟨_, _, h, h'⟩ => (Option.some_injective _ h).trans (Option.some_injective _ h'), by
      rintro rfl
      exact ⟨rfl, a, rfl, rfl⟩⟩
  constructor
  · rintro (⟨-, b, hm, hb, hr⟩ | ⟨-, c, hc, h⟩)
    · obtain rfl : a = b := Option.some_injective _ hb
      obtain rfl : a = r := Option.some_injective _ hr
      exact Or.inr ⟨rfl, hm⟩
    · exact Or.inl (below.1 hc ▸ h)
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inr ⟨fun ha => h.ne (below.1 ha), r, below.2 rfl, h⟩
    · exact Or.inl ⟨rfl, a, h, rfl, rfl⟩

/-- The nodes on the curve of two steps have the colours whose steps are made. -/
theorem inputs_lift_pairPart (m : ChainNode (ColourOperation.toFactorisation.obj pairStep.{w})) :
    (pairPart.lift m).inputs = m.inputs := by
  refine Set.ext fun a => ⟨?_, fun ha => ?_⟩
  · rintro (⟨-, b, hb, hab, -⟩ | ⟨ha, -⟩)
    · exact Option.some_injective _ hab ▸ hb
    · exact absurd ⟨(bothRuns.subset_heckeInputs (Set.mem_univ a)).1, a, rfl, rfl⟩ ha
  · exact Or.inl ⟨(m.inputs_subset ha).1, a, ha, rfl, rfl⟩

/-- Of the two steps the first precedes the second. -/
theorem transGen_pairConv {a b : Fin 2} :
    Relation.TransGen (FactorisationOperation.Precedes ChainPoint.Sanity.pairConv.{w}) a b ↔
      a < b := by
  refine ⟨fun h => ?_, fun h => .single ⟨(0 : Fin 2), h⟩⟩
  induction h with
  | single h => exact h.choose_spec
  | tail _ h ih => exact ih.trans h.choose_spec

/-- Before one of two steps the steps before it are made. -/
theorem inputs_pairRun_before (i : Fin 2) :
    ((RootedPointFixtures.pairRun.{w} {i} ⟨i, rfl⟩).before.inputs : Set (Fin 2)) = Set.Iio i :=
  Set.ext fun _ => ⟨fun ⟨_, _, hi, h⟩ => hi ▸ transGen_pairConv.1 h,
    fun h => ⟨h.ne, i, rfl, transGen_pairConv.2 h⟩⟩

/-- After it this step is made too. -/
theorem inputs_pairRun_after (i : Fin 2) :
    ((RootedPointFixtures.pairRun.{w} {i} ⟨i, rfl⟩).after.inputs : Set (Fin 2)) = Set.Iic i :=
  (congrArg (fun s : Set (Fin 2) => s ∪ {i}) (inputs_pairRun_before i)).trans Set.Iio_union_right

/-- Maps of bases exist at every node of a part. -/
theorem nonempty_partBase {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
    (m : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    Nonempty (testScheme (PuncturedDiscData.functionsFunctor.obj
        (m.disc fun _ => (onlyPoint : testScheme testAlgebra ⟶ point))) ⟶
      (f.lift m).domain fun _ => (onlyPoint : testScheme testAlgebra ⟶ point)) :=
  nonempty_base _ rfl _ fun ⟨p, hp⟩ => by
    obtain ⟨_, ⟨i, hi, rfl⟩, -⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩

variable (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The map of chains of trivial bundles over the rational point to the discs of one of the
colours. -/
def orderedCrossing : CrossChain.{0, w} (globalAt G (orderedAction n) fun _ => onlyPoint)
    (discsAt G (oneOf r) (fun _ => onlyPoint) fun _ _ hn => absurd trivial hn) :=
  trivialCrossing G (partOf r) _ _ _ fun m => (nonempty_partBase (partOf r) m).some

end LanglandsStatement.HeckePointCrossing

end
