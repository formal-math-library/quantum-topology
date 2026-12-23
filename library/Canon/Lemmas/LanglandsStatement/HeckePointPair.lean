import Canon.Lemmas.LanglandsStatement.HeckePointCrossing
import Canon.Lemmas.LanglandsStatement.RootedPointFixtures

/-!
# Two steps at the rational point

The convolution of two Hecke colours is a part of their action, so trivial bundles at the rational
point cross to discs with two runs of one step and their composite.
-/

noncomputable section

namespace LanglandsStatement.HeckePointCrossing

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat

/-- The two colours that are convolved. -/
abbrev pairSource : HeckeActionOperad.{w} :=
  ⟨ChainPoint.Sanity.pairConv.src, MarkedFin.of 0, 0⟩

/-- Their convolution as a colour. -/
abbrev pairTarget : HeckeActionOperad.{w} :=
  ⟨ChainPoint.Sanity.pairConv.tgt, MarkedFin.of 0, 0⟩

/-- Convolution, with nothing acting. -/
def convolve : pairSource.{w} ⟶ pairTarget where
  points := ChainPoint.Sanity.pairConv.hom
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The convolved colour acts. -/
def pairActs : pairTarget.{w} ⟶ HeckeExamples.obj 0 true 0 2 where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := fun i => Fin.elim0 i
  act _ := some id
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- Two colours act, one after the other. -/
abbrev pairAction : ModuleOperation.{w} :=
  ⟨pairSource, HeckeExamples.obj 0 true 0 2, convolve ≫ pairActs⟩

/-- The convolution, with the colour as output. -/
abbrev pairStep : ColourOperation.{w} :=
  ⟨pairSource, pairTarget, convolve, (0 : Fin 1)⟩

/-- The convolution is a part of the action. -/
def pairPart : CrossMap pairAction.{w} pairStep where
  pre := 𝟙 _
  post := pairActs
  fac := by simp
  map_root := rfl

/-- The earlier step. -/
def firstRun : RootSet (ColourOperation.toFactorisation.obj pairStep.{w}) :=
  RootedPointFixtures.pairRun.{w} {0} ⟨0, rfl⟩

/-- The later step. -/
def secondRun : RootSet (ColourOperation.toFactorisation.obj pairStep.{w}) :=
  RootedPointFixtures.pairRun.{w} {1} ⟨1, rfl⟩

/-- Both steps. -/
def bothRuns : RootSet (ColourOperation.toFactorisation.obj pairStep.{w}) :=
  RootedPointFixtures.pairRun.{w} Set.univ ⟨0, trivial⟩

/-- Both steps split into the earlier and the later one. -/
theorem isSplit_runs : RootSet.IsSplit firstRun.{w} secondRun bothRuns :=
  RootedPointFixtures.isSplit_pairRun

/-- Maps of bases exist at every node of the convolution. -/
theorem nonempty_pairBase (m : ChainNode (ColourOperation.toFactorisation.obj pairStep.{w})) :
    Nonempty (testScheme (PuncturedDiscData.functionsFunctor.obj
        (m.disc (fun _ => (onlyPoint : testScheme testAlgebra ⟶ point)))) ⟶
      (pairPart.lift m).domain fun _ => (onlyPoint : testScheme testAlgebra ⟶ point)) :=
  nonempty_base _ rfl _ fun ⟨p, hp⟩ => by
    obtain ⟨_, ⟨i, hi, rfl⟩, -⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩

variable (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- Trivial bundles on the point at the nodes of the two steps. -/
abbrev pairGlobal : GlobalChain.{0, w} point G :=
  globalAt G pairAction fun _ => onlyPoint

/-- Trivial bundles on the discs of the two steps. -/
abbrev pairDiscs : ColourChain.{0, w} point G :=
  discsAt G pairStep (fun _ => onlyPoint) fun _ _ hn => absurd trivial hn

/-- The map of chains of two steps. -/
def pairCrossing : CrossChain.{0, w} (pairGlobal G) (pairDiscs G) :=
  trivialCrossing G pairPart _ _ _ fun m => (nonempty_pairBase m).some

end LanglandsStatement.HeckePointCrossing

end
