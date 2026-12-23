import Canon.Lemmas.LanglandsStatement.HeckePointPair
import Canon.Lemmas.LanglandsStatement.StepSigns
import Canon.Lemmas.LanglandsStatement.UnitRootsTrivialGroup

/-!
# Composing two steps changes the signs of steps

Trivial bundles at the rational point with unit roots, for the trivial group: the map that composes
two steps to one takes the root of both steps, which has sign plus, to that of their composite,
which has sign minus.  So conjugating with the signs of the steps changes it.

## Main results

* `LanglandsStatement.StepSigns.conjugate_composeSteps_ne`: conjugation changes that map.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsStatement.StepSigns

open HeckePointCrossing DetRatioTrivialGroup FactorisationOperation ChainPoint.Sanity

section Maps

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {R : CommAlgCat.{u} k} {ρ ρ' : FactorisationOperation.{w}} (o : ρ ⟶ ρ')
  (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
  (y : Label ρ' → (testScheme R ⟶ X)) (hy : IsClusterDisjoint X (colour ρ') y)
  (h : ∀ i, y i = testHom (𝟙 R) ≫ x (labelMap o i))

/-- The map of trivial bundles over a map of operations. -/
def trivialHom : ChainPoint.Hom (trivialPoint (G := G) ρ x hx)
    (trivialPoint ρ' y hy) where
  operation := o
  map := 𝟙 R
  points_eq := h
  torsor _ := trivialMap _
  naturality _ := by
    dsimp only [trivialPoint]
    with_reducible refine trivialMap_square (functionsTestHom_square _ _ _ _ ?e)
    exact (Category.comp_id (𝟙 R)).trans (Category.id_comp (𝟙 R)).symm

end Maps

section Unit

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {B B' : ChainPoint.{u, w} X (hopfGroup k H)}

/-- A map of chains takes unit roots to unit roots. -/
def unitHom (f : ChainPoint.Hom B B') : unitPoint B ⟶ unitPoint B' where
  chain := f
  root _ :=
    { toFun := fun x => f.map.hom x
      map_add' := map_add f.map.hom
      map_smul' := map_mul f.map.hom }
  span_root _ := (Ideal.eq_top_iff_one _).2 (Submodule.subset_span ⟨1, map_one f.map.hom⟩)
  root_square {D D'} h x y := by
    have key := (isRunPushed_runMultiple_iff f h (x := (x * y : B.algebra))).2
      (map_mul f.map.hom x y).symm
    dsimp only [unitPoint]
    exact key
  root_mul _ _ _ _ _ x y := map_mul f.map.hom x y

end Unit

/-- The composite of the two steps, as one step. -/
abbrev composedStep : ColourOperation.{w} :=
  ⟨pairTarget, pairTarget, 𝟙 _, (0 : Fin 1)⟩

/-- Composing the two steps to one. -/
def composeOperation : pairStep.{w} ⟶ composedStep where
  pre := convolve
  post := 𝟙 _
  fac := by simp
  map_root := rfl

/-- The run of the composite. -/
def composedRun : RootSet (ColourOperation.toFactorisation.obj composedStep.{w}) where
  carrier := Set.univ
  subset_heckeInputs _ _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  nonempty := ⟨(0 : Fin 1), trivial⟩
  mem_of_between := fun _ _ _ _ => trivial

/-- Both steps lie over their composite. -/
theorem isComap_bothRuns :
    RootSet.IsComap (ColourOperation.toFactorisation.map composeOperation.{w}) bothRuns
      composedRun := by
  refine (Set.eq_univ_of_forall fun a => ?_).symm
  exact ⟨rfl, (0 : Fin 1), trivial, congrArg some (Subsingleton.elim (α := Fin 1) _ _),
    congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩

variable (S : CommAlgCat.{0} ℚ)

/-- Trivial bundles with unit roots on the discs of the two steps. -/
abbrev twoSteps : RootedColourChain.{0, w} ℚ ℚ point :=
  ⟨pairStep, unitPoint (trivialPoint (R := S) (ColourOperation.toFactorisation.obj pairStep)
    (fun _ => onlyPoint) fun _ _ hn => absurd trivial hn), rfl⟩

/-- Trivial bundles with unit roots on the discs of their composite. -/
abbrev oneStep : RootedColourChain.{0, w} ℚ ℚ point :=
  ⟨composedStep, unitPoint (trivialPoint (R := S) (ColourOperation.toFactorisation.obj composedStep)
    (fun _ => onlyPoint) fun _ _ hn => absurd trivial hn), rfl⟩

/-- The map that composes the two steps. -/
def composeSteps : twoSteps.{w} S ⟶ oneStep S :=
  ⟨composeOperation, unitHom (trivialHom (ColourOperation.toFactorisation.map composeOperation) _ _
    _ _ fun _ => (eq_onlyPoint _).trans (eq_onlyPoint _).symm),
    (Category.id_comp _).trans (Category.comp_id _)⟩

/-- Conjugating with the signs of the steps changes the map that composes two of them. -/
theorem conjugate_composeSteps_ne [Nontrivial S] :
    RootedColourChain.Hom.point (conjugate.map (composeSteps.{w} S)) ≠
      RootedColourChain.Hom.point (composeSteps S) := fun e => by
  let A := (twoSteps.{w} S).point
  let B := (oneStep.{w} S).point
  let f : RootedChainPoint.Hom A B := RootedColourChain.Hom.point (composeSteps S)
  have hA : RootSet.IsComap (RootedChainPoint.Hom.chain (signs A)).operation bothRuns bothRuns :=
    RootSet.isComap_id_iff.2 rfl
  have hB : RootSet.IsComap (RootedChainPoint.Hom.chain (signs B)).operation composedRun
      composedRun := RootSet.isComap_id_iff.2 rfl
  have hf : RootSet.IsComap f.chain.operation bothRuns composedRun := isComap_bothRuns
  have key : ∀ {g : RootedChainPoint.Hom A B} (_ : g = f)
      (h : RootSet.IsComap g.chain.operation bothRuns composedRun) (x : A.root bothRuns),
      g.root h x = f.root hf x := by
    rintro _ rfl _ _
    rfl
  have hs : sign A bothRuns = 1 := by
    change (-1 : S) ^ (Set.univ : Set (Fin 2)).ncard = 1
    rw [Set.ncard_univ, Nat.card_fin, neg_one_sq]
  have hs' : sign B composedRun = -1 := by
    change (-1 : S) ^ (Set.univ : Set (Fin 1)).ncard = -1
    rw [Set.ncard_univ, Nat.card_fin, pow_one]
  let v : A.root bothRuns := (1 : S)
  have h : sign B composedRun • f.root hf (sign A bothRuns • v) = f.root hf v :=
    ((RootedChainPoint.Hom.comp_root (signs A) (RootedChainPoint.Hom.comp f (signs B)) _ hA
      (hf.comp hB) v).trans (RootedChainPoint.Hom.comp_root f (signs B) _ hf hB _)).symm.trans
        (key e (hA.comp (hf.comp hB)) v)
  rw [hs, hs', one_smul] at h
  have h1 : (-1 : S) * 1 = 1 := h
  have h2 : algebraMap ℚ S 2 = 0 := by
    rw [map_ofNat]
    linear_combination -h1
  exact two_ne_zero ((map_eq_zero (algebraMap ℚ S)).1 h2)

end LanglandsStatement.StepSigns

end
