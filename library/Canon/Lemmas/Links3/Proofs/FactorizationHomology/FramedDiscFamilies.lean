/-
Families of framed embeddings of discs in discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.BallsInBalls

/-!
# Families of framed embeddings of discs in discs

The proofs use families over a simplex of framed embeddings of discs in discs, all of whose
derivatives depend continuously on the parameter.  Officially the framed embeddings of the discs of
`X` in those of `Y` are the morphisms of `FactorizationHomology.FrFam` from the family of balls
indexed by `X` to that indexed by `Y`, and they form a space.

## Main results

* `Published3.Links.FramedDiscFamilies.bijective_familyHom`: the families over a point are the
  morphisms.
* `Published3.Links.FramedDiscFamilies.isWeakEquivalence_familyToHom`: the simplicial set of the
  families is weakly equivalent to the singular simplicial set of the space of morphisms.
-/

noncomputable section

namespace Published3.Links.FramedDiscFamilies

open CategoryTheory Canon
open FactorizationHomology (FrFam)

variable {n : ℕ} {X Y : SegalGamma} {l : ℕ}

/-- A continuous family of framed embeddings of discs in discs as a continuous family of
morphisms. -/
def continuousHom (d : ContinuousDiscs (unitBallManifold n) X (BallDiscs.tuple n Y) l) :
    C(TopologicalSimplex l, SegalGamma.balls n X ⟶ SegalGamma.balls n Y) :=
  ⟨fun s => d.homAt (ballCoord n) ballCoord_injective s ≫ (tupleBallsIso n Y).hom,
    (FrFam.continuous_comp _ _ _).comp ((d.continuous_homAt _ _).prodMk continuous_const)⟩

/-- Every continuous family of morphisms is one of framed embeddings. -/
theorem bijective_continuousHom :
    Function.Bijective (continuousHom (n := n) (X := X) (Y := Y) (l := l)) := by
  constructor
  · refine fun d d' h => ContinuousDiscs.homFamily_injective (ballCoord n) ballCoord_injective _ _
      (ContinuousMap.ext fun s => ?_)
    exact (cancel_mono (tupleBallsIso n Y).hom).1 (DFunLike.congr_fun h s)
  · intro c
    obtain ⟨d, hd⟩ := ContinuousDiscs.homFamily_surjective (ballCoord n) ballCoord_injective X
      (BallDiscs.tuple n Y) (l := l) ⟨fun s => c s ≫ (tupleBallsIso n Y).inv,
        (FrFam.continuous_comp _ _ _).comp (c.continuous.prodMk continuous_const)⟩
    refine ⟨d, ContinuousMap.ext fun s => ?_⟩
    exact (congrArg (· ≫ (tupleBallsIso n Y).hom) (DFunLike.congr_fun hd s)).trans (by simp)

/-- The map of pointed sets of a family is that of its morphisms. -/
theorem index_continuousHom
    (d : ContinuousDiscs (unitBallManifold n) X (BallDiscs.tuple n Y) l) (s) :
    FrFam.Hom.index (continuousHom d s) = d.map.toFun := by
  refine Eq.trans (funext fun i => ?_) (d.index_homAt (ballCoord n) ballCoord_injective s)
  refine (FrFam.Slot.index_comp _ _).trans ?_
  exact Option.bind_fun_some _

/-- A family of framed embeddings of discs in discs as a continuous family of morphisms. -/
def familyHom (d : BallDiscs.Family n X Y l) :
    C(TopologicalSimplex l, SegalGamma.balls n X ⟶ SegalGamma.balls n Y) :=
  continuousHom d.toContinuous

/-- **Framed embeddings of discs in discs.**  The families over a point are the morphisms from the
balls indexed by `X` to the balls indexed by `Y` in the official category. -/
theorem bijective_familyHom :
    Function.Bijective fun d : BallDiscs.Family n X Y 0 => familyHom d (stdSimplex.vertex 0) := by
  have hs : ∀ s : TopologicalSimplex 0, s = stdSimplex.vertex 0 := fun s => Subsingleton.elim _ _
  constructor
  · intro d d' h
    refine DiscsInOpens.toContinuous_injective (bijective_continuousHom.1
      (ContinuousMap.ext fun s => ?_))
    rw [hs s]
    exact h
  · intro f
    obtain ⟨d, hd⟩ := bijective_continuousHom.2 (ContinuousMap.const (TopologicalSimplex 0) f)
    refine ⟨DiscsInOpens.ofContinuous d fun i h => ?_, ?_⟩
    · have he : (d.disc i h).extend = fun q => (d.disc i h).extend (q.1, stdSimplex.vertex 0) :=
        funext fun q => congrArg (fun s => (d.disc i h).extend (q.1, s)) (hs q.2)
      rw [ContinuousDisc.IsSmooth, he]
      exact Bordism.isSmoothAlongFibres_iff_forall.2 fun k =>
        .of_contDiffOn Metric.isOpen_ball (((d.disc i h).smooth _).of_le (mod_cast le_top))
    · exact (congrArg (fun d => continuousHom d (stdSimplex.vertex 0))
        (DiscsInOpens.toContinuous_ofContinuous d _)).trans (DFunLike.congr_fun hd _)

section Space

variable {P : (X ⟶ Y) → Prop}

theorem index_continuousHom_mem
    (d : {d : ContinuousDiscs (unitBallManifold n) X (BallDiscs.tuple n Y) l // P d.map}) (s) :
    P ⟨FrFam.Hom.index (continuousHom d.1 s)⟩ := by
  rw [index_continuousHom]
  exact d.2

/-- A continuous family over a map of pointed sets with the property `P` as a continuous family of
morphisms over such maps. -/
def continuousHomOver
    (d : {d : ContinuousDiscs (unitBallManifold n) X (BallDiscs.tuple n Y) l // P d.map}) :
    C(TopologicalSimplex l,
      {f : SegalGamma.balls n X ⟶ SegalGamma.balls n Y // P ⟨FrFam.Hom.index f⟩}) :=
  ⟨fun s => ⟨continuousHom d.1 s, index_continuousHom_mem d s⟩,
    (continuousHom d.1).continuous.subtype_mk _⟩

theorem bijective_continuousHomOver :
    Function.Bijective (continuousHomOver (n := n) (l := l) (P := P)) := by
  constructor
  · exact fun d d' h => Subtype.ext (bijective_continuousHom.1 (ContinuousMap.ext fun s =>
      congrArg Subtype.val (DFunLike.congr_fun h s)))
  · intro c
    obtain ⟨d, hd⟩ := bijective_continuousHom.2
      (⟨fun s => (c s).1, continuous_subtype_val.comp c.continuous⟩ : C(TopologicalSimplex l, _))
    have h := (c (stdSimplex.vertex 0)).2
    rw [← show continuousHom d (stdSimplex.vertex 0) = (c (stdSimplex.vertex 0)).1 from
      DFunLike.congr_fun hd _, index_continuousHom] at h
    exact ⟨⟨d, h⟩, ContinuousMap.ext fun s => Subtype.ext (DFunLike.congr_fun hd s)⟩

variable (n P)

/-- Continuous families as singular simplices of the space of morphisms. -/
def continuousToHom : ContinuousDiscs.space (unitBallManifold n) X (BallDiscs.tuple n Y) P ⟶
    TopCat.toSSet.obj (TopCat.of
      {f : SegalGamma.balls n X ⟶ SegalGamma.balls n Y // P ⟨FrFam.Hom.index f⟩}) where
  app K := ↾fun d => (TopCat.toSSetObjEquiv _ K).symm (continuousHomOver d)
  naturality _ K' _ := ConcreteCategory.hom_ext _ _ fun _ =>
    (TopCat.toSSetObjEquiv _ K').injective (ContinuousMap.ext fun _ => rfl)

/-- Families of framed embeddings as singular simplices of the space of morphisms. -/
def familyToHom : BallDiscs.familySpace n X Y P ⟶
    TopCat.toSSet.obj (TopCat.of
      {f : SegalGamma.balls n X ⟶ SegalGamma.balls n Y // P ⟨FrFam.Hom.index f⟩}) :=
  DiscsInOpens.toContinuousMap (unitBallManifold n) X (BallDiscs.tuple n Y) P ≫ continuousToHom n P

/-- **The space of framed embeddings of discs in discs.**  The simplicial set of the families over
maps of pointed sets with the property `P` is weakly equivalent to the singular simplicial set of
the official space of morphisms over such maps. -/
theorem isWeakEquivalence_familyToHom : IsWeakEquivalence (familyToHom n P) := by
  have : ∀ K, IsIso ((continuousToHom n P).app K) := fun K =>
    (CategoryTheory.isIso_iff_bijective _).2
      ((TopCat.toSSetObjEquiv _ K).symm.bijective.comp bijective_continuousHomOver)
  have : IsIso (continuousToHom n P) := NatIso.isIso_of_isIso_app _
  exact (DiscsInOpens.isWeakEquivalence_toContinuousMap (unitBallManifold n) X
    (BallDiscs.tuple n Y) P).comp (IsWeakEquivalence.of_isIso _)

end Space

end Published3.Links.FramedDiscFamilies

end
