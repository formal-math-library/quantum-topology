import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FirstVertexLocality
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ColourTuples

/-!
# The universal tuple with a given set of entries

The tuples of points of a curve with a given set of entries have a universal one, an enumeration of
this set: the others are its composites with unique surjections of the labels.  So the prestacks
spread over the powers of the curve have a universal point over each point of the one spread over
the Ran space.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2.

## Main results

* `FurtherNotions.exists_isInitial_fibrePoints`: universal points of a base change.
* `FurtherNotions.LabelSet.exists_isInitial_toRanSpread`: the universal point.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open CartesianMonoidalCategory LanglandsStatement LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions

section BaseChange

variable {J : Type w} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{w}} {K K' : SSet.{w}} {q : K ⟶ K'}
  {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} {Q : J → SSet.{w}} {e : ∀ i, Q i ⟶ K'}
  {t : ∀ i, P.obj (op i) ⟶ Q i} {δ : ∀ {i j : J}, (i ⟶ j) → (Q j ⟶ Q i)}

/-- **Universal points of a base change**: a diagram over `K` that is the base change of one over
`K'` has a universal point over a vertex if that one has. -/
theorem exists_isInitial_fibrePoints (h : ∀ i, IsPullback (t i) (ε.app (op i)) (e i) q)
    (hδ : ∀ {i j : J} (f : i ⟶ j), P.map f.op ≫ t i = t j ≫ δ f) {y : K _⦋0⦌} {j : J}
    {s : (Q j) _⦋0⦌} (hs : (e j).app _ s = q.app _ y)
    (hu : ∀ (i : J) (x : (Q i) _⦋0⦌), (e i).app _ x = q.app _ y →
      ∃! f : i ⟶ j, (δ f).app _ s = x) :
    ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i) := by
  have h' : ∀ i, _ := fun i => (Types.isPullback_iff _ _ _ _).1
    ((h i).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
  obtain ⟨x₀, hx₀, hy₀⟩ := (h' j).2.2 s y hs
  let x : (fibrePoints ε y).obj (op j) := ⟨x₀, hy₀⟩
  have hx : ∀ {i : J} (f : i ⟶ j),
      (t i).app (op ⦋0⦌) ((fibrePoints ε y).map f.op x).1 = (δ f).app _ s := fun f =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hδ f) _) x₀).trans
      (congrArg ((δ f).app (op ⦋0⦌)) hx₀ :)
  have hb : ∀ i, Function.Bijective fun f : i ⟶ j => (fibrePoints ε y).map f.op x := fun i => by
    refine ⟨fun f f' hf => ?_, fun z => ?_⟩
    · obtain ⟨g, -, hg⟩ := hu i ((t i).app _ ((fibrePoints ε y).map f.op x).1)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (h i).w _) _).trans
          (congrArg (q.app (op ⦋0⦌)) ((fibrePoints ε y).map f.op x).2))
      exact (hg f (hx f).symm).trans
        (hg f' ((hx f').symm.trans (congrArg (fun z => (t i).app _ z.1) hf.symm))).symm
    · obtain ⟨f, hf, -⟩ := hu i ((t i).app _ z.1)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (h i).w _) _).trans
          (congrArg (q.app (op ⦋0⦌)) z.2))
      exact ⟨f, Subtype.ext ((h' i).2.1 _ _ ⟨(hx f).trans hf,
        ((fibrePoints ε y).map f.op x).2.trans z.2.symm⟩)⟩
  let r : (fibrePoints ε y).RepresentableBy j :=
    { homEquiv := Equiv.ofBijective _ (hb _)
      homEquiv_comp := fun f g => (fibrePoints ε y).map_comp_apply g.op f.op x }
  exact ⟨_, ⟨Functor.Elements.isInitialOfRepresentableBy r⟩⟩

end BaseChange

namespace LabelSet

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **An enumeration of a finite subset is universal** among the tuples with it as set of
entries. -/
theorem exists_universal_tuple (S : (Prestack.ranSpace X).points _⦋0⦌) :
    ∃ (I : LabelSet.{u}) (s : (tuplesDeRham X (Labels.{u} I.last)).points _⦋0⦌),
      (Prestack.Hom.points (tupleRange X _)).app _ s = S ∧
      ∀ (J : LabelSet.{u}) (t : (tuplesDeRham X (Labels.{u} J.last)).points _⦋0⦌),
        (Prestack.Hom.points (tupleRange X _)).app _ t = S →
        ∃! f : J ⟶ I, (Prestack.Hom.points (tuplesDiagonal X (labelMap f))).app _ s = t := by
  obtain ⟨T, s, hs, hu⟩ := LanglandsSpectral.exists_universal_tuple X S
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((ULift.down T).carrier ≃ Fin (n + 1)) := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ULift.down T).carrier
    cases n with
    | zero => exact (e (Classical.arbitrary _)).elim0
    | succ n => exact ⟨n, ⟨e⟩⟩
  let c : Labels.{u} n → (ULift.down T).carrier := fun i => e.symm i.down
  have hc : Function.Surjective c := e.symm.surjective.comp ULift.down_surjective
  have hd : ∀ {κ : Type u} (g : κ → Labels.{u} n),
      (Prestack.Hom.points (tuplesDiagonal X g)).app _
        ((Prestack.Hom.points (tuplesDiagonal X c)).app _ s) =
          (Prestack.Hom.points (tuplesDiagonal X (c ∘ g))).app (op ⦋0⦌) s := fun g =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Prestack.Hom.points (tuplesDiagonal_comp X g c)) _) s).symm
  refine ⟨⟨n⟩, (Prestack.Hom.points (tuplesDiagonal X c)).app _ s, ?_, fun J t ht => ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Prestack.Hom.points (tuplesDiagonal_tupleRange X hc)) _) s).trans hs
  · obtain ⟨f, hf, hu⟩ := hu (AsSmall.up.obj ⟨Labels.{u} J.last⟩) t ht
    have hf' : c ∘ (fun i : Labels.{u} J.last => ⟨e ((ULift.down f).toFun i)⟩) =
        (ULift.down f).toFun := funext fun i => e.symm_apply_apply _
    refine ⟨⟨fun i => e ((ULift.down f).toFun ⟨i⟩), e.surjective.comp
      ((ULift.down f).surjective.comp ULift.up_surjective)⟩, ?_, fun g hg => ?_⟩
    · exact (hd _).trans ((congrArg (fun g => (Prestack.Hom.points (tuplesDiagonal X g)).app _ s)
        hf').trans hf)
    · have h := hu ⟨⟨c ∘ labelMap g, hc.comp (surjective_labelMap g)⟩⟩ ((hd _).symm.trans hg)
      refine Subtype.ext (funext fun i => ?_)
      exact (e.apply_symm_apply _).symm.trans
        (congrArg (fun f => e ((ULift.down f).toFun ⟨i⟩)) h)

section Spread

variable (ι : Type u)

/-- The tuple of a dg point of a spread prestack. -/
abbrev dgPointTuple : (Prestack.dgPoints (spreadPrestack X W ι) : SSet.{u + 1}) ⟶
    (tuplesDeRham X ι).points :=
  ((Prestack.dgPoints (spreadPrestack X W ι)).ι ≫ fst _ _) ≫
    Prestack.Hom.points (spreadProj X W ι)

/-- **The dg points over the Ran space restrict to those over tuples.** -/
theorem isPullback_dgPointTuple [Finite ι] [Nonempty ι] :
    IsPullback (dgPointTuple X W ι) (Prestack.dgPointsMap (spreadRange X W ι))
      (Prestack.Hom.points (tupleRange X ι))
      (((Prestack.dgPoints (ranSpread X W)).ι ≫ fst _ _) ≫
        Prestack.Hom.points (ranSpreadProj X W)) :=
  (Prestack.isPullback_dgPointsMap (spreadRange X W ι)).paste_horiz
    (isPullback_spreadRange X W ι).flip

end Spread

/-- The spread prestacks have unique lifts from the first vertex over the one over the Ran
space. -/
theorem isDiscreteLeftFibration_toRanSpread (I : (ULiftHom.{u + 1} LabelSet.{u})ᵒᵖ) :
    IsDiscreteLeftFibration ((toRanSpread X W).app I) :=
  (isDiscreteLeftFibration_tupleRange X _).of_isPullback (isPullback_dgPointTuple X W _)

/-- **The universal point** of the spread prestacks over a point of the one over the Ran space. -/
theorem exists_isInitial_toRanSpread
    (y : (Prestack.dgPoints (ranSpread X W) : SSet.{u + 1}) _⦋0⦌) :
    ∃ i : (fibrePoints (toRanSpread X W) y).Elements, Nonempty (IsInitial i) := by
  obtain ⟨I, s, hs, hu⟩ := exists_universal_tuple X
    ((((Prestack.dgPoints (ranSpread X W)).ι ≫ fst _ _) ≫
      Prestack.Hom.points (ranSpreadProj X W)).app _ y)
  refine exists_isInitial_fibrePoints (ε := toRanSpread X W) (j := ULiftHom.objUp I)
    (Q := fun J => (tuplesDeRham X (Labels (ULiftHom.objDown J).last)).points)
    (δ := fun f => Prestack.Hom.points (tuplesDiagonal X (labelMap (ULiftHom.down.map f))))
    (fun J => isPullback_dgPointTuple X W _) (fun f => ?_) hs fun J x hx => ?_
  · have h := (Prestack.isPullback_dgPointsMap
      (spreadDiagonal X W (labelMap (ULiftHom.down.map f)))).w
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (isPullback_spreadDiagonal X W
        (surjective_labelMap (ULiftHom.down.map f))).w).trans (Category.assoc _ _ _).symm)))
  · obtain ⟨f, hf, hu⟩ := hu (ULiftHom.objDown J) x hx
    exact ⟨⟨f⟩, hf, fun g hg => ULift.ext _ _ (hu g.down hg)⟩

end LabelSet

end FurtherNotions

end
