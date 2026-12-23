import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanIncidence
import Canon.LanglandsStatement.RestrictionFamily

/-!
# The tuples with a given set of entries

A non-empty finite set of points of a curve over a reduced algebra, indexed by itself, is the
universal tuple with this set of entries: any other is its composite with a unique surjection.
So the tuples with a given set of entries form a category with an initial object, as the Ran
space is the colimit of the powers of the curve.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2.

## Main results

* `LanglandsSpectral.exists_universal_tuple`: the universal tuple.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples are the points of the de Rham prestack of the marks. -/
abbrev tupleToMarks (ι : Type u) : (tuplesDeRham X ι).points ⟶
    ((functorDeRham k).obj (marks (Prestack.algebraPoints X) ι)).points :=
  (elementsToDeRham (tupleMarks X ι).hom).left

/-- A vertex over an element of a functor in its de Rham prestack. -/
theorem exists_functorDeRham_vertex {F : CommAlgCat.{u} k ⥤ Type u}
    (z : ((functorDeRham k).obj F).points _⦋0⦌) :
    ∃ (R : CommAlgCat.{u} k) (x : F.obj R),
      nerveEquiv z.1.1 = ⟨R, x⟩ :=
  ⟨(nerveEquiv z.1.1).1, (nerveEquiv z.1.1).2, rfl⟩

/-- **The finite subset indexed by itself is universal** among the tuples with it as set of
entries. -/
theorem exists_universal_tuple (S : (Prestack.ranSpace X).points _⦋0⦌) :
    ∃ (T : SurjectionIndex.{u}) (s : (tuplesDeRham X (ULift.down T).carrier).points _⦋0⦌),
      (Prestack.Hom.points (tupleRange X (ULift.down T).carrier)).app _ s = S ∧
      ∀ (I : SurjectionIndex.{u}) (t : (tuplesDeRham X (ULift.down I).carrier).points _⦋0⦌),
        (Prestack.Hom.points (tupleRange X (ULift.down I).carrier)).app _ t = S →
        ∃! f : I ⟶ T,
          (Prestack.Hom.points (tuplesDiagonal X (ULift.down f).toFun)).app _ s = t := by
  obtain ⟨⟨n, A⟩, hA⟩ := S
  obtain ⟨⟨R, U⟩, rfl⟩ := nerveEquiv.symm.surjective n
  have : Finite U.1 := U.2.1
  have : Nonempty U.1 := U.2.2.to_subtype
  have hbij : ∀ ι : Type u, Function.Bijective ((tupleToMarks X ι).app (op ⦋0⦌)) := fun ι => by
    have : IsIso (tupleToMarks X ι) := isIso_elementsToDeRham (tupleMarks X ι).hom
    exact (isIso_iff_bijective _).1 inferInstance
  let z : ((functorDeRham k).obj (marks (Prestack.algebraPoints X) U.1)).points _⦋0⦌ :=
    ⟨(nerveEquiv.symm ⟨R, fun i => i.1⟩, A), hA⟩
  obtain ⟨s, hs⟩ := (hbij U.1).2 z
  refine ⟨AsSmall.up.obj ⟨U.1⟩, s, ?_, fun I t ht => ?_⟩
  · refine (congrArg ((Prestack.Hom.points ((functorDeRham k).map (rangeMarks X U.1))).app _)
      hs).trans (Subtype.ext (Prod.ext ?_ rfl))
    refine ComposableArrows.ext₀ ?_
    exact congrArg (Sigma.mk R) (Subtype.ext Subtype.range_coe)
  obtain ⟨R', x, hx⟩ := exists_functorDeRham_vertex ((tupleToMarks X _).app _ t)
  have h₁ := congrArg (fun w : (Prestack.ranSpace X).points _⦋0⦌ => nerveEquiv w.1.1) ht
  have h₁' : (⟨R', (rangeMarks X (ULift.down I).carrier).app R' x⟩ :
      (finiteSubsets (Prestack.algebraPoints X)).Elements) = ⟨R, U⟩ := by
    refine Eq.trans ?_ (h₁.trans (Equiv.apply_symm_apply _ _))
    exact (congrArg (CategoryOfElements.map
      (rangeMarks X (ULift.down I).carrier)).obj hx).symm.trans rfl
  obtain ⟨rfl, hU⟩ := Sigma.mk.inj h₁'
  have hU' : Set.range x = U.1 := congrArg Subtype.val (eq_of_heq hU)
  have hA' : ((tupleToMarks X _).app _ t).1.2 = A :=
    congrArg (fun w : (Prestack.ranSpace X).points _⦋0⦌ => w.1.2) ht
  -- the diagonal of a map of labels composes the tuple with it
  have hdiag : ∀ φ : (ULift.down I).carrier → U.1,
      ((tupleToMarks X _).app _
        ((Prestack.Hom.points (tuplesDiagonal X φ)).app _ s)).1 =
        (nerveEquiv.symm ⟨R', fun i => (φ i).1⟩, A) := fun φ => by
    let δ : marks (Prestack.algebraPoints X) U.1 ⟶
        marks (Prestack.algebraPoints X) (ULift.down I).carrier :=
      { app _ := ↾fun y => y ∘ φ }
    have h := elementsToDeRham_naturality (tupleMarks X U.1).hom (tupleMarks X _).hom
      (tupleDiagonal X φ) δ rfl
    refine congrArg Subtype.val ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg CommaMorphism.left h) (op ⦋0⦌)) s).trans
        (congrArg ((Prestack.Hom.points ((functorDeRham k).map δ)).app _) hs)) |>.trans ?_
    exact Prod.ext (ComposableArrows.ext₀ rfl) rfl
  let g : I ⟶ AsSmall.up.obj (⟨U.1⟩ : FiniteSurjections.{u}) :=
    ULift.up ⟨fun i => ⟨x i, hU' ▸ Set.mem_range_self i⟩, fun ⟨a, ha⟩ => by
      obtain ⟨i, rfl⟩ := hU'.symm ▸ ha
      exact ⟨i, rfl⟩⟩
  refine ⟨g, (hbij _).1 (Subtype.ext ((hdiag _).trans (Prod.ext
    ((nerveEquiv.symm_apply_eq).2 hx.symm) hA'.symm))), fun f hf => ?_⟩
  have e := (hdiag (ULift.down f).toFun).symm.trans
    (congrArg (fun w => ((tupleToMarks X _).app _ w).1) hf)
  have e' := ((nerveEquiv.apply_symm_apply _).symm.trans
    (congrArg (fun w => nerveEquiv (Prod.fst w)) e)).trans hx
  refine ULift.ext _ _ (FiniteSurjections.Hom.ext (funext fun i => Subtype.ext ?_))
  exact congrFun (eq_of_heq (Sigma.mk.inj e').2) i

end LanglandsSpectral

end
