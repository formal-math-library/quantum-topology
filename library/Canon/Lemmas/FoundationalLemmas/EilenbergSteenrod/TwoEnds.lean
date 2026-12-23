import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.UnitInterval

/-!
# Classes on the two ends of the segment

A contravariant functor `F` of pairs with values in modules that satisfies excision and vanishes on
`(pt, pt)` has, for each `y ∈ F(pt)`, a class on two points that is `0` at one and `y` at the
other.  If homotopic maps of a point into the segment induce the same map, such a class extends to
the segment only for `y = 0`.

## Main results

* `exists_class`: the class with values `0` and `y`.
* `eq_zero_of_extends`: if it extends to the segment, `y = 0`.
-/

open CategoryTheory Opposite Topology

namespace FoundationalLemmas.EilenbergSteenrod.TwoEnds

open TopPair (incl diag j ofSubset)
open TopPair.GeneralizedCohomologyTheory (excisionMap)

/-- The one-point space. -/
abbrev onePoint : TopCat.{0} := TopCat.of PUnit.{1}

/-- The two-point space. -/
abbrev twoPoints : TopCat.{0} := TopCat.of Bool

/-- The unit interval as a space. -/
abbrev unitSegment : TopCat.{0} := TopCat.of unitInterval

/-- The map of the one-point space with value `x`. -/
def point {X : TopCat.{0}} (x : X) : onePoint ⟶ X :=
  TopCat.ofHom (ContinuousMap.const _ x)

/-- The inclusion of the two ends in the segment. -/
def endsMap : twoPoints ⟶ unitSegment :=
  TopCat.ofHom ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩

/-- The two ends are an embedded subspace of the segment. -/
theorem isEmbedding_endsMap : IsEmbedding endsMap :=
  (endsMap.hom.continuous.isClosedEmbedding (by
    intro a b h
    cases a <;> cases b <;> simp_all [endsMap])).isEmbedding

/-- The segment with its two ends. -/
abbrev endsPair : TopPair.{0} := TopPair.of endsMap isEmbedding_endsMap

/-- The shrinking `(t, x) ↦ (1 - t) x` of the segment to its first end. -/
def squeeze : ContinuousMap.Homotopy (ContinuousMap.id unitSegment)
    (ContinuousMap.const unitSegment (endsMap false)) where
  toFun p := unitInterval.symm p.1 * p.2
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  map_zero_left (x : unitInterval) := Subtype.ext (by
    change (1 - ((0 : unitInterval) : ℝ)) * (x : ℝ) = (x : ℝ)
    simp)
  map_one_left (x : unitInterval) := Subtype.ext (by
    change (1 - ((1 : unitInterval) : ℝ)) * (x : ℝ) = ((0 : unitInterval) : ℝ)
    simp)

/-- The segment as a homotopy between the maps of the point to its two ends. -/
def path : ContinuousMap.Homotopy (point (endsMap false)).hom (point (endsMap true)).hom where
  toFun p := p.1
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- The subset of the first of the two points. -/
abbrev falseSet : Set twoPoints := {false}

/-- The second point, as the pair that excision of the first leaves. -/
abbrev truePair : TopPair.{0} :=
  ofSubset (X := TopCat.of ↥falseSetᶜ) (Subtype.val ⁻¹' falseSet)

/-- The closure of the first point lies in its interior. -/
theorem closure_falseSet_subset : closure falseSet ⊆ interior falseSet := by
  rw [(isClosed_discrete falseSet).closure_eq, (isOpen_discrete falseSet).interior_eq]

/-- The map of `(pt, ∅)` onto the second point. -/
def truePoint : incl.obj onePoint ⟶ truePair :=
  TopPair.ofHom (point (X := TopCat.of ↥falseSetᶜ) ⟨true, by simp [falseSet]⟩)
    (TopCat.isInitialPEmpty.to _) (by ext x; exact x.elim)

/-- The map of the second point to `(pt, ∅)`. -/
def trueToPoint : truePair ⟶ incl.obj onePoint :=
  have : IsEmpty ↥(Subtype.val ⁻¹' falseSet : Set ↥falseSetᶜ) := ⟨fun x => x.1.2 x.2⟩
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
    (TopCat.ofHom ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩)
    (by ext x; exact isEmptyElim (α := ↥(Subtype.val ⁻¹' falseSet : Set ↥falseSetᶜ)) x)

/-- The map of `(pt, pt)` onto the first point. -/
def falsePoint : diag.obj onePoint ⟶ ofSubset falseSet :=
  TopPair.ofHom (point false) (point (X := TopCat.of falseSet) ⟨false, rfl⟩) (by ext; rfl)

variable {R : Type} [Ring R] (F : TopPair.{0}ᵒᵖ ⥤ ModuleCat.{0} R)

/-- A composite acts as the composite of the actions. -/
theorem map_comp_apply {P Q S : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ S) (z : F.obj (op S)) :
    (F.map (f ≫ g).op).hom z = (F.map f.op).hom ((F.map g.op).hom z) := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- The identity acts as the identity. -/
theorem map_id_apply {P : TopPair.{0}} (z : F.obj (op P)) : (F.map (𝟙 P).op).hom z = z := by
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Restriction of `F(pt)` to the whole point is the identity. -/
theorem restrict_onePoint (y : F.obj (op (incl.obj onePoint))) :
    (F.map (incl.map (𝟙 onePoint)).op).hom y = y := by
  rw [CategoryTheory.Functor.map_id]
  exact map_id_apply F y

/-- If `j^*` is injective and followed by restriction gives zero, then `F(pt, pt) = 0`. -/
theorem eq_zero_diag (hinj : Function.Injective (F.map (j (diag.obj onePoint)).op).hom)
    (hzero : ∀ x, (F.map (incl.map (𝟙 onePoint)).op).hom
      ((F.map (j (diag.obj onePoint)).op).hom x) = 0)
    (x : F.obj (op (diag.obj onePoint))) : x = 0 :=
  hinj (((restrict_onePoint F _).symm.trans (hzero x)).trans (map_zero _).symm)

/-- For each `y` there is a class on two points with values `0` and `y`. -/
theorem exists_class (hexc : IsIso (F.map (excisionMap twoPoints falseSet falseSet).op))
    (hdiag : ∀ x : F.obj (op (diag.obj onePoint)), x = 0) (y : F.obj (op (incl.obj onePoint))) :
    ∃ x : F.obj (op (incl.obj twoPoints)),
      (F.map (incl.map (point false)).op).hom x = 0 ∧
        (F.map (incl.map (point true)).op).hom x = y := by
  let ε := F.map (excisionMap twoPoints falseSet falseSet).op
  let w := (inv ε).hom ((F.map trueToPoint.op).hom y)
  refine ⟨(F.map (j (ofSubset falseSet)).op).hom w, ?_, ?_⟩
  · refine (map_comp_apply F (incl.map (point false)) (j (ofSubset falseSet)) w).symm.trans ?_
    have e : incl.map (point false) ≫ j (ofSubset falseSet) =
        j (diag.obj onePoint) ≫ falsePoint := by
      ext x
      · exact x.elim
      · rfl
    refine (congrArg (fun φ => (F.map φ.op).hom w) e).trans ?_
    exact (map_comp_apply F _ _ w).trans ((congrArg _ (hdiag _)).trans (map_zero _))
  · refine (map_comp_apply F (incl.map (point true)) (j (ofSubset falseSet)) w).symm.trans ?_
    have e : incl.map (point true) ≫ j (ofSubset falseSet) =
        truePoint ≫ excisionMap twoPoints falseSet falseSet := by
      ext x
      · exact x.elim
      · rfl
    have hw : ε.hom w = (F.map trueToPoint.op).hom y := by
      change (inv ε ≫ ε).hom ((F.map trueToPoint.op).hom y) = _
      rw [IsIso.inv_hom_id]
      rfl
    have e' : truePoint ≫ trueToPoint = 𝟙 (incl.obj onePoint) := by
      ext x
      · exact x.elim
      · rfl
    exact ((congrArg (fun φ => (F.map φ.op).hom w) e).trans
      ((map_comp_apply F _ _ w).trans (congrArg _ hw))).trans
        (((map_comp_apply F _ _ y).symm.trans
          (congrArg (fun φ => (F.map φ.op).hom y) e')).trans (map_id_apply F y))

/-- A class on the two ends that is `0` at the first and `y` at the second extends to the segment
only if `y = 0`, provided the two ends induce the same map. -/
theorem eq_zero_of_extends
    (hpath : F.map (incl.map (point (endsMap false))).op =
      F.map (incl.map (point (endsMap true))).op)
    (z : F.obj (op (incl.obj unitSegment))) {y : F.obj (op (incl.obj onePoint))}
    (hf : (F.map (incl.map (point false)).op).hom ((F.map (incl.map endsMap).op).hom z) = 0)
    (ht : (F.map (incl.map (point true)).op).hom ((F.map (incl.map endsMap).op).hom z) = y) :
    y = 0 := by
  have h : ∀ b, (F.map (incl.map (point b)).op).hom ((F.map (incl.map endsMap).op).hom z) =
      (F.map (incl.map (point (endsMap b))).op).hom z := fun b =>
    (map_comp_apply F _ _ z).symm.trans
      (congrArg (fun φ => (F.map φ.op).hom z)
        ((incl.map_comp (point b) endsMap).symm.trans (congrArg incl.map (by ext; rfl))))
  exact ht.symm.trans
    (((h true).trans ((congrArg (fun φ => φ.hom z) hpath).symm.trans (h false).symm)).trans hf)

end FoundationalLemmas.EilenbergSteenrod.TwoEnds
