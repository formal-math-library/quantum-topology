import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.UnitInterval

/-!
# The segment relative to its half-open part

The pair `([0, 1], (0, 1])` is contractible onto `(pt, pt)` through maps of pairs, and cutting out
`(0, 1]` leaves `({0}, ∅)`.  The closure of `(0, 1]` is not in its interior, so excision does not
apply here; a functor of pairs that had it would vanish on a point.

## Main results

* `contractionHomotopy`: the contraction.
* `excisedIso`: `({0}, ∅) ≅ (pt, ∅)`.
* `subsingleton_halfOpenPair`, `subsingleton_point`: the two consequences for a functor of pairs.
-/

open CategoryTheory Opposite

namespace FoundationalLemmas.EilenbergSteenrod.HalfOpen

open TopPair (incl diag ofSubset)
open TopPair.GeneralizedCohomologyTheory (excisionMap)

/-- The interval `[0, 1]` as a space. -/
abbrev intervalSpace : TopCat.{0} := TopCat.of unitInterval

/-- The half-open part `(0, 1]` of `[0, 1]`. -/
def halfOpen : Set intervalSpace := {x | 0 < (x : ℝ)}

/-- `(0, 1]` is open in `[0, 1]`. -/
theorem isOpen_halfOpen : IsOpen halfOpen :=
  isOpen_lt continuous_const continuous_subtype_val

/-- The contraction `(t, x) ↦ 1 - (1 - t)(1 - x)` of `[0, 1]` onto `1`. -/
def contraction : C(unitInterval × unitInterval, unitInterval) where
  toFun p := ⟨1 - (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)),
    by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2],
    by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The contraction keeps `(0, 1]` inside `(0, 1]`. -/
theorem contraction_mem (t : unitInterval) (x : halfOpen) :
    contraction (t, x.1) ∈ halfOpen := by
  have hx : (0 : ℝ) < (x.1 : ℝ) := x.2
  change (0 : ℝ) < 1 - (1 - (t : ℝ)) * (1 - (x.1 : ℝ))
  nlinarith [t.2.1, t.2.2, x.1.2.1, x.1.2.2]

/-- The point `0`, the one point of `[0, 1] - (0, 1]`. -/
def zeroPt : ↥halfOpenᶜ := ⟨0, fun h => lt_irrefl (0 : ℝ) h⟩

/-- The one-point space. -/
abbrev ptSpace : TopCat.{0} := TopCat.of PUnit.{1}

/-- The pair `([0, 1], (0, 1])`. -/
abbrev halfOpenPair : TopPair.{0} := ofSubset halfOpen

/-- The map of pairs `([0, 1], (0, 1]) → (pt, pt)`. -/
def toPt : halfOpenPair ⟶ diag.obj ptSpace :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
    (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext; rfl)

/-- The map of pairs `(pt, pt) → ([0, 1], (0, 1])` at the point `1`. -/
def fromPt : diag.obj ptSpace ⟶ halfOpenPair :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ 1))
    (TopCat.ofHom (ContinuousMap.const _ ⟨1, show (0 : ℝ) < 1 from one_pos⟩)) (by ext; rfl)

/-- The identity of `([0, 1], (0, 1])` is homotopic, as a map of pairs, to the constant map at
`1`, which factors through `(pt, pt)`. -/
def contractionHomotopy : TopPair.Homotopy (𝟙 halfOpenPair) (toPt ≫ fromPt) where
  fst :=
    { toContinuousMap := contraction
      map_zero_left := fun (x : unitInterval) => Subtype.ext (by
        change 1 - (1 - ((0 : unitInterval) : ℝ)) * (1 - (x : ℝ)) = (x : ℝ)
        simp)
      map_one_left := fun (x : unitInterval) => Subtype.ext (by
        change 1 - (1 - ((1 : unitInterval) : ℝ)) * (1 - (x : ℝ)) = ((1 : unitInterval) : ℝ)
        simp) }
  snd :=
    { toFun := fun p => ⟨contraction (p.1, p.2.1), contraction_mem p.1 p.2⟩
      continuous_toFun := Continuous.subtype_mk (contraction.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun x => Subtype.ext (Subtype.ext (by
        change 1 - (1 - ((0 : unitInterval) : ℝ)) * (1 - (x.1 : ℝ)) = (x.1 : ℝ)
        simp))
      map_one_left := fun x => Subtype.ext (Subtype.ext (by
        change 1 - (1 - ((1 : unitInterval) : ℝ)) * (1 - (x.1 : ℝ)) = ((1 : unitInterval) : ℝ)
        simp)) }
  w := by
    ext p
    rfl

/-- The pair `([0, 1] - (0, 1], (0, 1] - (0, 1]) = ({0}, ∅)`, source of the excision map. -/
abbrev excisedPair : TopPair.{0} := ofSubset (X := TopCat.of ↥halfOpenᶜ) {x | x.1 ∈ halfOpen}

/-- The map of pairs `(pt, ∅) → ({0}, ∅)`. -/
def ptToExcised : incl.obj ptSpace ⟶ excisedPair :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ zeroPt)) (TopCat.isInitialPEmpty.to _)
    (by ext x; exact x.elim)

/-- The map of pairs `({0}, ∅) → (pt, ∅)`. -/
def excisedToPt : excisedPair ⟶ incl.obj ptSpace :=
  haveI : IsEmpty ↥{x : ↥halfOpenᶜ | x.1 ∈ halfOpen} := ⟨fun x => x.1.2 x.2⟩
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
    (TopCat.ofHom ⟨fun x => isEmptyElim x, continuous_def.2 fun s _ => by
      convert isOpen_empty
      exact Set.eq_empty_of_isEmpty _⟩)
    (by ext x; exact isEmptyElim (α := ↥{x : ↥halfOpenᶜ | x.1 ∈ halfOpen}) x)

/-- The pair `({0}, ∅)` is isomorphic to `(pt, ∅)`. -/
def excisedIso : excisedPair ≅ incl.obj ptSpace where
  hom := excisedToPt
  inv := ptToExcised
  hom_inv_id := by
    ext x
    · exact absurd (show (x : ↥{x : ↥halfOpenᶜ | x.1 ∈ halfOpen}).1.1 ∈ halfOpen from x.2)
        (show (x : ↥{x : ↥halfOpenᶜ | x.1 ∈ halfOpen}).1.1 ∉ halfOpen from x.1.2)
    · obtain ⟨⟨v, hv⟩, hx⟩ := x
      have hx' : ¬ (0 : ℝ) < v := hx
      apply Subtype.ext
      apply Subtype.ext
      exact le_antisymm hv.1 (not_lt.1 hx')
  inv_hom_id := by
    ext x
    · exact x.elim
    · rfl

variable {R : Type} [Ring R] (F : TopPair.{0}ᵒᵖ ⥤ ModuleCat.{0} R)

/-- If `F(pt, pt) = 0` and the identity of `([0, 1], (0, 1])` acts as the constant map at `1`,
then `F([0, 1], (0, 1]) = 0`. -/
theorem subsingleton_halfOpenPair (hdiag : Subsingleton (F.obj (op (diag.obj ptSpace))))
    (hmap : F.map (𝟙 halfOpenPair).op = F.map (toPt ≫ fromPt).op) :
    Subsingleton (F.obj (op halfOpenPair)) := by
  suffices h : ∀ x : F.obj (op halfOpenPair), x = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro x
  calc x = (F.map (𝟙 halfOpenPair).op).hom x := by rw [op_id, F.map_id]; rfl
    _ = (F.map (toPt ≫ fromPt).op).hom x := by rw [hmap]
    _ = (F.map toPt.op).hom ((F.map fromPt.op).hom x) := by rw [op_comp, F.map_comp]; rfl
    _ = 0 := by rw [Subsingleton.elim ((F.map fromPt.op).hom x) 0, map_zero]

/-- If `F([0, 1], (0, 1]) = 0` and cutting out `(0, 1]` induces an isomorphism, then
`F(pt) = 0`. -/
theorem subsingleton_point (hpair : Subsingleton (F.obj (op halfOpenPair)))
    (hexc : IsIso (F.map (excisionMap intervalSpace halfOpen halfOpen).op)) :
    Subsingleton (F.obj (op (incl.obj ptSpace))) := by
  have e := (asIso (F.map (excisionMap intervalSpace halfOpen halfOpen).op) ≪≫
    (F.mapIso excisedIso.op).symm).toLinearEquiv
  exact e.symm.toEquiv.subsingleton

end FoundationalLemmas.EilenbergSteenrod.HalfOpen
