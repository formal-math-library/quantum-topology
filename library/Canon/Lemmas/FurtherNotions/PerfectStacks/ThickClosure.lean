import Canon.Lemmas.FurtherTheory.InfinityCat.CompactThickClosure
import Canon.Lemmas.FurtherTheory.InfinityCat.DetectingShifts
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.FurtherNotions.PerfectStacks.AffinePerfect

/-!
# Perfect modules form the thick closure of the algebra

Over a semifree commutative dg algebra the perfect modules are the dualisable ones.  They form the
smallest class of modules that contains the algebra and is closed under shifts, finite colimits and
retracts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Section 3.1.

## Main results

* `FurtherNotions.PerfectModules.isPerfect_iff_isDualisable`.
* `FurtherNotions.PerfectModules.isDualisable_iff_forall_mem`: the thick closure.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat Limits Simplicial MonoidalCategory
open DerivedGeometry DerivedGeometry.SemifreeModule InfinityCat.Operators
open scoped Cardinal

namespace FurtherNotions.PerfectModules

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A semifree module is perfect exactly when it is dualisable. -/
theorem isPerfect_iff_isDualisable (M : SemifreeModule R.1.obj) :
    M.toDGModule.IsPerfect ↔ IsDualisable (modProj (algebraVertex R)) (moduleObject R M) :=
  ⟨fun h => isDualisable_of_isRetractOfFinite ((isPerfect_iff_isRetractOfFinite M).1 h),
    fun h => (isRetractOfFinite_of_isDualisable M h).isPerfect⟩

/-- **The dualisable modules form the thick closure of the algebra**: the smallest class of modules
that contains the algebra and is closed under shifts, finite colimits and retracts. -/
theorem isDualisable_iff_forall_mem {x : (moduleCategory R) _⦋0⦌} :
    IsDualisable (modProj (algebraVertex R)) x ↔
      ∀ Q : Set ((moduleCategory R) _⦋0⦌),
        (∀ {x}, IsUnitVertex (modProj (algebraVertex R)) x.1 → x ∈ Q) →
        (∀ {n : ℤ} {x y}, IsShift (moduleCategory R) n x y → x ∈ Q → y ∈ Q) →
        (∀ {N : SSet.{u + 1}} [N.Finite] {h : N ⊗ Δ[1] ⟶ moduleCategory R} {x},
          IsColimitCocone h x → (∀ i, (ι₀ ≫ h).app _ i ∈ Q) → x ∈ Q) →
        (∀ {x y : (moduleCategory R) _⦋0⦌}, Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q) →
          x ∈ Q := by
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  obtain ⟨hcg, hc⟩ := compactlyGenerated_modTensorCategory R
  have hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (moduleCategory R) :=
    hasColimitsOfShape_of_isCocomplete.{u} hcg.2.1 fun n =>
      have : _root_.Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
      Countable.toSmall _
  have : _root_.Finite (SemifreeModule.unit R.1.obj).basis :=
    inferInstanceAs (_root_.Finite PUnit.{u + 1})
  have hU := isDualisable_of_finite (SemifreeModule.unit R.1.obj)
  refine ⟨fun hx Q hunit hshift hfin hret => ?_, fun h => ?_⟩
  · obtain ⟨S, hSsmall, hS, hSdet⟩ := FurtherTheory.exists_detectsInvertible_shifts.{u} hst
      fun X hX => isZero_of_forall_isShift_unit R hX
    refine FurtherTheory.mem_of_isCardinalCompact_of_finiteColimits.{u} hcg.2.1 hcg.2.2.1 S
      (fun s hs => ?_) hSdet (fun s hs => ?_) (fun N _ _ _ => hfin) hret ((hc x).2 hx)
    · obtain ⟨n, hn⟩ := hS s hs
      exact (hn.isCardinalCompact_iff hst hp).1 ((hc _).2 hU)
    · obtain ⟨n, hn⟩ := hS s hs
      exact hshift hn (hunit (isUnitVertex_unitObject R))
  · exact h {x | IsDualisable (modProj (algebraVertex R)) x}
      (fun hx => isDualisable_of_isUnitObject (C := modTensorCategory R) (hx.isUnitObject _))
      (fun hn hx => (hc _).1 ((hn.isCardinalCompact_iff hst hp).1 ((hc _).2 hx)))
      (fun hh hk => (hc _).1 (hh.isCardinalCompact Cardinal.isRegular_aleph0.{u}
        (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0) fun i => (hc _).2 (hk i)))
      fun r hx => (hc _).1 (isCardinalCompact_of_retract r ((hc _).2 hx))

end FurtherNotions.PerfectModules
