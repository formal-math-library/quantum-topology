/-
The values of unlinks in `gl₂` link homology.
-/
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Split
import Canon.Lemmas.Lasagna.TwoHandle.Value

/-!
# The values of unlinks

Over a field, `gl₂` link homology has one line on the empty link, spanned by the empty diagram, and
on the round unknot one line in each of the bidegrees `(0, ±1)`, the upper one spanned by a dot;
split diagrams multiply as tensor products do.  The lemmas on dots, necks and parallel strands use
these facts alone, so they hold for every lasagna algebra that has them.

## Main definition and results

* `Lasagna.Theory.HasUnlinkValues A`: these facts.
* `Lasagna.Theory.HasUnlinkValues.exists_isDot_and_spans`: the dot spans all but the lower line.
* `Lasagna.Theory.HasUnlinkValues.isNeckCutting`.
-/

open scoped DirectSum TensorProduct

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [Field k]

/-- The lasagna algebra `A` over the field `k` has **the values of `gl₂` homology on unlinks**: the
empty diagram spans the homology of the empty link and is not zero, the round unknot has a dot and
one line at most in each of the bidegrees `(0, ±1)`, nothing elsewhere, and the multiplication of a
split diagram is a tensor product. -/
structure HasUnlinkValues (A : Theory.{0} k 2) : Prop where
  /-- The empty diagram is not zero. -/
  unitClass_ne_zero : A.unitClass ≠ 0
  /-- The classes of the empty link are multiples of that of the empty diagram. -/
  unitSpans : A.UnitSpans
  /-- The empty link has classes in the bidegree `(0, 0)` only. -/
  eq_zero_of_empty : ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0
  /-- There is a dot. -/
  exists_isDot : ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x
  /-- The unknot has classes in the bidegrees `(0, ±1)` only. -/
  eq_zero_of_unknot : ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p ≠ (0, 1) → p ≠ (0, -1) → y = 0
  /-- In every bidegree a class of the unknot that is not zero spans. -/
  exists_smul_eq_of_unknot : ∀ (p : ℤ × ℤ) (z y : A.space roundUnknot p), z ≠ 0 →
    ∃ c : k, c • z = y
  /-- The multiplication of a split diagram is bijective on the tensor product. -/
  bijective_totalEvaluate : ∀ {L : Bool → SphereLink} {T : SphereLink} {E : Diagram L T},
    E.IsSplit → Function.Bijective (A.totalEvaluate E)

variable {A : Theory.{0} k 2}

/-- A dot is not zero, if the empty diagram is not. -/
theorem IsDot.ne_zero {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    (h : A.unitClass ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  have h' := hx E hE Diagram.noBalls Diagram.noBalls_carrier
  rw [(A.evaluate E _).map_coord_zero () rfl, map_zero,
    A.of_evaluate_noBalls Diagram.noBalls Diagram.noBalls_carrier] at h'
  exact h h'.symm

namespace HasUnlinkValues

variable (hA : A.HasUnlinkValues)

include hA

/-- Some dot spans the homology of the unknot outside the bidegree `(0, -1)`. -/
theorem exists_isDot_and_spans :
    ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x ∧
      ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), (p.1 = 0 ∧ p.2 < ((2 : ℕ) : ℤ) - 1) ∨
        ∃ c : k, DirectSum.of (fun q => A.space roundUnknot q) p y =
          c • DirectSum.of (fun q => A.space roundUnknot q) (0, ((2 : ℕ) : ℤ) - 1) x := by
  obtain ⟨x, hx⟩ := hA.exists_isDot
  refine ⟨x, hx, fun p y => ?_⟩
  by_cases hp : p = (0, ((2 : ℕ) : ℤ) - 1)
  · subst hp
    obtain ⟨c, rfl⟩ := hA.exists_smul_eq_of_unknot _ x y (hx.ne_zero hA.unitClass_ne_zero)
    exact Or.inr ⟨c, by simp only [← DirectSum.lof_eq_of k, map_smul]⟩
  by_cases hp' : p = (0, -1)
  · exact Or.inl ⟨congrArg Prod.fst hp', by rw [hp']; norm_num⟩
  · exact Or.inr ⟨0, by rw [hA.eq_zero_of_unknot p y hp hp', map_zero, zero_smul]⟩

/-- The values on unlinks are what the two-handle formula uses. -/
theorem isNeckCutting : A.IsNeckCutting where
  span_split _ hE := A.span_evaluate_eq_top (hA.bijective_totalEvaluate hE).2
  exists_isDot := hA.exists_isDot_and_spans
  eq_zero_of_neg p y hp := hA.eq_zero_of_empty p y fun h => by
    rw [h] at hp
    exact lt_irrefl _ hp

end HasUnlinkValues

end Lasagna.Theory

end
