import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.CircleBundle
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic

/-!
# The positive line bundle of a prequantised moduli space

Where the complex structure of a point of Teichmüller space has holomorphic coordinates on the
irreducible locus of a prequantised moduli space, the prequantum circle bundle is the circle bundle
of a positive holomorphic line bundle, in the sense of charts and frames.

## Main definition

* `FurtherTheory.Faithful.IsPrequantumLine`

## Main results

* `FurtherTheory.Faithful.exists_isPrequantumLine`: the line bundle.
* `FurtherTheory.Faithful.IsPrequantumLine.mem_smoothSections_iff`,
  `FurtherTheory.Faithful.IsPrequantumLine.mem_holomorphicSections_iff`,
  `FurtherTheory.Faithful.IsPrequantumLine.mem_verlindeFibre_iff`: its sections.
* `FurtherTheory.Faithful.IsPrequantumLine.levi_weight`: its curvature.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}

variable (Q h hh) in
/-- The line bundle `L` is the prequantum line bundle over the irreducible locus, for the complex
structure of a point of Teichmüller space. -/
def IsPrequantumLine {m : ℕ} (L : letI := Q.charted
    PositiveLine (moduliDim g n) m (irreducibleModuli g n d) (IrrTotal Q)) : Prop :=
  letI := Q.charted
  L.IsLineOf (rotation Q.toPrequantumModuli) Q.projIrr Q.θ (Q.complexStructure h hh)

/-- **The prequantum line bundle is positive** for the complex structure of a point of Teichmüller
space with holomorphic coordinates. -/
theorem exists_isPrequantumLine (hQ : letI := Q.charted
    ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) m) :
    letI := Q.charted
    ∃ L : PositiveLine (moduliDim g n) ((n ^ 2 - 1) * (g - 1)) (irreducibleModuli g n d)
      (IrrTotal Q), IsPrequantumLine Q h hh L := by
  let := Q.charted
  have := Q.isManifold
  refine (isCircleConnection Q.toPrequantumModuli).exists_positiveLine (Ω := Q.symplecticForm)
    Q.curvature (form_complexStructure Q h hh)
    (fun m X hX => form_complexStructure_pos Q h hh m hX) (fun m => ?_) (by simp)
    fun m => exists_isHolomorphicChart (hQ m) (by simp)
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective m.1
  exact ⟨⟨p, hp ▸ m.2⟩, Subtype.ext hp⟩

namespace IsPrequantumLine

variable {m : ℕ} {L : letI := Q.charted
    PositiveLine (moduliDim g n) m (irreducibleModuli g n d) (IrrTotal Q)}
  (hL : IsPrequantumLine Q h hh L) {k : ℕ+} {s : IrrTotal Q → ℂ}
include hL

/-- **The smooth sections** of the powers of the line bundle. -/
theorem mem_smoothSections_iff :
    (letI := Q.charted; s ∈ L.smoothSections k) ↔ s ∈ Q.smoothSections k := by
  let := Q.charted
  have := Q.isManifold
  rw [PositiveLine.IsLineOf.mem_smoothSections_iff hL (isCircleConnection Q.toPrequantumModuli)]
  refine and_congr_right fun _ => ⟨fun h1 c p q hpq => ?_, fun h1 τ p => ?_⟩
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective c
    obtain rfl : rotation Q.toPrequantumModuli τ p = q := Subtype.ext hpq
    simpa only [Circle.coe_exp] using h1 τ p
  · simpa only [Circle.coe_exp] using h1 (Circle.exp τ) p (rotation Q.toPrequantumModuli τ p) rfl

/-- **The holomorphic sections** of the powers of the line bundle. -/
theorem mem_holomorphicSections_iff : (letI := Q.charted; s ∈ L.holomorphicSections k) ↔
    s ∈ Q.smoothSections k ∧ ∀ p, Q.IsHolomorphicAt h hh k s p := by
  let := Q.charted
  have := Q.isManifold
  rw [← hL.mem_smoothSections_iff]
  exact PositiveLine.IsLineOf.mem_holomorphicSections_iff hL
    (isCircleConnection Q.toPrequantumModuli)

/-- Where all representations are irreducible the holomorphic sections are the fibre of the Verlinde
bundle. -/
theorem mem_verlindeFibre_iff (hirr : irreducibleModuli g n d = Set.univ) :
    s ∈ Q.verlindeFibre k h hh ↔ (letI := Q.charted; s ∈ L.holomorphicSections k) := by
  rw [hL.mem_holomorphicSections_iff]
  refine ⟨fun hs => ⟨hs.1, hs.2.1⟩, fun hs => ⟨hs.1, hs.2, fun x => s ⟨x, hirr ▸ trivial⟩, ?_,
    fun p => rfl⟩⟩
  exact hs.1.1.continuous.comp (continuous_id.subtype_mk _)

/-- **The curvature** of the line bundle. -/
theorem levi_weight {x : irreducibleModuli g n d} {c : Fin m → ℂ}
    (hc : letI := Q.charted; c ∈ (L.chart x).target) : letI := Q.charted
    levi (L.weight x) c = kahlerMatrix (𝓡 (moduliDim g n)) Q.form (L.chart x).symm c := by
  let := Q.charted
  have := Q.isManifold
  exact PositiveLine.IsLineOf.levi_weight hL (isCircleConnection Q.toPrequantumModuli)
    (Ω := Q.symplecticForm) Q.curvature (form_complexStructure Q h hh)
    (fun m X hX => form_complexStructure_pos Q h hh m hX) hc

end IsPrequantumLine

end FurtherTheory.Faithful
