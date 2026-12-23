/-
Long necks over a part of an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Cuts in a part of a neck

A neck joins the end of a four-orbifold, and another neck joins only a part of this end.  If the
sections are cut at the same times, the pieces over the second end are the restrictions of the
pieces over the first one.

## Main results

* `FurtherProofs.Orbifold.LongNeck.cutJets_cut`: **the pieces of a section.**
* `FurtherProofs.Orbifold.LongNeck.glueF_cutLp`: sections which live on the part are glued.
-/

open MeasureTheory Set
open FurtherProofs.PropertyP (neckLeft)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁]
  [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₁ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {R' : Type*} [TopologicalSpace R'] [OrbifoldSpace I₁ R']
  [MeasurableSpace R'] [BorelSpace R'] [T2Space R'] {n : ℕ} {T : MetricFrame I M n}
  {TL : MetricFrame I' L n} {TR : MetricFrame I₁ R n} {TR' : MetricFrame I₁ R' n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {F : MetricBundle T V} {FL : MetricBundle TL V}
  {FR : MetricBundle TR V} {FR' : MetricBundle TR' V} {s s₁ : L → ℝ} {t : R → ℝ} {t' : R' → ℝ}
  {r δ : ℝ} {X : LongNeck TL s TR t T r} {X' : LongNeck TL s₁ TR' t' T r}
  {hL : FL.IsIdentification F X.left} {hL' : FL.IsIdentification F X'.left}
  {hR : FR.IsIdentification F X.right} {hR' : FR'.IsIdentification F X'.right}
  {j : OpenPartialHomeomorph R' R}
  (h : TR'.IsSharedCutoff TR j δ (fun _ => 1) (j.target.indicator fun _ => 1))
  (hj : FR'.IsIdentification FR j) (hX : ∀ x, X'.right x = X.right (j x)) (ht : ∀ x, t' x = t (j x))
include hX ht

/-- **The pieces of a section** over the part. -/
theorem cutJets_cut (u : F.jets) :
    h.cutJets hj ((X.pieces W hL hR).cut u).2 = ((X'.pieces W hL' hR').cut u).2 := by
  refine FR'.injective_jetValue (((h.jetValue_cutJets hj _).trans (congrArg (h.cutLp V)
    (X.swap.isSharedCutoff.jetValue_cutJets hR u))).trans ((Lp.ext ?_).trans
      (X'.swap.isSharedCutoff.jetValue_cutJets hR' u).symm))
  filter_upwards [X.swap.isSharedCutoff.coeFn_cutLp_cutLp h (F.jetValue u),
    X'.swap.isSharedCutoff.coeFn_cutLp (F.jetValue u)] with x h1 h2
  rw [h1, h2, one_mul, ht]
  exact congrArg (_ • F.jetValue u ·) (hX x).symm

include h in
/-- **Functions on the part** are glued. -/
theorem glueF_cutLp (f : Lp W 2 TR'.volume) :
    (X.pieces W hL hR).glueF (0, h.symm.cutLp W f) = (X'.pieces W hL' hR').glueF (0, f) := by
  change X.isSharedCutoff.symm.cutLp W 0 + X.swap.isSharedCutoff.symm.cutLp W (h.symm.cutLp W f) =
    X'.isSharedCutoff.symm.cutLp W 0 + X'.swap.isSharedCutoff.symm.cutLp W f
  rw [map_zero, map_zero, zero_add, zero_add]
  refine Lp.ext ?_
  filter_upwards [h.symm.coeFn_cutLp_cutLp X.swap.isSharedCutoff.symm f,
    X'.swap.isSharedCutoff.symm.coeFn_cutLp f] with y h1 h2
  rw [h1, h2]
  have hs (x : R') : x ∈ X'.right.source ↔ j x ∈ X.right.source := by
    rw [X.isNeckHalf_right.source_eq, X'.isNeckHalf_right.source_eq]
    exact Eq.to_iff (congrArg (· < 2 * r) (ht x))
  by_cases hy : y ∈ X'.right.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X'.right.source, X'.right x = y :=
      ⟨_, X'.right.map_target hy, X'.right.right_inv hy⟩
    have h3 : neckLeft (X'.swap.time (X'.right x) / r) =
        neckLeft (X.swap.time (X.right (j x)) / r) :=
      ((X'.swap.isSharedCutoff.apply_eq x hx).trans (by rw [ht])).trans
        (X.swap.isSharedCutoff.apply_eq (j x) ((hs x).1 hx)).symm
    have h4 : X.right.symm (X.right (j x)) = j x := X.right.left_inv ((hs x).1 hx)
    have h5 : X'.right.symm (X'.right x) = x := X'.right.left_inv hx
    have h6 : x ∈ j.source := by
      by_contra h6
      exact one_ne_zero (h.eq_zero h6)
    change (neckLeft (X.swap.time (X'.right x) / r) *
      j.target.indicator (fun _ => 1) (X.right.symm (X'.right x))) •
        f (j.symm (X.right.symm (X'.right x))) =
      neckLeft (X'.swap.time (X'.right x) / r) • f (X'.right.symm (X'.right x))
    rw [h3, h5, hX, h4, indicator_of_mem (j.map_source h6), mul_one, j.left_inv h6]
  · rw [X'.swap.isSharedCutoff.symm.eq_zero hy, zero_smul]
    by_cases hy' : y ∈ X.right.target
    · have h3 : X.right.symm y ∉ j.target := fun h3 => hy <| by
        have h4 : j (j.symm (X.right.symm y)) = X.right.symm y := j.right_inv h3
        have h5 := X'.right.map_source ((hs (j.symm (X.right.symm y))).2
          (h4.symm ▸ X.right.map_target hy'))
        rwa [hX, h4, X.right.right_inv hy'] at h5
      change (neckLeft (X.swap.time y / r) * j.target.indicator (fun _ => 1) (X.right.symm y)) •
        f (j.symm (X.right.symm y)) = 0
      rw [indicator_of_notMem h3, mul_zero, zero_smul]
    · rw [X.swap.isSharedCutoff.symm.eq_zero hy', zero_mul, zero_smul]

end FurtherProofs.Orbifold.LongNeck
