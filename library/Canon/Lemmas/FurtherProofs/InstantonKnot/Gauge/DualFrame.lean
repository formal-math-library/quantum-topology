/-
Frames of the bundle of a line which is dual to a submanifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reidentify

/-!
# The frame off a dual submanifold

A line which is dual to a submanifold of codimension two has a unit section off the submanifold.  So
its bundle of quaternion algebras has a frame there, which turns once about the submanifold.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.exists_isSmoothAt_const`: in suitable
  identifications of the fibres this frame consists of constants.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- Constants in the frame of a unit vector of the line. -/
private theorem isSmoothAt_lineTurn {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : M → Circle} {x : M}
    (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hi : F.IsSmooth fun x => U x (ofPair Complex.I 0))
    (hu : F.IsSmoothAt (fun x => U x (ofPair 0 (u x))) x) (q : ℍ[ℝ]) :
    F.IsSmoothAt (fun y => U y (lineTurn (u y) q)) x := by
  have h (i : Fin 4) := isSmoothAt_lineFrame hU hi hu i
  have hc (r : ℝ) (i : Fin 4) : F.IsSmoothAt (fun y => r • lineFrame U u i y) x :=
    .smul contMDiffAt_const (h i)
  refine ((((hc q.re 0).add (hc q.imI 1)).add (hc q.imJ 2)).add (hc q.imK 3)).congr_of_eventuallyEq
    (.of_forall fun y => ?_)
  simp only [lineFrame, ← map_smul, ← map_add]
  refine congrArg (U y) ?_
  ext <;> simp [lineTurn_apply] <;> ring

variable {w : Set M} {P : M → Matrix (Fin 2) (Fin 2) ℂ}

/-- **The frame off a dual submanifold** consists of constants in suitable identifications of the
fibres, and near the submanifold constants are to be turned with the line. -/
theorem IsOfLine.exists_isSmoothAt_const (h : F.IsOfLine P) (hP : IsLineOf I w P) :
    ∃ G : QuaternionBundle T, G.IsOfLine P ∧ (∀ x ∉ w, ∀ q, G.IsSmoothAt (fun _ => q) x) ∧
      ∀ x ∈ w, ∀ q, G.IsSmoothAt (fun y => lineTurn (direction (P y 0 1)) q) x := by
  classical
  borelize M
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  have hw (x : M) : s x 0 = 0 ↔ x ∈ w := by
    rw [← hP.eq_zero_iff, (hs x).apply_eq, mul_eq_zero, map_eq_zero, or_self]
  have hwc : IsClosed w := by
    have h1 := isClosed_singleton (x := (0 : ℂ)) |>.preimage (hP.contMDiff 0 0).continuous
    exact (Set.ext hP.eq_zero_iff : _ = w) ▸ h1
  have hw1 {x : M} (hx : x ∈ w) : s x 1 ≠ 0 := fun h1 => by
    simpa [(hw x).2 hx, h1] using (hs x).sum_eq
  -- the coordinate which is not zero
  let a (x : M) : Fin 2 := if x ∈ w then 1 else 0
  have ha (x : M) : s x (a x) ≠ 0 := by
    by_cases hx : x ∈ w
    · simpa [a, hx] using hw1 hx
    · simpa [a, hx] using (hw x).not.2 hx
  have h1 (q : ℍ[ℝ]) : lineTurn 1 q = q := by ext <;> simp [lineTurn_apply]
  have hU1 (x : M) : U x 1 = 1 :=
    (mul_eq_left₀ (show U x 1 ≠ 0 by simp)).1 (by rw [← hU, mul_one])
  let W (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U x).symm.trans (lineTurn (direction (s x (a x))))
  have hWU (x : M) (c : Circle) (q : ℍ[ℝ]) :
      W x (U x (lineTurn c q)) = lineTurn (direction (s x (a x)) * c) q := by
    simp [W, lineTurn_lineTurn]
  have hWs (x : M) (q : ℍ[ℝ]) : (W x).symm q = U x (lineTurn (direction (s x (a x)))⁻¹ q) :=
    (W x).symm_apply_eq.2 (by rw [hWU, mul_inv_cancel, h1])
  have hW (k : T.Index) (p : ℍ[ℝ]) :
      @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => F.turn k x ((W x).symm p) := by
    have h2 : StronglyMeasurable fun x => U x (ofPair 0 (conj (s x (a x)))) := by
      have h3 : (fun x => U x (ofPair 0 (conj (s x (a x))))) = w.piecewise
          (fun x => U x (ofPair 0 (conj (s x 1)))) fun x => U x (ofPair 0 (conj (s x 0))) :=
        funext fun x => by by_cases hx : x ∈ w <;> simp [a, hx]
      exact h3 ▸ (hf 1).stronglyMeasurable.piecewise hwc.measurableSet (hf 0).stronglyMeasurable
    have h3 (x : M) : (W x).symm p = p.re • U x 1 + p.imI • U x (ofPair Complex.I 0) +
        (p.imJ • U x 1 + p.imK • U x (ofPair Complex.I 0)) *
          (‖U x (ofPair 0 (conj (s x (a x))))‖⁻¹ • U x (ofPair 0 (conj (s x (a x))))) := by
      simp only [hWs, LinearIsometryEquiv.norm_map, norm_ofPair_zero, Complex.norm_conj,
        ← map_smul, ← map_add, ← hU]
      refine congrArg (U x) ?_
      have h4 : ‖s x (a x)‖⁻¹ • ofPair 0 (conj (s x (a x))) =
          ofPair 0 ((direction (s x (a x)))⁻¹ : Circle) := by
        rw [inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (ha x)), Circle.coe_inv_eq_conj]
        conv_lhs => rw [← norm_mul_direction (s x (a x))]
        ext <;> simp
      rw [h4]
      ext <;> simp [lineTurn_apply] <;> ring
    have h4 : StronglyMeasurable fun x => (W x).symm p := by
      simp only [h3, hU1]
      have h5 := hi.stronglyMeasurable
      exact (stronglyMeasurable_const.add (h5.const_smul p.imI)).add ((stronglyMeasurable_const.add
        (h5.const_smul p.imK)).mul (h2.norm.inv₀.smul h2))
    have h5 := F.stronglyMeasurable_turn k h4
    borelize ℍ[ℝ]
    rw [← BorelSpace.measurable_eq (α := M)]
    exact h5.measurable
  have hWm (x : M) (p q : ℍ[ℝ]) : W x (p * q) = W x p * W x q := by
    obtain ⟨p, rfl⟩ := (U x).surjective p
    obtain ⟨q, rfl⟩ := (U x).surjective q
    simp [W, ← hU, lineTurn_mul]
  let G : QuaternionBundle T :=
    { toMetricBundle := F.toMetricBundle.reidentify W hW
      turn_mul := fun k x p q => (congrArg (F.turn k x) ((W x).symm_apply_eq.2
        (by simp [hWm]))).trans (F.turn_mul k x _ _)
      form_mul := F.form_mul }
  have hG {f : M → ℍ[ℝ]} {x : M} : G.IsSmoothAt (fun y => W y (f y)) x ↔ F.IsSmoothAt f x :=
    MetricBundle.isSmoothAt_reidentify hW
  refine ⟨G, ⟨fun x => (U x).trans (W x), s, ?_, hs, ?_, ?_⟩, fun x hx q => ?_, fun x hx q => ?_⟩
  · exact fun x p q => by simp [hU, hWm]
  · exact MetricBundle.isSmooth_iff.2 fun x => hG.2 (hi.isSmoothAt x)
  · exact fun a => MetricBundle.isSmooth_iff.2 fun x => hG.2 ((hf a).isSmoothAt x)
  · refine (hG.2 (isSmoothAt_lineTurn hU hi (isSmoothAt_coordinate (hf 0) ((hw x).not.2 hx))
      q)).congr_of_eventuallyEq ?_
    filter_upwards [hwc.isOpen_compl.mem_nhds hx] with y hy
    rw [hWU, show a y = 0 from if_neg hy, mul_inv_cancel, h1]
  · refine (hG.2 (isSmoothAt_lineTurn hU hi (isSmoothAt_coordinate (hf 1) (hw1 hx))
      q)).congr_of_eventuallyEq ?_
    have h2 : P x 1 1 ≠ 0 := by simpa [(hs x).apply_eq] using hw1 hx
    filter_upwards [(hP.contMDiff 1 1).continuous.continuousAt.eventually_ne h2] with y hy
    rw [hWU]
    by_cases hyw : y ∈ w
    · rw [show a y = 1 from if_pos hyw, mul_inv_cancel, (hs y).apply_eq, (hw y).2 hyw, zero_mul]
      simp [direction]
    · rw [show a y = 0 from if_neg hyw, (hs y).direction_apply ((hP.eq_zero_iff y).not.2 hyw) hy]

end FurtherProofs.InstantonKnot.QuaternionBundle
