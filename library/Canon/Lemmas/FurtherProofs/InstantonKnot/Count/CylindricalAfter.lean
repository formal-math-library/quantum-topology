/-
Cylindrical families after a given time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends

/-!
# Cylindrical families after a given time

From some time of the ends on the metrics of a cylindrical family are constant, and the
perturbations are those of the slices.

## Main definition

* `FurtherProofs.InstantonKnot.Family.IsCylindricalAfter P W R`

## Main results

* `FurtherProofs.InstantonKnot.Family.IsCylindrical.eventually`: such a time exists.
* `FurtherProofs.InstantonKnot.Family.IsCylindricalAfter.term_map`,
  `FurtherProofs.InstantonKnot.Family.IsCylindricalAfter.term_eq`: the perturbation on the ends
  and off the ends.
* `FurtherProofs.InstantonKnot.SliceDatum.isCylindricalAfter_family`: the equation on a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

namespace Family

/-- After the time `R` of the ends `W` the metrics of the family are constant and the perturbations
are those of the slices, also in their estimates. -/
structure IsCylindricalAfter (P : Family F Λ) (W : F.Ends N ε) (R : ℝ) : Prop where
  posDef (l : Λ) (x : M) : ((P.metric l).toFun x).PosDef
  time_le {x : M} : x ∈ P.core → W.time x ≤ R
  isSliceTermAfter (k : κ) : (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R
  isLocalOver : P.fixedTerm.IsLocalOver fun x => max R (W.time x)
  isLocalOver_localTerm (m : P.Index) : (P.localTerm m).IsLocalOver fun x => max R (W.time x)

variable {P : Family F Λ} {W : F.Ends N ε} {R : ℝ} {l : Λ} {A B : M → FormSpace}

/-- **Cylindrical families** are so after some time. -/
theorem IsCylindrical.eventually (h : P.IsCylindrical W) :
    ∀ᶠ R : ℝ in atTop, P.IsCylindricalAfter W R := by
  obtain ⟨R₁, h1⟩ := h.isAdapted
  obtain ⟨R₂, h2, h2'⟩ := h.exists_isLocalOver
  obtain ⟨R₃, h3⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  have h4 (R : ℝ) (hR : R₂ ≤ R) (x y : M) (hxy : max R₂ (W.time y) = max R₂ (W.time x)) :
      max R (W.time y) = max R (W.time x) := by
    rw [← max_eq_left hR, max_assoc, hxy, max_assoc]
  filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop R₂, eventually_ge_atTop R₃]
    with R h5 h6 h7
  exact ⟨h.posDef, fun hx => (h3 (mem_image_of_mem _ hx)).trans h7, fun k A hA t y ht =>
    h1 k A hA t y (h5.trans_lt ht), h2.mono (h4 R h6), fun m => (h2' m).mono (h4 R h6)⟩

namespace IsCylindricalAfter

variable (h : P.IsCylindricalAfter W R)
include h

theorem isCylindrical : P.IsCylindrical W :=
  ⟨h.posDef, ⟨R, h.isSliceTermAfter⟩, R, h.isLocalOver, h.isLocalOver_localTerm⟩

/-- The family is cylindrical after each later time. -/
theorem mono {R' : ℝ} (hR : R ≤ R') : P.IsCylindricalAfter W R' := by
  have h1 (x y : M) (hxy : max R (W.time y) = max R (W.time x)) :
      max R' (W.time y) = max R' (W.time x) := by
    rw [← max_eq_left hR, max_assoc, hxy, max_assoc]
  exact ⟨h.posDef, fun hx => (h.time_le hx).trans hR, fun k A hA t y ht =>
    h.isSliceTermAfter k A hA t y (hR.trans_lt ht), h.isLocalOver.mono h1,
      fun m => (h.isLocalOver_localTerm m).mono h1⟩

/-- The metrics are constant on the ends. -/
theorem metric_eq_one {x : M} (hx : R < W.time x) : (P.metric l).toFun x = 1 :=
  P.metric_eq_one l fun h' => (h.time_le h').not_gt hx

/-- **The term on an end** is that of the slices. -/
theorem term_map (hA : F.IsConnection A) {k : κ} {t : ℝ} (hR : 0 ≤ R) (ht : R < ε k * t)
    (y : (N k).Slice) : P.term l A ((W.endAt k).map (t, y)) =
      liftForm ((N k).term.toFun ((W.toEnd k).slice A t) y) := by
  refine (P.term_eq_of_notMem l fun hx => (h.time_le hx).not_gt ?_).trans
    (h.isSliceTermAfter k A hA t y ht)
  exact ht.trans_eq (W.time_map k (p := (t, y)) (hR.trans_lt ht)).symm

/-- **The term off the ends** only depends on the connection there. -/
theorem term_eq (hA : F.IsConnection A) (hB : F.IsConnection B) {x : M} (hx : W.time x ≤ R)
    (hAB : ∀ y, W.time y ≤ R → A y = B y) : P.term l A x = P.term l B x := by
  have h1 (y : M) (hy : max R (W.time y) = max R (W.time x)) : A y = B y :=
    hAB y ((le_max_right _ _).trans_eq (hy.trans (max_eq_left hx)))
  exact congrArg₂ (· + ·) (h.isLocalOver.toFun_eq hA hB h1) (Finset.sum_congr rfl fun m _ =>
    congrArg _ ((h.isLocalOver_localTerm m).toFun_eq hA hB h1))

end IsCylindricalAfter

end Family

namespace SliceDatum

variable (N : SliceDatum J)

/-- The time on the ends of a cylinder. -/
theorem max_time_cylinder (p : ℝ × N.Slice) : max 0 (N.cylinder.time p) = max 0 (|p.1| - 1) := by
  have h1 (t : ℝ) (y : N.Slice) (ht : 0 < t) :
      N.cylinder.time (t + 1, y) = t ∧ N.cylinder.time (-t + -1, y) = t := by
    have h1 := N.cylinder.time_map (.inr 0) (p := (t, y)) ((one_mul t).symm ▸ ht)
    have h2 := N.cylinder.time_map (.inl 0) (p := (-t, y)) (by
      change 0 < -1 * -t
      linarith)
    exact ⟨h1.trans (one_mul t), h2.trans (by
      change -1 * -t = t
      ring)⟩
  obtain ⟨t, y⟩ := p
  rcases lt_or_ge 1 |t| with ht | ht
  · have h2 : N.cylinder.time (t, y) = |t| - 1 := by
      rcases lt_abs.1 ht with h3 | h3
      · have h4 := (h1 (t - 1) y (by linarith)).1
        rw [sub_add_cancel] at h4
        rw [h4, abs_of_pos (by linarith)]
      · have h4 := (h1 (-t - 1) y (by linarith)).2
        rw [show -(-t - 1) + -1 = t by ring] at h4
        rw [h4, abs_of_neg (by linarith)]
    rw [h2]
  · rw [max_eq_left (sub_nonpos.2 ht), max_eq_left]
    by_contra! h2
    obtain ⟨k, ⟨u, z⟩, hq, h3⟩ := N.cylinder.isEndSystem.exists_map_eq h2
    rcases k with k | k
    · have h4 : u + -1 = t := congrArg Prod.fst h3
      have h5 : 0 < -1 * u := ((N.cylinder.endAt (.inl k)).mem_source_map (u, z)).1 hq
      linarith [neg_le_of_abs_le ht]
    · have h4 : u + 1 = t := congrArg Prod.fst h3
      have h5 : 0 < 1 * u := ((N.cylinder.endAt (.inr k)).mem_source_map (u, z)).1 hq
      linarith [le_of_abs_le ht]

variable [J.Boundaryless]

/-- The perturbation on a cylinder only depends on the slices. -/
theorem isLocalOver_perturbation : N.perturbation.IsLocalOver Prod.fst := by
  intro f g p hfg
  have h1 : (fun y => f (p.1, y)) = fun y => g (p.1, y) := funext fun y => hfg (p.1, y) rfl
  exact congrArg (_ * ·) (congrArg (fun u : N.Slice → ENNReal => indicator (Prod.fst ⁻¹'
    tsupport fun _ : ℝ => (1 : ℝ)) (fun q : ℝ × N.Slice => N.term.majorant.toFun u q.2) p) h1)

/-- **The equation on a cylinder** is cylindrical from the start of the ends on. -/
theorem isCylindricalAfter_family : (N.family Λ).IsCylindricalAfter N.cylinder 0 where
  posDef _ _ := Matrix.PosDef.one
  time_le := False.elim
  isSliceTermAfter k A _ t y _ := by
    rcases k with k | k
    · exact one_smul ℝ _
    · exact one_smul ℝ _
  isLocalOver := N.isLocalOver_perturbation.mono fun x y hxy => by
    rw [max_time_cylinder, max_time_cylinder, hxy]
  isLocalOver_localTerm := Empty.rec

end SliceDatum

end FurtherProofs.InstantonKnot
