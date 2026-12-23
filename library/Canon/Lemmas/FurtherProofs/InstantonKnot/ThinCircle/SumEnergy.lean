/-
The energy of connections on a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HoleEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.CylinderPart

/-!
# The energy on a sum along a circle

On the side of the cylinder the energy of a solution is the square of its curvature in the direction
of the time.  On the rest it is the charge.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_cylinder`: the side of the cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.energy_eq`: the energy of solutions.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.le_energy_add`: the energy of other connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace}

variable (S) in
theorem compl_tubeBox_subset : (tubeBox S.tube (S.size 2))ᶜ ⊆ S.outer.source := by
  rw [S.source_outer, compl_subset_compl]
  exact (S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide))).trans interior_subset

/-- The time on the side of the cylinder, and the slices at the ends. -/
private theorem IsSplit.exists_time (h : S.IsSplit W G Q F' Q') : ∃ a, S.size 2 < a ∧
    (∀ q : ℝ × N.Slice, a < |q.1| → W.time (S.outer q) = |q.1| - a) ∧
    (∀ x, 0 < W.time x → ∃ q : ℝ × N.Slice, a < |q.1| ∧ S.outer q = x) ∧
    ∀ A : M → FormSpace, ∀ R > 0,
      (W.toEnd (.inl 0)).slice A (-R) = timeSlice (A ∘ S.outer) (-(a + R)) ∧
      (W.toEnd (.inr 0)).slice A R = timeSlice (A ∘ S.outer) (a + R) := by
  obtain ⟨a, ha, h1, h2⟩ := h.exists_endAt_eq
  have ha0 : 0 < a := S.size_pos.trans ((S.strictMono_size (by decide : (0 : Fin 3) < 2)).trans ha)
  refine ⟨a, ha, fun q hq => ?_, fun x hx => ?_, fun A R hR => ⟨?_, ?_⟩⟩
  · rcases lt_abs.1 hq with hq | hq
    · have h3 := W.isEndSystem.apply_map (.inr 0) (q.1 - a, q.2)
        (((W.endAt (.inr 0)).mem_source_map _).2 (by simpa using hq))
      have h4 := h2 (q.1 - a) (by linarith) q.2
      rw [sub_add_cancel] at h4
      rw [← h4, abs_of_pos (ha0.trans hq)]
      exact h3.trans (one_mul _)
    · have h3 := W.isEndSystem.apply_map (.inl 0) (q.1 + a, q.2)
        (((W.endAt (.inl 0)).mem_source_map _).2 (by simp; linarith))
      have h4 := h1 (q.1 + a) (by linarith) q.2
      rw [add_sub_cancel_right] at h4
      rw [← h4, abs_of_neg (by linarith)]
      exact h3.trans (by simp [QuaternionBundle.EndAt.toEnd]; ring)
  · obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    · obtain rfl := Subsingleton.elim k 0
      have hp' : p.1 < 0 := by simpa using ((W.endAt (.inl 0)).mem_source_map p).1 hp
      exact ⟨(p.1 - a, p.2), lt_abs.2 (.inr (by linarith)), (h1 p.1 hp' p.2).symm⟩
    · obtain rfl := Subsingleton.elim k 0
      have hp' : 0 < p.1 := by simpa using ((W.endAt (.inr 0)).mem_source_map p).1 hp
      exact ⟨(p.1 + a, p.2), lt_abs.2 (.inl (by linarith)), (h2 p.1 hp' p.2).symm⟩
  · funext y
    have h3 := h1 (-R) (neg_neg_of_pos hR) y
    rw [← neg_add', add_comm R] at h3
    exact congrArg (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) h3
  · funext y
    have h3 := h2 R hR y
    rw [add_comm R] at h3
    exact congrArg (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) h3

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M]

/-- **The side of the cylinder.**  A connection on the sum is there a connection on the cylinder,
and its energy is the charge less the change of the perturbation of the Chern-Simons function. -/
theorem IsSplit.exists_cylinder (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A) :
    ∃ (B : ℝ × N.Slice → FormSpace) (a : ℝ), N.bundle.cylinder.IsConnection B ∧ 0 < a ∧
    (∀ q ∉ tubeBox S.tube (S.size 1), B =ᶠ[𝓝 q] A ∘ S.outer) ∧ ∀ R > 0,
      (∀ f : M → ℝ, ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart, f x ∂T.volume =
        ∫ q in Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2), f (S.outer q)
          ∂N.frame.cylinder.volume) ∧
      W.energy A R = (∫ x in S.cylinderPartᶜ, F.chargeDensity A x ∂T.volume) +
        ((∫ q in Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2),
          N.bundle.cylinder.chargeDensity B q ∂N.frame.cylinder.volume) -
          (N.term.function (timeSlice B (a + R)) - N.term.function (timeSlice B (-(a + R))))) := by
  obtain ⟨a, ha, h1, h2, h3⟩ := h.exists_time
  obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_comp (F' := N.bundle.cylinder)
    h.isIdentification_outer hA (C := (interior (tubeBox S.tube (S.size 1)))ᶜ)
    isOpen_interior.isClosed_compl (by
      rw [S.source_outer, compl_subset_compl]
      exact S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide)))
  replace hBA (q : ℝ × N.Slice) (hq : q ∉ tubeBox S.tube (S.size 1)) : B =ᶠ[𝓝 q] A ∘ S.outer :=
    hBA q fun hq' => hq (interior_subset hq')
  have hsub : tubeBox S.tube (S.size 1) ⊆ tubeBox S.tube (S.size 2) :=
    (S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide))).trans interior_subset
  have ha0 : 0 < a := S.size_pos.trans ((S.strictMono_size (by decide : (0 : Fin 3) < 2)).trans ha)
  refine ⟨B, a, hB, ha0, hBA, fun R hR => ?_⟩
  have ha' {q : ℝ × N.Slice} (hq : a < |q.1|) : q ∉ tubeBox S.tube (S.size 2) :=
    fun h => (ha.trans hq).not_ge h.1
  have hout := S.compl_tubeBox_subset
  have hD : Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2) ⊆ S.outer.source :=
    fun q hq => hout hq.2
  have hP : {x | W.time x ≤ R} ∩ S.cylinderPart =
      S.outer '' (Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2)) := by
    ext x
    constructor
    · rintro ⟨hqR, q, hq, rfl⟩
      refine mem_image_of_mem _ ⟨⟨abs_le.1 (not_lt.1 fun hq' => ?_), mem_univ _⟩, hq⟩
      have h4 := h1 q (by linarith)
      have h5 : W.time (S.outer q) ≤ R := hqR
      linarith
    · rintro ⟨q, ⟨⟨hqR, -⟩, hq⟩, rfl⟩
      refine ⟨show W.time _ ≤ R from not_lt.1 fun hlt => ?_, mem_image_of_mem _ hq⟩
      obtain ⟨q', hq', hqq⟩ := h2 _ (hR.trans hlt)
      obtain rfl := S.outer.injOn (hout (ha' hq')) (hout hq) hqq
      rw [h1 _ hq'] at hlt
      linarith [abs_le.2 hqR]
  have h4 (f : M → ℝ) : ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart, f x ∂T.volume =
      ∫ q in Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2), f (S.outer q)
        ∂N.frame.cylinder.volume := by
    rw [hP]
    exact h.isIdentification_outer.toIsIdentification.setIntegral_image hD f
  refine ⟨h4, ?_⟩
  have h5 (t : ℝ) (ht : a < |t|) : timeSlice B t = timeSlice (A ∘ S.outer) t :=
    funext fun y => congrArg (fun v : FormSpace => WithLp.toLp 2 fun i : Fin 3 => v i.succ)
      (hBA (t, y) fun h => ha' (q := (t, y)) ht (hsub h)).self_of_nhds
  have hR' : a < |a + R| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hK : IsCompact {x | W.time x ≤ R} := W.isEndSystem.isCompact_le R
  have h6 : ∫ q in Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2),
      N.bundle.cylinder.chargeDensity B q ∂N.frame.cylinder.volume =
        ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart, F.chargeDensity A x ∂T.volume := by
    rw [h4]
    refine setIntegral_congr_fun ((measurableSet_Icc.prod .univ).diff
      (S.isTube.isCompact_tubeBox _).measurableSet) fun q hq => ?_
    exact (QuaternionBundle.chargeDensity_congr (hBA q fun h => hq.2 (hsub h))).trans
      (QuaternionBundle.chargeDensity_comp (F' := N.bundle.cylinder) h.isIdentification_outer
        (hD hq) (hA.1.isDiffAt _))
  have h7 : S.cylinderPartᶜ = {x | W.time x ≤ R} \ S.cylinderPart :=
    Subset.antisymm (fun x hx => ⟨(not_lt.1 fun h' => hx (h.mem_cylinderPart h')).trans hR.le, hx⟩)
      fun x hx => hx.2
  rw [h5 _ hR', h5 _ (by rwa [abs_neg]), ← (h3 A R hR).1, ← (h3 A R hR).2, h6, h7,
    ← add_sub_assoc, add_comm, integral_inter_add_sdiff S.isOpen_cylinderPart.measurableSet
      ((QuaternionBundle.continuous_chargeDensity hA).continuousOn.integrableOn_compact hK),
    QuaternionBundle.Ends.energy, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  show _ - (-1 * N.term.function ((W.toEnd (.inl 0)).slice A (-1 * R)) +
    1 * N.term.function ((W.toEnd (.inr 0)).slice A (1 * R))) = _
  rw [neg_one_mul, neg_one_mul, one_mul, one_mul, neg_add_eq_sub]

variable {B : ℝ × N.Slice → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The error of the equation on the side of the cylinder. -/
private theorem IsSplit.error_eq (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hB : N.bundle.cylinder.IsConnection B)
    (hBA : ∀ q ∉ tubeBox S.tube (S.size 2), B =ᶠ[𝓝 q] A ∘ S.outer) {q : ℝ × N.Slice}
    (hq : q ∉ tubeBox S.tube (S.size 2)) :
    (∀ i j, N.bundle.cylinder.curvature B i j q = F.curvature A i j (S.outer q)) ∧ ∀ i : Fin 3,
      N.bundle.cylinder.selfDualCurvature B i q + N.term.toFun (timeSlice B q.1) q.2 i =
        F.selfDualCurvature A i (S.outer q) + Q A (S.outer q) i.succ := by
  have h1 (i j : Fin 4) : N.bundle.cylinder.curvature B i j q = F.curvature A i j (S.outer q) :=
    (QuaternionBundle.curvature_congr (hBA q hq) i j).trans (QuaternionBundle.curvature_comp
      h.isIdentification_outer (S.compl_tubeBox_subset hq) (hA.1.isDiffAt _) i j)
  refine ⟨h1, fun i => ?_⟩
  rw [h.term_outer hA hB (fun q hq => (hBA q hq).self_of_nhds.symm) hq]
  simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h1]
  rfl

/-- **The energy of a solution** is the charge off the side of the cylinder and the curvature in the
direction of the time on this side. -/
theorem IsSplit.energy_eq (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hsol : ∀ x ∈ S.cylinderPart, ∀ i : Fin 3, F.selfDualCurvature A i x + Q A x i.succ = 0)
    {R : ℝ} (hR : 0 < R) :
    W.energy A R = (∫ x in S.cylinderPartᶜ, F.chargeDensity A x ∂T.volume) +
      ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
        ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume := by
  have : SecondCountableTopology N.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.Slice
  obtain ⟨B, a, hB, ha, hBA, h1⟩ := h.exists_cylinder hA
  replace hBA (q : ℝ × N.Slice) (hq : q ∉ tubeBox S.tube (S.size 2)) : B =ᶠ[𝓝 q] A ∘ S.outer :=
    hBA q fun h => hq (interior_subset (S.isTube.tubeBox_subset_interior
      (S.strictMono_size (by decide)) h))
  have hZ := (S.isTube.isCompact_tubeBox (S.size 2)).measurableSet
  obtain ⟨h2, h3⟩ := h1 R hR
  rw [h3, h2, ← N.term.setIntegral_sum_sq_add hB (by linarith) hZ ?_ ?_, add_sub_cancel_right]
  · refine congrArg _ (setIntegral_congr_fun ((measurableSet_Icc.prod .univ).diff hZ)
      fun q hq => ?_)
    simp only [(h.error_eq hA hB hBA hq.2).1]
  · rintro t - y ⟨-, p, hp, rfl⟩
    exact h.sliceTerm_eq_zero (hB.isConnectionPath_timeSlice.isConnection t) hp
  · exact fun t _ y hq i => ((h.error_eq hA hB hBA hq).2 i).trans
      (hsol _ (mem_image_of_mem _ hq) i)

/-- **The energy inequality** for connections which need not solve the equation. -/
theorem IsSplit.le_energy_add (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A) {R : ℝ}
    (hR : 0 < R) :
    (∫ x in S.cylinderPartᶜ, F.chargeDensity A x ∂T.volume) +
        (∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
          ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume) / 2 ≤
      W.energy A R + (∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
        ∑ i : Fin 3, ‖F.selfDualCurvature A i x + Q A x i.succ‖ ^ 2 ∂T.volume) / 2 := by
  have : SecondCountableTopology N.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.Slice
  obtain ⟨B, a, hB, ha, hBA, h1⟩ := h.exists_cylinder hA
  replace hBA (q : ℝ × N.Slice) (hq : q ∉ tubeBox S.tube (S.size 2)) : B =ᶠ[𝓝 q] A ∘ S.outer :=
    hBA q fun h => hq (interior_subset (S.isTube.tubeBox_subset_interior
      (S.strictMono_size (by decide)) h))
  obtain ⟨h2, h3⟩ := h1 R hR
  have h4 {f : M → ℝ} {g : ℝ × N.Slice → ℝ}
      (hfg : ∀ q ∉ tubeBox S.tube (S.size 2), f (S.outer q) = g q) :
      ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart, f x ∂T.volume =
        ∫ q in Icc (-(a + R)) (a + R) ×ˢ univ \ tubeBox S.tube (S.size 2), g q
          ∂N.frame.cylinder.volume :=
    (h2 f).trans (setIntegral_congr_fun ((measurableSet_Icc.prod .univ).diff
      (S.isTube.isCompact_tubeBox _).measurableSet) fun q hq => hfg q hq.2)
  rw [h3, h4 (g := fun q => ∑ i : Fin 3, ‖N.bundle.cylinder.curvature B 0 i.succ q‖ ^ 2)
      fun q hq => by simp only [(h.error_eq hA hB hBA hq).1],
    h4 (g := fun q => ∑ i : Fin 3, ‖N.bundle.cylinder.selfDualCurvature B i q +
      N.term.toFun (timeSlice B q.1) q.2 i‖ ^ 2)
      fun q hq => by simp only [(h.error_eq hA hB hBA hq).2]]
  have h5 := N.term.setIntegral_sum_sq_add_le hB (a := -(a + R)) (b := a + R)
    (Z := tubeBox S.tube (S.size 2)) (by linarith) ?_
  · linarith
  · rintro t - y ⟨-, p, hp, rfl⟩
    exact h.sliceTerm_eq_zero (hB.isConnectionPath_timeSlice.isConnection t) hp

end FurtherProofs.InstantonKnot.CircleSum
