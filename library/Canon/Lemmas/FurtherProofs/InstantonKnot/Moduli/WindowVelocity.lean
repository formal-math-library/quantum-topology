/-
The forms of surfaces in the direction of time on windows of an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SolutionVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IrreducibleSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PieceFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TranslationForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.WindowForm

/-!
# Surfaces in the direction of time

The form of a surface in the direction of time vanishes on the velocity of an anti-self-dual
connection.  So on a window of an end it is bounded by the distances of tangent vectors from the
multiples of the velocity.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.windowField N m`: the field of connections of the slices
  at the times of a window.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isTangentOn_velocity`: the velocity is a tangent
  vector.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLimitsBefore.exists_enorm_surfaceForm_le`:
  the bound.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {C c c' : ℝ × N.Slice → FormSpace} {m : ℝ}

/-- Sums. -/
theorem IsTangentOn.add (h : N.IsTangentOn C m c) (h' : N.IsTangentOn C m c')
    (hC : N.bundle.cylinder.IsConnection C) : N.IsTangentOn C m (c + c') where
  isConnection := h.isConnection.add h'.isConnection
  eLpNorm_ne_top := ((MemLp.add ⟨h.isConnection.1.stronglyMeasurable.aestronglyMeasurable,
    h.eLpNorm_ne_top.lt_top⟩ ⟨h'.isConnection.1.stronglyMeasurable.aestronglyMeasurable,
      h'.eLpNorm_ne_top.lt_top⟩).2).ne
  deformation_add_deriv p hp := by
    rw [QuaternionBundle.deformation_add _ (h.isConnection.1.isDiffAt p)
      (h'.isConnection.1.isDiffAt p), N.perturbation.deriv_add hC h.isConnection h'.isConnection,
      Pi.add_apply, add_add_add_comm, h.deformation_add_deriv p hp, h'.deformation_add_deriv p hp,
      add_zero]

/-- **The velocity is a tangent vector**, also if it is cut off. -/
theorem exists_isTangentOn_velocity (hC : N.bundle.cylinder.IsConnection C)
    (h0 : ∀ p : ℝ × N.Slice, |p.1| < m → N.perturbation.equation C p = 0) {D : ℝ} (hD : 0 ≤ D)
    (hDm : D < m) : ∃ v, N.IsTangentOn C D v ∧
      ∀ p : ℝ × N.Slice, |p.1| ≤ D → v p = N.bundle.cylinder.curvatureForm C p 0 := by
  have h1 : N.term.IsSolutionOn (Ioo (-m) m) C := ⟨hC, fun t ht y i => by
    have h2 := congrArg (fun a : FormSpace => a i.succ) (h0 (t, y) (abs_lt.2 ht))
    refine Eq.trans (congrArg (N.bundle.cylinder.selfDualCurvature C i (t, y) + ·) ?_) h2
    exact (congrArg (fun a : FormSpace => a i.succ) (one_smul ℝ
      (headForm 3 ℍ[ℝ] (N.term.toFun (timeSlice C t) y)))).symm⟩
  obtain ⟨hv, h2⟩ := h1.deformation_smul_curvatureForm
  obtain ⟨r, hDr, hrm⟩ := exists_between hDm
  let f : ContDiffBump (0 : ℝ) := ⟨r, m, by linarith, hrm⟩
  have hf {t : ℝ} (ht : |t| ≤ D) : f =ᶠ[𝓝 t] 1 :=
    f.eventuallyEq_one_of_mem_ball (by simpa using ht.trans_lt hDr)
  have h3 : N.bundle.cylinder.IsConnection
      fun p => f p.1 • N.bundle.cylinder.curvatureForm C p 0 :=
    hv.smul (f.contDiff.contMDiff.comp contMDiff_fst)
  refine ⟨fun p => f p.1 • N.bundle.cylinder.curvatureForm C p 0, ⟨h3, ?_, fun p hp => ?_⟩,
    fun p hp => ?_⟩
  · refine (h3.1.memLp 2 (.intro ((isCompact_closedBall (0 : ℝ) m).prod isCompact_univ)
      fun p hp => ?_)).2.ne
    beta_reduce
    rw [f.zero_of_le_dist (not_lt.1 fun h => hp ⟨Metric.mem_closedBall.2 h.le, mem_univ _⟩),
      zero_smul]
  · rw [h2 f f.contDiff p (Ioo_mem_nhds (abs_lt.1 (hp.trans_lt hDm)).1
      (abs_lt.1 (hp.trans_lt hDm)).2), (hf hp).deriv_eq]
    simp
  · beta_reduce
    rw [(hf hp).eq_of_nhds, Pi.one_apply, one_smul]

/-- The field of the slices on a window of the cylinder. -/
def windowField (N : SliceDatum J) (m : ℝ) : N.bundle.cylinder.ConnectionField
    (N.bundle.cylinder.irreducibleSlices N.bundle (.refl _) (Ioo (-m) m))
      (OpenPartialHomeomorph.refl _ '' (Ioo (-m) m ×ˢ univ)) :=
  QuaternionBundle.sliceField N.bundle.cylinder.toMetricBundle.isIdentification_refl isOpen_Ioo
    (subset_univ _)

/-- Smaller windows. -/
theorem IsTangentOn.mono {m' : ℝ} (h : N.IsTangentOn C m c) (hm : m' ≤ m) : N.IsTangentOn C m' c :=
  ⟨h.isConnection, h.eLpNorm_ne_top, fun p hp => h.deformation_add_deriv p (hp.trans hm)⟩

end SliceDatum

/-- Two-forms which vanish on a vector do not see its multiples. -/
private theorem alternating_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {v : V} {c : Fin 2 → V} (h : ∀ i, Ω ![v, c i] = 0) (f : Fin 2 → ℝ) :
    Ω (fun i => c i + f i • v) = Ω c := by
  have h1 (x y : V) : Ω ![x, y] = -Ω ![y, x] := by
    rw [← Ω.map_swap ![y, x] (i := 0) (j := 1) (by decide)]
    exact congrArg Ω (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have h2 (x y z : V) (r : ℝ) : Ω ![x + r • y, z] = Ω ![x, z] + r * Ω ![y, z] := by
    rw [Ω.map_vecCons_add, Ω.map_vecCons_smul, smul_eq_mul]
  have h3 (w : Fin 2 → V) : Ω w = Ω ![w 0, w 1] :=
    congrArg Ω (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [h3, h3 c, h2, h1, h1 v, h2, h2, h1 (c 1) (c 0), h1 (c 1) v, h 0, h 1,
    Ω.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {k : κ}
  {R : ℝ}

namespace QuaternionBundle.Ends

/-- **Surfaces in the direction of time** on windows of an end.  Their forms are bounded by the
distances of the tangent vectors from the multiples of the velocity. -/
theorem HasLimitsBefore.exists_enorm_surfaceForm_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Z : Set κ} {b : ι → ℝ} {K : ι → Set (M → FormSpace)}
    (hK : W.HasLimitsBefore l P Z b K) (hE' : finrank ℝ E' = 3)
    (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) {m : ℕ}
    {β : ℝ × (N k).Slice → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hβ : IsBivector (N k).frame.cylinder β) (hβJ : tsupport β ⊆ Ioo (-m : ℝ) m ×ˢ univ)
    (hβ' : ∀ p (i j : Fin 3), β p i.succ j.succ = 0) :
    ∃ D : ℕ, m ≤ D ∧ ∀ᶠ i in l, ∀ A ∈ K i, ∀ t : ℝ, D + 1 ≤ t → (k ∈ Z → t + D + 1 ≤ b i) →
      ∀ C ∈ (N k).bundle.cylinder.irreducibleSlices (N k).bundle (.refl _) (Ioo (-m : ℝ) m),
        W.IsWindow k t (D + 1) A C → (∀ p : ℝ × (N k).Slice, |p.1| < m → ∀ j,
          (N k).bundle.cylinder.selfDualCurvature C j p = 0) →
            ∀ c : Fin 2 → ℝ × (N k).Slice → FormSpace, (∀ j, (N k).IsTangentOn C D (c j)) →
              (∀ j, ∀ p : ℝ × (N k).Slice, |p.1| < m → ∀ i : Fin 3,
                (N k).bundle.cylinder.deformation C (c j) p i.succ = 0) → ∀ f : Fin 2 → ℝ,
                  ‖((N k).windowField m).surfaceForm β C c‖ₑ ≤ D * ∏ j, eLpNorm
                    (fun p => c j p + f j • (N k).bundle.cylinder.curvatureForm C p 0) 2
                      ((N k).frame.cylinder.volume.restrict {p : ℝ × (N k).Slice | |p.1| ≤ D}) := by
  have hO : IsOpen (OpenPartialHomeomorph.refl (ℝ × (N k).Slice) '' (Ioo (-m : ℝ) m ×ˢ univ)) :=
    (OpenPartialHomeomorph.refl _).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
      (subset_univ _)
  have hβO : tsupport β ⊆
      OpenPartialHomeomorph.refl (ℝ × (N k).Slice) '' (Ioo (-m : ℝ) m ×ˢ univ) :=
    fun p hp => ⟨p, hβJ hp, rfl⟩
  have hr := (N k).bundle.cylinder.toMetricBundle.isIdentification_refl
  have hD := hK.exists_enorm_le_window hE' hP
    (ConnectionField.isExtDeriv_surfaceForm (θ := (N k).windowField m) hO hβO hβ)
    (ConnectionField.isBasic_surfaceForm hO hβO fun A hA u hu => ?_) fun B hB hB' => ?_
  · obtain ⟨D, hD⟩ := hD
    have hDm : (D : ℝ) ≤ max D m := Nat.cast_le.2 (le_max_left ..)
    have hmD : (m : ℝ) ≤ max D m := Nat.cast_le.2 (le_max_right ..)
    refine ⟨max D m + ⌈max R 0⌉₊, (le_max_right D m).trans (Nat.le_add_right ..), ?_⟩
    filter_upwards [hD] with i hD A hA t ht htb C hC hAC hC0 c hc hc0 f
    have hR := Nat.le_ceil (max R 0)
    have h0 := le_max_right R 0
    rw [Nat.cast_add] at ht htb hAC hc
    replace hAC := hAC.mono (m' := (max D m : ℕ) + 1) (by linarith)
    obtain ⟨v, hv, hvC⟩ := SliceDatum.exists_isTangentOn_velocity (m := (max D m : ℕ) + 1) hC.1
      (fun p hp => (hAC.equation_eq hP (by linarith) (hK.isConnection hA) hp).trans
        (hK.equation_eq_zero hA _ (W.piece_subset_beforeOn (fun hk s hs => by
          linarith [hs.2, htb hk]) (windowMap_mem_piece hp (by linarith)))))
      (D.cast_nonneg.trans hDm) (lt_add_one _)
    have h1 (j : Fin 2) : ((N k).windowField m).surfaceForm β C ![v, c j] = 0 := by
      refine ConnectionField.surfaceForm_translation_eq_zero hr isOpen_Ioo (subset_univ _) _
        (fun t ht y => sliceField_agrees hr isOpen_Ioo (subset_univ _) ht rfl) subset_rfl hβ hβO hβ'
        hC hC.2 ?_ hv.isConnection ?_ (hc j).isConnection ?_
      · rintro - ⟨p, ⟨hp, -⟩, rfl⟩ i
        exact hC0 p (abs_lt.2 hp) i
      · rintro - ⟨p, ⟨hp, -⟩, rfl⟩
        exact hvC p ((abs_lt.2 hp).le.trans hmD)
      · rintro - ⟨p, ⟨hp, -⟩, rfl⟩ i
        exact hc0 j p (abs_lt.2 hp) i
    rw [← alternating_add_smul _ h1 f]
    refine (hD A hA t (by linarith) (fun hk => by linarith [htb hk]) C hC.1
      (hAC.mono (by linarith)) _ fun j =>
        ((hc j).mono (by linarith)).add ((hv.mono hDm).const_smul hC.1 (f j)) hC.1).trans ?_
    gcongr ?_ * ∏ j, ?_ with j
    · exact_mod_cast (le_max_left D m).trans (Nat.le_add_right ..)
    · refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem ?_ fun p hp => ?_)).trans_le
        (eLpNorm_mono_measure _ (Measure.restrict_mono (fun p hp => ?_) le_rfl))
      · exact measurableSet_le (by fun_prop) measurable_const
      · simp [hvC p (hp.trans hDm)]
      · exact (hp.trans hDm).trans (Nat.cast_le.2 (Nat.le_add_right ..))
  · have h1 (t : ℝ) (y : (N k).Slice) :
        (t, y) ∈ (OpenPartialHomeomorph.refl (ℝ × (N k).Slice)).source := mem_univ _
    refine ⟨hA.1.gaugeTransform hu, fun t ht => ?_⟩
    rw [sliceForm_gaugeTransform hr (h1 t) hu.1]
    exact mem_irreducibles_gaugeTransform (hA.2 t ht) (mem_gaugeGroup_slice hr (h1 t) hu)
  · obtain ⟨C, hC⟩ := hB'
    obtain ⟨L, hL, n, δ, hδ, h⟩ := SliceDatum.isNeighbourhood_slice_of_hasGap hB hC
      (isCompact_Icc (a := (-m : ℝ)) (b := m))
    exact ⟨L, hL, n, δ, hδ, fun A hA hAB => ⟨hA, fun t ht => h A hA hAB t (Ioo_subset_Icc_self ht)⟩⟩

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
