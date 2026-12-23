/-
A twisted curve as a multivalued map from the strip to the surface.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BranchSums
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.SheetRegularity

/-!
# The branches of a twisted curve

The moving map of a twisted curve is a multivalued map on the closed strip off finitely many inner
points, smooth up to the edges over each chart without the puncture.  Off finitely many heights its
branches are given at once over the whole strip.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.exists_branches`.
-/

open scoped Topology Manifold ContDiff
open Set Filter Metric HeegaardFloer CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {V : Set H.Surface} {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {φ : OpenPartialHomeomorph H.Surface ℂ}

/-- The inner points off the heights of a set. -/
def quietStrip (B : Set ℂ) : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∉ Complex.im '' B}

/-- **The branches of a twisted curve.** -/
theorem IsCurveData.exists_branches (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hφ : H.puncture ∉ φ.source) :
    ∃ B : Set ℂ, B.Finite ∧ (∀ w ∈ B, w.re ∈ Ioo (0 : ℝ) 1) ∧
      ∃ (S : ℂ → Fin H.genus → ℂ → X) (T : Fin H.genus → ℂ → X),
        (∀ z ∈ planeStrip \ B, ∃ C ∈ 𝓝[planeStrip] z, z ∈ C ∧ IsSheeting v (Pm ∪ Pp) C (S z)) ∧
        IsBranching φ (planeStrip \ B) (fun z j => H.moving Pm Pp u v ∘ S z j) ∧
        (∀ z ∉ B, z.re ∈ Ioo (0 : ℝ) 1 → ∀ j, ∃ Ω ∈ 𝓝 z,
          IsSurfaceCurveOn (S := H.Surface) J (H.moving Pm Pp u v ∘ S z j) id Ω) ∧
        (∀ j, IsSurfaceCurveOn (S := H.Surface) J (H.moving Pm Pp u v ∘ T j) id (quietStrip B)) ∧
        ∀ z ∈ quietStrip B, (∀ j, v (T j z) = z) ∧
          ∃ π : Equiv.Perm (Fin H.genus), ∀ j, S z j =ᶠ[𝓝 z] T (π j) := by
  have := h.source.1
  have := h.source.2
  obtain ⟨B, hB, hBi, hsec, hreg⟩ := h.exists_regular_sheets hJ
  refine ⟨B, hB, hBi, ?_⟩
  set P := Pm ∪ Pp
  set U := H.moving Pm Pp u v
  -- sheets over small parts of the strip
  have hC : ∀ z ∈ planeStrip \ B, ∃ (C : Set ℂ) (S : Fin H.genus → ℂ → X), C ⊆ planeStrip \ B ∧
      z ∈ C ∧ (∀ w ∈ C, C ∈ 𝓝[planeStrip] w) ∧ IsSheeting v P C S := fun z hz => by
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl z hz.2
    have hsub : planeStrip ∩ ball z r ⊆ planeStrip \ B := fun w hw => ⟨hw.1, hrB hw.2⟩
    have hzC : z ∈ planeStrip ∩ ball z r := ⟨hz.1, mem_ball_self hr⟩
    obtain ⟨S, hS⟩ := hsec _ hsub (convex_planeStrip.inter (convex_ball z r)) ⟨z, hzC⟩
    exact ⟨_, S, hsub, hzC, fun w hw => inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw.2)), hS⟩
  have h0 : (0 : ℂ) ∈ planeStrip \ B := ⟨by simp [planeStrip], fun h' => by simpa using hBi 0 h'⟩
  obtain ⟨-, S₀, -⟩ := hC 0 h0
  have : Nonempty (Fin H.genus → ℂ → X) := ⟨S₀⟩
  choose! C S hCs hzC hCn hS using hC
  obtain ⟨T, hT⟩ : ∃ T : Fin H.genus → ℂ → X,
      IsSheeting v P (planeStrip ∩ {z | z.im ∉ Complex.im '' B}) T := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨S₀, fun j => hX.elim (S₀ j 0), fun j => hX.elim (S₀ j 0), fun j => hX.elim (S₀ j 0),
        fun z _ j => hX.elim (S₀ j 0), fun z _ q => hX.elim q⟩
    · exact exists_sheeting_heights hB hsec
  have hTs : planeStrip ∩ {z | z.im ∉ Complex.im '' B} ⊆ planeStrip \ B :=
    fun z hz => ⟨hz.1, fun h' => hz.2 (mem_image_of_mem _ h')⟩
  have hTn : ∀ z ∈ planeStrip ∩ {z | z.im ∉ Complex.im '' B},
      planeStrip ∩ {z | z.im ∉ Complex.im '' B} ∈ 𝓝[planeStrip] z := fun z hz =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (((hB.image _).isClosed.isOpen_compl.preimage Complex.continuous_im).mem_nhds hz.2))
  have hquiet : quietStrip B = planeStrip ∩ {z | z.im ∉ Complex.im '' B} ∩
      {z | z.re ∈ Ioo (0 : ℝ) 1} :=
    Subset.antisymm (fun z hz => ⟨⟨Ioo_subset_Icc_self hz.1, hz.2⟩, hz.1⟩)
      fun z hz => ⟨hz.2, hz.1.2⟩
  refine ⟨S, T, fun z hz => ⟨C z, hCn z hz z (hzC z hz), hzC z hz, hS z hz⟩,
    ⟨sdiff_subset, fun z hz => ?_, fun z hz => ?_, fun z hz j => ?_, fun z hz j hs => ?_⟩,
    fun z hz hzi j => ?_, fun j => ?_, fun z hz => ⟨fun j => ?_, ?_⟩⟩
  · exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hB.isClosed.isOpen_compl.mem_nhds hz.2))
  · filter_upwards [hCn z hz z (hzC z hz)] with w hw
    have hw' := hCs z hz hw
    obtain ⟨π, hπ⟩ := ((hS w hw').mono (inter_subset_left (t := C z))).exists_perm
      ((hS z hz).mono (inter_subset_right (s := C w))) ⟨hzC w hw', hw⟩
    exact ⟨π, fun j => ((hπ j).filter_mono (nhdsWithin_le_iff.2
      (inter_mem (hCn w hw' w (hzC w hw')) (hCn z hz w hw)))).fun_comp U⟩
  · exact h.continuous_moving.continuousAt.comp_continuousWithinAt
      (((hS z hz).continuousOn j z (hzC z hz)).mono_of_mem_nhdsWithin (hCn z hz z (hzC z hz)))
  · refine (hreg (C z) (hCs z hz) (hCn z hz) (S z) (hS z hz) j).2 z (hzC z hz) fun hE => hφ ?_
    have h1 : U (S z j z) = H.puncture := by
      show H.moving Pm Pp u v _ = _
      rw [TwistedDiagram.moving_of_notMem ((hS z hz).notMem j z (hzC z hz)),
        (h.eq_puncture_iff _).2 hE, H.twist.toFun_of_notMem _ _ fun hp =>
          disjoint_left.1 H.twist.disjoint_support hp H.endChart_spec.1]
    exact h1 ▸ hs
  · have hz' : z ∈ planeStrip \ B := ⟨Ioo_subset_Icc_self hzi, hz⟩
    refine ⟨_, inter_mem ?_ ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hzi),
      (hreg (C z) (hCs z hz') (hCn z hz') (S z) (hS z hz') j).1⟩
    have := hCn z hz' z (hzC z hz')
    rwa [nhdsWithin_eq_nhds.2 (planeStrip_mem_nhds hzi)] at this
  · rw [hquiet]
    exact (hreg _ hTs hTn T hT j).1
  · exact hT.section_eq j z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  · have hzT : z ∈ planeStrip ∩ {z | z.im ∉ Complex.im '' B} := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have hz' := hTs hzT
    obtain ⟨π, hπ⟩ := ((hS z hz').mono inter_subset_left).exists_perm
      (hT.mono (inter_subset_right (s := C z))) ⟨hzC z hz', hzT⟩
    refine ⟨π, fun j => ?_⟩
    have h1 := (hπ j).filter_mono (nhdsWithin_le_iff.2
      (inter_mem (hCn z hz' z (hzC z hz')) (hTn z hzT)))
    rwa [nhdsWithin_eq_nhds.2 (planeStrip_mem_nhds hz.1)] at h1

end BorderedFloer.Isotopy
