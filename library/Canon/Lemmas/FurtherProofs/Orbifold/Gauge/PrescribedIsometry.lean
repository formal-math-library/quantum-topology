/-
Metrics on orbifolds which are prescribed along a whole piece.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFrame

/-!
# A metric which is prescribed along a whole piece

Let an orbifold with frames have an open piece with frames of its own and the same orientation, and
let the metrics agree near the edge of the piece.  Then the orbifold has another metric which is
that of the piece on the whole piece.  Near the edge and off the piece the frames are kept.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_isIsometry_of_restrOpen`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **A metric which is prescribed along a whole piece**, if it is already so near the edge of the
piece.  There the frames are kept. -/
theorem exists_isIsometry_of_restrOpen (hj : T'.IsPositive T j) {D : Set X} (hD : IsOpen D)
    (hjD : j.target ∪ D = univ) {s : Set X'} (hs : IsOpen s)
    (h : T'.IsIsometry T (j.restrOpen s hs)) (hsD : ∀ x ∈ j.source, j x ∈ D → x ∈ s) :
    ∃ T₁ : MetricFrame I X n, T₁.IsPositive T (.refl X) ∧ T'.IsIsometry T₁ j ∧
      ∀ x ∈ D, T.AgreesAt T₁ id x := by
  obtain ⟨φ, hφ, h0, h1, h2⟩ := exists_isSmoothFunction_zero_one_nhds I
    j.open_target.isClosed_compl hD.isClosed_compl (disjoint_compl_left_iff_subset.2 fun y hy =>
      (hjD.ge (mem_univ y)).resolve_right hy)
  obtain ⟨W, hW, hDW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hφs : tsupport φ ⊆ j.target := fun y hy => by_contra fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy
  obtain ⟨G, hG1, hG2, hG⟩ := exists_isIsometry_stretch hj hφ (fun y => (h2 y).1)
    (fun y => (h2 y).2) hφs
  have hG0 {y : X} (hy : y ∈ D) : G.toFun y = 1 := by
    by_cases hy' : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy', j.right_inv hy'⟩
      exact hG2 hs h x ⟨hx, hsD x hx hy⟩
    · exact (hG1 y).2 (image_eq_zero_of_notMem_tsupport fun h => hy' (hφs h))
  have hT : T.IsIdentification (T.stretch G) (.ofSet D hD) := isIdentification_ofSet hD
    fun i z hz => by
      show ∑ l, G.toFun (proj z) i l • T.cover.frame l z = T.cover.frame i z
      rw [hG0 hz]
      simp [Matrix.one_apply]
  refine ⟨T.stretch G, fun y _ => ⟨_, isLift_refl y, contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, fun z _ => ⟨G.toFun (proj z), G.det_pos _, fun i => ?_⟩⟩,
    fun x hx => ?_, fun x hx => hT.agreesAt hx⟩
  · show mfderiv I I id z ((T.stretch G).cover.frame i z) = _
    rw [mfderiv_id]
    rfl
  · by_cases hx' : j x ∈ D
    · obtain ⟨d, hd, h3⟩ := h x ⟨hx, hsD x hx hx'⟩
      obtain ⟨e, he, h4⟩ := hT.isIsometry (j x) hx'
      exact ⟨_, (hd.trans he).congr fun y hy => ⟨((hd.trans he).proj_mem_source hy).1.1, rfl⟩,
        h3.trans h4⟩
    · obtain ⟨e, he, h3⟩ := hG (j.isOpen_inter_preimage hW) (fun x hx => hW1 _ hx.2.2) x
        ⟨hx, hx, hDW hx'⟩
      exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h3⟩

end FurtherProofs.Orbifold.MetricFrame
