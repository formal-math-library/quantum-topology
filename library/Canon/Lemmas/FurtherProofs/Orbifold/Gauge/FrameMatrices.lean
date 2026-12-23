/-
Matrices between frames of orbifolds which are identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Lift

/-!
# Matrices between frames

Two frames of an orbifold with the same gauges differ by a field of matrices.  If a part of another
orbifold is identified with it, for both frames, then the matrices are the same there.  At regular
points this is so since the lifts are unique, and it follows at the singular points.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.matrices T`: the fields of matrices which are smooth in the
  gauges.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.matrix_eq`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

section

variable {T : MetricFrame I X n} {B B' : X → Matrix (Fin n) (Fin n) ℝ}

variable (T) in
/-- The fields of matrices of positive determinant which are smooth in the gauges. -/
def matrices : Set (X → Matrix (Fin n) (Fin n) ℝ) := range (Stretch.toFun (T := T))

theorem one_mem_matrices : (fun _ => 1) ∈ T.matrices := ⟨1, rfl⟩

theorem mul_mem_matrices (h : B ∈ T.matrices) (h' : B' ∈ T.matrices) :
    (fun x => B x * B' x) ∈ T.matrices := by
  obtain ⟨G, rfl⟩ := h
  obtain ⟨G', rfl⟩ := h'
  exact ⟨G * G', rfl⟩

variable [I.Boundaryless]

/-- The frames of another metric have the same fields of matrices. -/
theorem matrices_stretch (G : T.Stretch) : (T.stretch G).matrices = T.matrices :=
  Subset.antisymm (range_subset_iff.2 fun G' => ⟨⟨G'.toFun, G'.det_pos, G'.contMDiffOn⟩, rfl⟩)
    (range_subset_iff.2 fun G' => ⟨⟨G'.toFun, G'.det_pos, G'.contMDiffOn⟩, rfl⟩)

theorem inv_mem_matrices (h : B ∈ T.matrices) : (fun x => (B x)⁻¹) ∈ T.matrices := by
  obtain ⟨G, rfl⟩ := h
  exact matrices_stretch G ▸ ⟨G.inv, rfl⟩

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T T₁ : MetricFrame I X n}
  {T' T₁' : MetricFrame I' X' n} {j j₁ : OpenPartialHomeomorph X' X} {x : X'}

private theorem conj_conj {U V A : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) :
    U * Vᵀ * (V * A * Vᵀ) * (U * Vᵀ)ᵀ = U * A * Uᵀ := by
  calc U * Vᵀ * (V * A * Vᵀ) * (U * Vᵀ)ᵀ = U * (Vᵀ * V) * A * (Vᵀ * V) * Uᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
    _ = _ := by rw [hV, mul_one, mul_one]

/-- Fields of matrices over orbifolds which are identified agree if they do so at the regular
points. -/
private theorem IsIdentification.eq_of_regular [I'.Boundaryless] (h : T'.IsIdentification T j)
    (G : T.Stretch) (G' : T'.Stretch)
    (hG : ∀ z ∈ j.source, lift (I := I') z ∈ regular → G.toFun (j z) = G'.toFun z)
    (hx : x ∈ j.source) : G.toFun (j x) = G'.toFun x := by
  obtain ⟨e, he⟩ := h x hx
  set k := T.cover.index (lift (j x))
  set l := T'.cover.index (lift x)
  have hk : e (lift x) ∈ T.cover.source k := he.apply_lift ▸ T.cover.mem_source_index _
  have hl : lift x ∈ T'.cover.source l := T'.cover.mem_source_index _
  let R (y : Cover I' X') := T'.cover.pushMatrix T.cover e k l (e y)
  let g (y : Cover I X) := T.cover.turn k y * G.toFun (proj y) * (T.cover.turn k y)ᵀ
  let g' (y : Cover I' X') := T'.cover.turn l y * G'.toFun (proj y) * (T'.cover.turn l y)ᵀ
  have hR : ContinuousAt R (lift x) := continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
    (he.toIsLift.contMDiffAt_pushMatrix he.lift_mem_source hk hl a b).continuousAt
  have h1 : ContinuousAt g (e (lift x)) := continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
    ((G.contMDiffOn k a b).contMDiffAt ((T.cover.isOpen_source k).mem_nhds hk)).continuousAt
  have h1' : ContinuousAt g' (lift x) := continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
    ((G'.contMDiffOn l a b).contMDiffAt ((T'.cover.isOpen_source l).mem_nhds hl)).continuousAt
  have h2 : ContinuousAt (fun y => R y * g (e y) * (R y)ᵀ) (lift x) :=
    (hR.mul (h1.comp (e.continuousAt he.lift_mem_source))).mul
      (continuous_id.matrix_transpose.continuousAt.comp hR)
  have h3 {y : Cover I' X'} (hy : y ∈ e.source) (hy' : y ∈ insert (lift x) regular)
      (hyk : e y ∈ T.cover.source k) : R y * g (e y) * (R y)ᵀ =
        T'.cover.turn l y * G.toFun (j (proj y)) * (T'.cover.turn l y)ᵀ := by
    rw [show R y = _ from he.pushMatrix_eq hy hy' hyk, ← he.proj_apply hy]
    exact conj_conj (T.cover.transpose_mul_turn k _)
  have h4 := tendsto_nhds_unique_of_eventuallyEq (h2.mono_left nhdsWithin_le_nhds)
    (h1'.mono_left (nhdsWithin_le_nhds (s := regular))) <| by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (e.open_source.mem_nhds he.lift_mem_source), mem_nhdsWithin_of_mem_nhds
          ((e.continuousAt he.lift_mem_source).preimage_mem_nhds
            ((T.cover.isOpen_source k).mem_nhds hk))] with y hy hye hyk
      rw [h3 hye (.inr hy) hyk, hG _ (he.proj_mem_source hye) (lift_mem_regular_iff.2 hy)]
  have h5 := congrArg (fun A => (T'.cover.turn l (lift x))ᵀ * A * T'.cover.turn l (lift x))
    ((h3 he.lift_mem_source (mem_insert _ _) hk).symm.trans h4)
  have h6 (A : Matrix (Fin n) (Fin n) ℝ) : (T'.cover.turn l (lift x))ᵀ *
      (T'.cover.turn l (lift x) * A * (T'.cover.turn l (lift x))ᵀ) * T'.cover.turn l (lift x) =
        A := by
    calc _ = ((T'.cover.turn l (lift x))ᵀ * T'.cover.turn l (lift x)) * A *
        ((T'.cover.turn l (lift x))ᵀ * T'.cover.turn l (lift x)) := by simp only [mul_assoc]
      _ = A := by rw [T'.cover.transpose_mul_turn, one_mul, mul_one]
  simpa only [g', h6, proj_lift] using h5

/-- **The matrices between the frames** on a part of an orbifold. -/
theorem IsIdentification.matrix_eq [I'.Boundaryless] (h : T'.IsIdentification T j)
    (h₁ : T₁'.IsIdentification T₁ j₁) {B : X → Matrix (Fin n) (Fin n) ℝ}
    {B' : X' → Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ T.matrices) (hB' : B' ∈ T'.matrices)
    (hT : ∀ i y, T₁.cover.frame i y = ∑ l, B (proj y) i l • T.cover.frame l y)
    (hT' : ∀ i y, T₁'.cover.frame i y = ∑ l, B' (proj y) i l • T'.cover.frame l y)
    (hj : j₁ ≈ j) (hx : x ∈ j.source) : B (j x) = B' x := by
  obtain ⟨G, rfl⟩ := hB
  obtain ⟨G', rfl⟩ := hB'
  refine h.eq_of_regular G G' (fun z hz hr => ?_) hx
  obtain ⟨e, he⟩ := h z hz
  obtain ⟨e₁, he₁⟩ := h₁ z (hj.source_eq.superset hz)
  have h2 : e₁ (lift z) = e (lift z) :=
    he₁.apply_lift.trans ((congrArg lift (hj.eqOn (hj.source_eq.superset hz))).trans
      he.apply_lift.symm)
  have h3 : e₁ =ᶠ[𝓝 (lift z)] e := by
    obtain ⟨V, hV, hzV, -, hinj⟩ :=
      exists_injOn_proj ((he.mem_regular_iff he.lift_mem_source).2 hr)
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      e₁.open_source.mem_nhds he₁.lift_mem_source,
      (e.continuousAt he.lift_mem_source).preimage_mem_nhds (hV.mem_nhds hzV),
      (e₁.continuousAt he₁.lift_mem_source).preimage_mem_nhds (h2 ▸ hV.mem_nhds hzV)]
      with y h4 h5 h6 h7
    refine hinj h7 h6 ?_
    rw [he.proj_apply h4, he₁.proj_apply h5]
    exact hj.eqOn (he₁.proj_mem_source h5)
  refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift z)) fun i => ?_
  have h4 : (mfderiv I' I e₁ (lift z) (T₁'.cover.frame i (lift z)) : E) =
      mfderiv I' I e (lift z) (T₁'.cover.frame i (lift z)) :=
    congrArg (fun L : TangentSpace I' (lift (I := I') z) →L[ℝ] E => L (T₁'.cover.frame i (lift z)))
      h3.mfderiv_eq
  have h5 := hT i (e (lift z))
  rw [he.proj_apply he.lift_mem_source, proj_lift] at h5
  have h6 : (T₁.cover.frame i (e₁ (lift z)) : E) = T₁.cover.frame i (e (lift z)) :=
    congrArg (fun y => (T₁.cover.frame i y : E)) h2
  refine h5.symm.trans (h6.symm.trans ((he₁.mfderiv_frame i he₁.lift_mem_source
    (mem_insert _ _)).symm.trans (h4.trans ?_)))
  rw [hT', map_sum, proj_lift]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (congrArg _
    (he.mfderiv_frame l he.lift_mem_source (mem_insert _ _)))

end FurtherProofs.Orbifold.MetricFrame
