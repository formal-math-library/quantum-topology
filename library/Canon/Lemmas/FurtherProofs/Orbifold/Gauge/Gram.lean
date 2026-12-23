/-
Riemannian metrics on orbifolds given by positive definite matrices in frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch

/-!
# Metrics on orbifolds as matrices

Another Riemannian metric on an orbifold with frames is given by its matrix on the dual frames.  So
metrics can be glued with a cut-off function: along an isometric piece the metric is prescribed.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.tensor P`: a matrix as a tensor.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.ofGram`: the metric of a field of matrices.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.contMDiffOn_matrix`: fields of matrices which are smooth
  near each point.
* `FurtherProofs.Orbifold.MetricFrame.exists_isIsometry_stretch`: a metric which is that of
  another orbifold where a cut-off function is one.
-/

open scoped Manifold ContDiff Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

section Matrix

/-- A matrix as a tensor. -/
def tensor (P : Matrix (Fin n) (Fin n) ℝ) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (P i)

/-- A field of matrices in a gauge. -/
theorem read_tensor (k : T.cover.Index) (Q : Cover I X → Matrix (Fin n) (Fin n) ℝ)
    (y : Cover I X) :
    (MetricBundle.trivial T ℝ).forms.forms.cover.read k (fun y => tensor (Q y)) y =
      tensor (T.cover.turn k y * Q y * (T.cover.turn k y)ᵀ) := by
  refine PiLp.ext fun i => PiLp.ext fun l => ?_
  have h1 : (MetricBundle.trivial T ℝ).forms.forms.cover.read k (fun y => tensor (Q y)) y i l =
      ∑ a, T.cover.turn k y i a * ∑ b, T.cover.turn k y l b * Q y a b := by
    refine (congrArg (fun p : PiLp 2 fun _ : Fin n => ℝ => p l)
      ((MetricBundle.trivial T ℝ).forms.cover.forms_turn_apply k y _ i)).trans ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg (T.cover.turn k y i a * ·)
      ((MetricBundle.trivial T ℝ).cover.forms_turn_apply k y _ l)
  rw [h1]
  show _ = ((T.cover.turn k y * Q y) * (T.cover.turn k y)ᵀ) i l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- **Fields of matrices** which near each chosen point are given by smooth fields on the manifold
are smooth in the gauges. -/
theorem contMDiffOn_matrix [I.Boundaryless] {P : X → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x, ∃ Q : Cover I X → Matrix (Fin n) (Fin n) ℝ,
      (∀ i l, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (T.cover.turn (T.cover.index (lift x)) y * Q y *
        (T.cover.turn (T.cover.index (lift x)) y)ᵀ) i l) (lift x)) ∧
        P ∘ proj =ᶠ[𝓝[insert (lift x) regular] lift x] Q) (k : T.cover.Index) (i l : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (T.cover.turn k y * P (proj y) * (T.cover.turn k y)ᵀ) i l)
      (T.cover.source k) := by
  set F := (MetricBundle.trivial T ℝ).forms.forms
  have hF {Q : Cover I X → Matrix (Fin n) (Fin n) ℝ} {k : T.cover.Index} {y : Cover I X}
      (hk : y ∈ T.cover.source k) :
      F.cover.IsSmoothAt (fun y => tensor (Q y)) y ↔ ∀ i l, ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y => (T.cover.turn k y * Q y * (T.cover.turn k y)ᵀ) i l) y := by
    rw [InstantonKnot.MetricBundle.isSmoothAt_iff hk]
    have h1 : F.cover.read k (fun y => tensor (Q y)) =
        fun y => tensor (T.cover.turn k y * Q y * (T.cover.turn k y)ᵀ) := funext (read_tensor k Q)
    rw [h1]
    refine ⟨fun h i l => ?_, fun h => ?_⟩
    · exact (PiLp.proj 2 (fun _ : Fin n => ℝ) l : _ →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y
        ((PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i : _ →L[ℝ] _).contMDiff
          |>.contMDiffAt.comp y h)
    · exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp y (contMDiffAt_pi_space.2
        fun i => (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp y
          (contMDiffAt_pi_space.2 (h i)))
  have h1 : F.IsSmooth fun x => tensor (P x) := MetricBundle.isSmooth_iff.2 fun x => by
    have h2 (x : X) : ∃ g, F.cover.IsSmoothAt g (lift x) ∧
        (fun x => tensor (P x)) ∘ proj =ᶠ[𝓝[insert (lift x) regular] lift x] g := by
      obtain ⟨Q, hQ, hP⟩ := h x
      exact ⟨fun y => tensor (Q y), (hF (T.cover.mem_source_index _)).2 hQ,
        hP.mono fun y hy => congrArg tensor hy⟩
    obtain ⟨g, hg, hg'⟩ := h2 x
    exact InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq hg
      (MetricBundle.eventuallyEq_of_exists (.of_forall h2) hg
        (hg'.filter_mono (nhdsWithin_mono _ (subset_insert _ _))))
  exact fun y hy => ((hF hy).1 (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt h1 y) i
    l).contMDiffWithinAt

end Matrix

/-- The metric with given matrices on the dual frames. -/
def Stretch.ofGram (T : MetricFrame I X n) (P : X → Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ x, (P x).PosDef) (hP : ∀ k i l, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => (T.cover.turn k y * P (proj y) * (T.cover.turn k y)ᵀ) i l) (T.cover.source k)) :
    T.Stretch where
  toFun x := CFC.sqrt (P x)
  det_pos x := (InstantonKnot.posDef_sqrt (hpos x)).det_pos
  contMDiffOn := (InstantonKnot.MetricFrame.Stretch.ofGram T.cover (P ∘ proj)
    (fun y => hpos (proj y)) hP).contMDiffOn

/-- The orthogonal part of a matrix of positive determinant. -/
private theorem mul_inv_sqrt_mem {B : Matrix (Fin n) (Fin n) ℝ} (hB : 0 < B.det)
    (hP : (Bᵀ * B).PosDef) :
    B * (CFC.sqrt (Bᵀ * B))⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  set G := CFC.sqrt (Bᵀ * B)
  have hG : G.PosDef := InstantonKnot.posDef_sqrt hP
  have hu : IsUnit G.det := hG.det_pos.ne'.isUnit
  have hGT : Gᵀ = G := by simpa using hG.isHermitian.eq
  have h : (B * G⁻¹)ᵀ * (B * G⁻¹) = 1 :=
    calc (B * G⁻¹)ᵀ * (B * G⁻¹) = G⁻¹ * (Bᵀ * B) * G⁻¹ := by
          rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hGT]
          simp only [Matrix.mul_assoc]
      _ = G⁻¹ * G * (G * G⁻¹) := by
          rw [← CFC.sqrt_mul_sqrt_self (Bᵀ * B) hP.posSemidef.nonneg]
          simp only [Matrix.mul_assoc, G]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_nonsing_inv _ hu]
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 h,
    (mul_self_eq_one_iff.1 h1).resolve_right fun h2 => by
      have h3 := mul_pos hB hG.inv.det_pos
      rw [← Matrix.det_mul, h2] at h3
      linarith⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
  {j : OpenPartialHomeomorph X' X} [I.Boundaryless] [I'.Boundaryless]

/-- **A metric which is prescribed along a piece.**  It stays what it is where the piece is already
isometric. -/
theorem exists_isIsometry_stretch (hj : T'.IsPositive T j) {φ : X → ℝ}
    (hφ : IsSmoothFunction I φ) (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1)
    (hs : tsupport φ ⊆ j.target) :
    ∃ G : T.Stretch, (∀ y, (G.toFun y).PosDef ∧ (φ y = 0 → G.toFun y = 1)) ∧
      (∀ {s : Set X'} (hs : IsOpen s), T'.IsIsometry T (j.restrOpen s hs) →
        ∀ x ∈ j.source ∩ s, G.toFun (j x) = 1) ∧
      ∀ {s : Set X'} (hs : IsOpen s), (∀ x ∈ j.source ∩ s, φ (j x) = 1) →
        T'.IsIsometry (T.stretch G) (j.restrOpen s hs) := by
  have he := hj
  choose e he _ using he
  have hB (x : X') : ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧ ∀ hx : x ∈ j.source,
      T'.cover.derivMatrix T.cover (e x hx) (lift x) = B := by
    by_cases hx : x ∈ j.source
    · exact ⟨_, hj.det_pos (he x hx) (he x hx).lift_mem_source, fun _ => rfl⟩
    · exact ⟨1, by simp, fun h => absurd h hx⟩
  choose B hB hB' using hB
  -- the derivative of each lift at the regular points
  have hD {x : X'} (hx : x ∈ j.source) {y : Cover I' X'} (hy : y ∈ (e x hx).source)
      (hr : y ∈ insert (lift x) regular) :
      T'.cover.derivMatrix T.cover (e x hx) y = B (proj y) := by
    obtain rfl | hr := hr
    · rw [hB', proj_lift]
    · have hx' := (he x hx).proj_mem_source hy
      rw [(he x hx).derivMatrix_eq T' T hy hr (he _ hx'), hB']
  let P : X → Matrix (Fin n) (Fin n) ℝ := fun y =>
    φ y • ((B (j.symm y))ᵀ * B (j.symm y)) + (1 - φ y) • 1
  have hP0 {y : X} (hy : φ y = 0) : P y = 1 := by simp only [P, hy, zero_smul, sub_zero, one_smul,
    zero_add]
  have hBB (x : X') : ((B x)ᵀ * B x).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self (B x)
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (hB x).ne'.isUnit))
  have hpos (y : X) : (P y).PosDef := by
    rcases (h0 y).eq_or_lt with h | h
    · rw [hP0 h.symm]
      exact Matrix.PosDef.one
    · exact ((hBB _).smul h).add_posSemidef (Matrix.PosSemidef.one.smul (sub_nonneg.2 (h1 y)))
  have hPs := contMDiffOn_matrix (T := T) (P := P) fun x => by
    have hk := T.cover.mem_source_index (lift x)
    set k := T.cover.index (lift x)
    by_cases hx : x ∈ tsupport φ
    · have hx' := j.map_target (hs hx)
      have hex := he _ hx'
      have hexs := hex.symm
      rw [j.right_inv (hs hx)] at hexs
      set d := e _ hx'
      set Q : Cover I X → Matrix (Fin n) (Fin n) ℝ := fun y => φ (proj y) •
        ((T'.cover.derivMatrix T.cover d (d.symm y))ᵀ *
          T'.cover.derivMatrix T.cover d (d.symm y)) + (1 - φ (proj y)) • 1
      refine ⟨Q, fun i l => ?_, ?_⟩
      · have hm := T'.cover.mem_source_index (lift (j.symm x))
        set m := T'.cover.index (lift (j.symm x))
        have hO := ((d.isOpen_inter_preimage_symm (T'.cover.isOpen_source m)).inter
          (T.cover.isOpen_source k)).mem_nhds ⟨⟨hexs.lift_mem_source, by
            rw [mem_preimage, hexs.apply_lift]; exact hm⟩, hk⟩
        have h2 : (fun y => (T.cover.turn k y * Q y * (T.cover.turn k y)ᵀ) i l)
            =ᶠ[𝓝 (lift x)] fun y => φ (proj y) *
              (∑ p, T'.cover.pushMatrix T.cover d k m y p i *
                T'.cover.pushMatrix T.cover d k m y p l) +
              (1 - φ (proj y)) * (1 : Matrix (Fin n) (Fin n) ℝ) i l := by
          filter_upwards [hO] with z ⟨⟨hz, _⟩, hzk⟩
          have h3 := InstantonKnot.MetricFrame.pushMatrix_eq (T' := T'.cover) m hzk fun i => by
            have h4 := InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover d
              (d.symm z) i
            rwa [d.right_inv hz] at h4
          have h4 : (T'.cover.pushMatrix T.cover d k m z)ᵀ * T'.cover.pushMatrix T.cover d k m z =
              T.cover.turn k z * ((T'.cover.derivMatrix T.cover d (d.symm z))ᵀ *
                T'.cover.derivMatrix T.cover d (d.symm z)) * (T.cover.turn k z)ᵀ := by
            rw [h3]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (T'.cover.turn m (d.symm z))ᵀ,
              InstantonKnot.transpose_mul_of_mem (T'.cover.turn_mem m _), one_mul]
          have h5 := congrFun (congrFun h4 i) l
          rw [Matrix.mul_apply] at h5
          simp only [Matrix.transpose_apply] at h5
          rw [h5]
          simp only [Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
            InstantonKnot.MetricFrame.turn_mul_transpose, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]
        have h3 (p i : Fin n) := (InstantonKnot.MetricFrame.contMDiffOn_pushMatrix
          hex.contMDiffOn hex.contMDiffOn_symm k m p i).contMDiffAt hO
        have h4 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => φ (proj y)) (lift x) :=
          hφ.isSmoothFunctionAt x
        exact ((h4.mul (contMDiffAt_finsetSum fun p _ => (h3 p i).mul (h3 p l))).add
          ((contMDiffAt_const.sub h4).mul contMDiffAt_const)).congr_of_eventuallyEq h2
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (d.open_target.mem_nhds hexs.lift_mem_source)] with y hy hyd
        have h2 : d.symm y ∈ insert (lift (j.symm x)) regular :=
          hy.imp (fun h => by rw [h, hexs.apply_lift]) (hexs.mem_regular_iff hyd).2
        have h3 : T'.cover.derivMatrix T.cover d (d.symm y) = B (j.symm (proj y)) :=
          (hD hx' (d.map_target hyd) h2).trans (congrArg B (hexs.proj_apply hyd))
        simp only [Q, P, Function.comp_apply, h3]
    · refine ⟨fun _ => 1, fun i l => ?_, ?_⟩
      · simp only [mul_one, InstantonKnot.MetricFrame.turn_mul_transpose]
        exact contMDiffAt_const
      · have h2 : ∀ᶠ y : Cover I X in 𝓝 (lift x), (proj y : X) ∉ tsupport φ :=
          ((isClosed_tsupport φ).isOpen_compl.preimage continuous_proj).mem_nhds
            (by rwa [mem_preimage, proj_lift])
        exact (h2.mono fun y hy => hP0 (image_eq_zero_of_notMem_tsupport hy)).filter_mono
          nhdsWithin_le_nhds
  refine ⟨.ofGram T P hpos hPs, fun y => ⟨InstantonKnot.posDef_sqrt (hpos y), fun hy => ?_⟩,
    fun {s} hso h x hx => ?_, fun {s} hso h x hx => ?_⟩
  · show CFC.sqrt (P y) = 1
    rw [hP0 hy, CFC.sqrt_one]
  · have h2 := (he x hx.1).restrOpen hso hx.2
    have h3 := h.derivMatrix_mem h2 h2.lift_mem_source
    have h3 : (B x)ᵀ * B x = 1 := InstantonKnot.transpose_mul_of_mem (hB' x hx.1 ▸ h3)
    show CFC.sqrt (P (j x)) = 1
    simp only [P, j.left_inv hx.1, h3, ← add_smul, add_sub_cancel, one_smul, CFC.sqrt_one]
  set G := Stretch.ofGram T P hpos hPs
  have h2 := (he x hx.1).restrOpen hso hx.2
  set d := (e x hx.1).restrOpen (proj ⁻¹' s) (hso.preimage continuous_proj)
  refine ⟨d, h2, h2.contMDiffOn, h2.contMDiffOn_symm, fun y hy =>
    ⟨T'.cover.derivMatrix (T.stretch G).cover d y, h2.derivMatrix_mem (fun y hy hr => ?_) hy,
      InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover (T.stretch G).cover d y⟩⟩
  have h3 : G.toFun (proj (d y)) = CFC.sqrt ((B (proj y))ᵀ * B (proj y)) := by
    refine congrArg CFC.sqrt (?_ : P (proj (d y)) = _)
    have h4 := h2.proj_mem_source hy
    rw [show proj (d y) = j (proj y) from h2.proj_apply hy]
    simp only [P, h _ h4, j.left_inv h4.1, one_smul, sub_self, zero_smul, add_zero]
  have h4 : T'.cover.derivMatrix (T.stretch G).cover d y =
      B (proj y) * (CFC.sqrt ((B (proj y))ᵀ * B (proj y)))⁻¹ := by
    refine (T.stretch G).cover.eq_of_sum_smul_frame_eq (x := d y) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover (T.stretch G).cover d y i).symm.trans
        ((InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover d y i).trans ?_)
    have h5 := InstantonKnot.posDef_sqrt (hBB (proj y))
    have h6 : T'.cover.derivMatrix T.cover d y = B (proj y) := hD hx.1 hy.1 (.inr hr)
    show _ = ∑ l, _ • ∑ q, G.toFun (proj (d y)) l q • T.cover.frame q (d y)
    rw [← InstantonKnot.sum_mul_smul, h3, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ h5.det_pos.ne'.isUnit, mul_one, h6]
  rw [h4]
  exact mul_inv_sqrt_mem (hB _) (hBB _)

end FurtherProofs.Orbifold.MetricFrame
