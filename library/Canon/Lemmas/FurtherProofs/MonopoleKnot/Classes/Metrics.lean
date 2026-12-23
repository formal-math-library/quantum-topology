/-
Spin-c structures for another metric and other frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Rotations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Spin-c structures for all metrics

Let a manifold have frames for two Riemannian metrics and one orientation.  Up to rotations, the
second frames are the combinations of the first with the rows of the square root of the matrix of
the second metric.  So a spin-c structure for the first metric gives one for the second: it is
stretched and then turned.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_stretch_eq`: a change of the metric does not
  depend on the gauges.
* `FurtherProofs.MonopoleKnot.exists_stretch_regauge`: other frames are stretched and turned ones.
* `FurtherProofs.MonopoleKnot.isIdentification_stretch_regauge`: where the frames do not change,
  the structure and its connection stay the same.
* `FurtherProofs.MonopoleKnot.isIso_stretch_regauge_iff`: isomorphisms stay the same.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}

/-- The frame at a point is linearly independent. -/
theorem eq_one_of_sum_smul_frame {x : M} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, ∑ l, A i l • T.frame l x = T.frame i x) : A = 1 := by
  set R := T.turn (T.index x) x
  have hR : Rᵀ * R = 1 := transpose_mul_of_mem (T.turn_mem _ x)
  have h1 : R * A * Rᵀ = 1 := by
    refine eq_of_sum_smul_eq ((T.isLocalFrameOn _).linearIndependent (T.mem_source_index x))
      fun i => ?_
    rw [← sum_mul_smul, ← sum_mul_smul, Matrix.mul_assoc, hR, mul_one, one_mul, sum_mul_smul]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (h j)
  calc A = Rᵀ * R * A * (Rᵀ * R) := by rw [hR, one_mul, mul_one]
    _ = Rᵀ * (R * A * Rᵀ) * R := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, mul_one, hR]

/-- The orthogonal part of a matrix of positive determinant. -/
theorem mul_inv_sqrt_mem {B P : Matrix (Fin n) (Fin n) ℝ} (hB : 0 < B.det) (hP : P.PosDef)
    (h : P = Bᵀ * B) : B * (CFC.sqrt P)⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hG := posDef_sqrt hP
  have hu : IsUnit (CFC.sqrt P).det := hG.det_pos.ne'.isUnit
  have hGT : (CFC.sqrt P)ᵀ = CFC.sqrt P := by simpa using hG.isHermitian.eq
  have h3 : (B * (CFC.sqrt P)⁻¹)ᵀ * (B * (CFC.sqrt P)⁻¹) = 1 := by
    calc (B * (CFC.sqrt P)⁻¹)ᵀ * (B * (CFC.sqrt P)⁻¹)
        = (CFC.sqrt P)⁻¹ * (Bᵀ * B) * (CFC.sqrt P)⁻¹ := by
          rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hGT]
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg, h]
      _ = 1 := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_nonsing_inv _ hu]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 h3,
    ?_⟩
  have h4 := congrArg Matrix.det h3
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h4
  refine (mul_self_eq_one_iff.1 h4).resolve_right fun h5 => ?_
  have h6 : 0 < (B * (CFC.sqrt P)⁻¹).det := by
    rw [Matrix.det_mul]
    exact mul_pos hB hG.inv.det_pos
  exact h6.not_ge (h5.trans_le (by norm_num))

/-- Another metric has the frames of a stretched one, turned at each point. -/
theorem exists_isIsometry_stretch_refl (h : T'.IsPositive T (.refl M)) :
    ∃ G : T.Stretch, (∀ x, (G.toFun x).PosDef) ∧ T'.IsIsometry (T.stretch G) (.refl M) ∧
      ∀ x, (∀ i, T'.frame i x = T.frame i x) → G.toFun x = 1 := by
  obtain ⟨G₀, -, h₀⟩ := exists_isIsometry_stretch h (φ := fun _ => 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (subset_univ _)
  have h₁ := h₀ isOpen_univ fun _ _ => rfl
  have h₂ (x : M) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i,
      T'.frame i x = ∑ l, (R * G₀.toFun x) i l • T.frame l x := by
    obtain ⟨R, hR, h₃⟩ := h₁.exists_turn x ⟨trivial, trivial⟩
    refine ⟨R, hR, fun i => ?_⟩
    have h₄ : mfderiv I I id x (T'.frame i x) = ∑ l, R i l • (T.stretch G₀).frame l x := h₃ i
    rw [mfderiv_id] at h₄
    exact h₄.trans (sum_mul_smul _ _ _ i).symm
  let P (x : M) : Matrix (Fin n) (Fin n) ℝ := (G₀.toFun x)ᵀ * G₀.toFun x
  have hpos (x : M) : (P x).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self (G₀.toFun x)
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (G₀.det_pos x).ne'.isUnit))
  have hP (k : T.Index) (i j : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => (T.turn k x * P x * (T.turn k x)ᵀ) i j) (T.source k) := by
    refine (contMDiffOn_finsetSum (t := Finset.univ) fun l _ =>
      (G₀.contMDiffOn k l i).mul (G₀.contMDiffOn k l j)).congr fun x _ => ?_
    set R := T.turn k x
    have hR : Rᵀ * R = 1 := transpose_mul_of_mem (T.turn_mem k x)
    have h₃ : R * P x * Rᵀ = (R * G₀.toFun x * Rᵀ)ᵀ * (R * G₀.toFun x * Rᵀ) := by
      calc R * P x * Rᵀ = R * (G₀.toFun x)ᵀ * (Rᵀ * R) * G₀.toFun x * Rᵀ := by
            rw [hR, mul_one]
            simp only [P, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h₃, Matrix.mul_apply]
    rfl
  have hPR {x : M} {R : Matrix (Fin n) (Fin n) ℝ}
      (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
      (R * G₀.toFun x)ᵀ * (R * G₀.toFun x) = P x := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, transpose_mul_of_mem hR,
      one_mul]
  refine ⟨.ofGram T P hpos hP, fun x => posDef_sqrt (hpos x),
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨R, hR, h₃⟩ := h₂ x
    have h₄ : 0 < (R * G₀.toFun x).det := by
      rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, one_mul]
      exact G₀.det_pos x
    refine ⟨_, mul_inv_sqrt_mem h₄ (hpos x) (hPR hR).symm, fun i => ?_⟩
    show mfderiv I I id x (T'.frame i x) = ∑ l, _ • ∑ q, CFC.sqrt (P x) l q • T.frame q x
    rw [mfderiv_id, ← sum_mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (posDef_sqrt (hpos x)).det_pos.ne'.isUnit, mul_one]
    exact h₃ i
  · obtain ⟨R, hR, h₃⟩ := h₂ x
    have h₄ : R * G₀.toFun x = 1 := eq_one_of_sum_smul_frame (T := T) (x := x) fun i =>
      (h₃ i).symm.trans (hx i)
    have h₅ : P x = 1 := by rw [← hPR hR, h₄, Matrix.transpose_one, one_mul]
    show CFC.sqrt (P x) = 1
    rw [h₅, CFC.sqrt_one]

/-- The same change of the metric in other gauges. -/
theorem exists_stretch_eq (h : T'.frame = T.frame) (G : T.Stretch) :
    ∃ G' : T'.Stretch, G'.toFun = G.toFun := by
  let U : MetricFrame I M n :=
    { frame := T.frame
      Index := T.Index ⊕ T'.Index
      countable_index := by
        have := T.countable_index
        have := T'.countable_index
        infer_instance
      source := Sum.elim T.source T'.source
      isOpen_source := Sum.rec T.isOpen_source T'.isOpen_source
      exists_mem_source x := ⟨.inl _, T.mem_source_index x⟩
      turn := Sum.elim T.turn T'.turn
      turn_mem := Sum.rec T.turn_mem T'.turn_mem
      measurable_turn := Sum.rec T.measurable_turn T'.measurable_turn
      isLocalFrameOn := Sum.rec T.isLocalFrameOn (h ▸ T'.isLocalFrameOn) }
  refine ⟨⟨G.toFun, G.det_pos, fun k i j x hx => ContMDiffAt.contMDiffWithinAt ?_⟩, rfl⟩
  have hl := T.mem_source_index x
  set l := T.index x
  have h1 (i m) := U.contMDiffAt_change (k := .inr k) (l := .inl l) hx hl i m
  refine (contMDiffAt_finsetSum fun m _ => (contMDiffAt_finsetSum fun q _ =>
    (h1 i q).mul ((G.contMDiffOn l q m).contMDiffAt ((T.isOpen_source l).mem_nhds hl))).mul
      (h1 j m) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ m, (∑ q, U.change (.inr k) (.inl l) y i q *
        (T.turn l y * G.toFun y * (T.turn l y)ᵀ) q m) * U.change (.inr k) (.inl l) y j m)
        x).congr_of_eventuallyEq (.of_forall fun y => ?_)
  have h2 : T'.turn k y * G.toFun y * (T'.turn k y)ᵀ = U.change (.inr k) (.inl l) y *
      (T.turn l y * G.toFun y * (T.turn l y)ᵀ) * (U.change (.inr k) (.inl l) y)ᵀ := by
    have h3 : (T.turn l y)ᵀ * T.turn l y = 1 := T.transpose_mul_turn l y
    show _ = T'.turn k y * (T.turn l y)ᵀ * _ * (T'.turn k y * (T.turn l y)ᵀ)ᵀ
    calc _ = T'.turn k y * ((T.turn l y)ᵀ * T.turn l y) * G.toFun y *
          ((T.turn l y)ᵀ * T.turn l y) * (T'.turn k y)ᵀ := by rw [h3, mul_one, mul_one]
      _ = _ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun h2 i) j

end FurtherProofs.InstantonKnot.MetricFrame

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T T' : MetricFrame I M 4}

/-- Another metric has the frames of a stretched one, turned at each point. -/
theorem exists_stretch_regauge (h : T'.IsPositive T (.refl M)) :
    ∃ (G : T.Stretch) (A : SpinTurn M), (∀ x, (G.toFun x).PosDef) ∧
      T'.IsIdentification ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix) (.refl M) ∧
      ∀ x, (∀ i, T'.frame i x = T.frame i x) →
        G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1 := by
  obtain ⟨G, hG0, hG, hG1⟩ := MetricFrame.exists_isIsometry_stretch_refl h
  obtain ⟨R, hR, hm, hT, -⟩ := hG.exists_regauge
  obtain ⟨A, rfl, hA⟩ := exists_spinTurn hR hm
  refine ⟨G, A, hG0, hT, fun x hx => ?_⟩
  have h1 : A.matrix x = 1 := MetricFrame.eq_one_of_sum_smul_frame (T := T) (x := x) fun i => by
    have h2 : mfderiv I I id x (T'.frame i x) =
        ∑ l, A.matrix x i l • ∑ q, G.toFun x l q • T.frame q x := hT.mfderiv_frame i x (mem_univ x)
    rw [mfderiv_id, hG1 x hx] at h2
    refine Eq.trans ?_ (h2.symm.trans (hx i))
    exact Finset.sum_congr rfl fun l _ => congrArg (_ • ·) (by simp [Matrix.one_apply])
  exact ⟨hG1 x hx, h1, hA x h1⟩

variable [CompleteSpace E] {S : SpincBundle T} {G : T.Stretch} {A : SpinTurn M} {D : Set M}
  (hD : IsOpen D)

/-- A stretched and turned structure is the same where nothing is stretched or turned. -/
theorem isIdentification_stretch_regauge
    (h : ∀ x ∈ D, G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1) :
    S.plus.IsIdentification ((S.stretch G).regauge A).plus (.ofSet D hD) ∧
      S.minus.IsIdentification ((S.stretch G).regauge A).minus (.ofSet D hD) := by
  have hT : T.IsIdentification ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix)
      (.ofSet D hD) := by
    refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun i x hx => ?_⟩
    show mfderiv I I id x (T.frame i x) = ∑ l, A.matrix x i l • ∑ q, G.toFun x l q • T.frame q x
    rw [mfderiv_id, (h x hx).1, (h x hx).2.1]
    simp [Matrix.one_apply]
  have hG {x : M} (hx : x ∈ D) (i : Fin 4) : stretchForm G i x = 0 := stretchForm_eq_zero
    (Filter.eventually_of_mem (hD.mem_nhds hx) fun y hy => (h y hy).1) i
  constructor
  · refine MetricBundle.isIdentification_of_gauge hT id (fun k x _ hk => hk) (fun k x hx => ?_)
      fun k i x hx => ?_
    · refine LinearIsometryEquiv.ext fun p => ?_
      show S.plus.turn k x (star (A.left x : ℍ[ℝ]) * p) = _
      rw [(h x hx).2.2.1]
      simp
    · show ∑ l, A.matrix x i l • (∑ q, G.toFun x l q • S.plus.form k q x +
        (S.plus.turn k x).toLinearEquiv.conj
          (-(LinearMap.mul ℝ ℍ[ℝ] (leftPart (stretchForm G l x))))) = S.plus.form k i x
      simp only [hG hx, (h x hx).1, (h x hx).2.1]
      simp [Matrix.one_apply]
  · refine MetricBundle.isIdentification_of_gauge hT id (fun k x _ hk => hk) (fun k x hx => ?_)
      fun k i x hx => ?_
    · refine LinearIsometryEquiv.ext fun p => ?_
      show S.minus.turn k x (star (A.right x : ℍ[ℝ]) * p) = _
      rw [(h x hx).2.2.2]
      simp
    · show ∑ l, A.matrix x i l • (∑ q, G.toFun x l q • S.minus.form k q x +
        (S.minus.turn k x).toLinearEquiv.conj
          (-(LinearMap.mul ℝ ℍ[ℝ] (rightPart (stretchForm G l x))))) = S.minus.form k i x
      simp only [hG hx, (h x hx).1, (h x hx).2.1]
      simp [Matrix.one_apply]

/-- Stretching and turning two structures for one metric does not change their isomorphisms. -/
theorem isIso_stretch_regauge_iff {S' : SpincBundle T'} {G' : T'.Stretch}
    (hT : T'.frame = T.frame) (hG : G'.toFun = G.toFun) {g : M → ℂ} :
    ((S'.stretch G').regauge A).IsIso ((S.stretch G).regauge A) (.ofSet D hD) g ↔
      S'.IsIso S (.ofSet D hD) g := by
  have h0 {T T' : MetricFrame I M 4} (h : T'.frame = T.frame) :
      T'.IsIdentification T (.ofSet D hD) :=
    (MetricFrame.isIdentification_iff_of_eqOn fun _ _ => rfl).2 fun _ _ _ => by rw [h]
  have hR {T : MetricFrame I M 4} (S : SpincBundle T) (G : T.Stretch) (φ : M → ℍ[ℝ]) (x : M) :
      ((S.stretch G).regauge A).plus.IsSmoothAt φ x ↔
        S.plus.IsSmoothAt (fun y => star (A.left y : ℍ[ℝ]) * φ y) x := Iff.rfl
  have hφ (φ : M → ℍ[ℝ]) (y : M) : star (A.left y : ℍ[ℝ]) * phase (g y) (φ y) =
      phase (g y) (star (A.left y : ℍ[ℝ]) * φ y) := (mul_assoc _ _ _).symm
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨h0 hT, h1, fun φ x hx => ?_⟩
    have h3 := h2 (fun y => A.left y * φ y) x hx
    have h4 (p : ℍ[ℝ]) (y : M) : star (A.left y : ℍ[ℝ]) * (A.left y * p) = p := by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem (A.left y).2, one_mul]
    have h5 : (fun y => star (A.left y : ℍ[ℝ]) * phase (g y) (A.left y * φ y)) =
        fun y => phase (g y) (φ y) := funext fun y => by rw [hφ fun y => A.left y * φ y, h4]
    have h6 : (fun y => star (A.left y : ℍ[ℝ]) * (A.left y * φ y)) = φ := funext fun y => h4 _ y
    have h7 := ((hR S' G' _ x).symm.trans h3).trans (hR S G _ x)
    rw [h6] at h7
    exact (Eq.to_iff (congrArg (fun f => S'.plus.IsSmoothAt f x) h5)).symm.trans h7
  · rintro ⟨-, h1, h2⟩
    refine ⟨h0 (funext₂ fun i x => ?_), h1, fun φ x hx => ?_⟩
    · show ∑ l, A.matrix x i l • ∑ q, G'.toFun x l q • T'.frame q x = _
      rw [hG, hT]
      rfl
    · refine (hR S' G' _ x).trans (Iff.trans ?_ (hR S G φ x).symm)
      have h3 := h2 (fun y => star (A.left y : ℍ[ℝ]) * φ y) x hx
      exact (Eq.to_iff (congrArg (fun f => S'.plus.IsSmoothAt f x) (funext (hφ φ)))).trans h3

end FurtherProofs.MonopoleKnot
