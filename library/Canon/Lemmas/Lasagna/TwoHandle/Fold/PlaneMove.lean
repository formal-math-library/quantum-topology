/-
Moves of the plane of the first coordinate and the flat discs of a handle chart.
-/
import Canon.Lemmas.Lasagna.TwoHandle.HandleChart
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Moves of the first coordinate

Orientation preserving bijections of the plane which fix the points outside the open unit disc
carry the flat discs of a handle chart, with their positive bases and their normals, to the flat
discs.  So moving the cocores keeps standard fillings standard.  Such bijections move a point of
the disc along a segment to any other.

## Main results

* `Lasagna.HandleChart.coreCarrier_eq_moved`, `coreFrames_eq_moved`, `coreNormal_eq_moved`: the
  flat discs after a move.
* `Lasagna.HandleChart.isStandard_shift_iff`: standard fillings of a chart with moved cocores.
* `Lasagna.exists_planeMove`: moves along a segment.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The area of the parallelogram of two images under a linear map of the plane. -/
theorem area_apply_eq_det_mul (D : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    (D u).re * (D v).im - (D u).im * (D v).re =
      D.det * (u.re * v.im - u.im * v.re) := by
  have hdet : D.det =
      (D 1).re * (D Complex.I).im - (D Complex.I).re * (D 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
  have hD : ∀ x : ℂ, D x = x.re • D 1 + x.im • D Complex.I := fun x => by
    conv_lhs => rw [← Complex.re_add_im x]
    rw [map_add, show (x.re : ℂ) = x.re • (1 : ℂ) by simp,
      show (x.im : ℂ) * Complex.I = x.im • Complex.I by simp, map_smul, map_smul]
  rw [hdet, hD u, hD v]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A diffeomorphism of the plane which fixes the points outside the unit disc preserves
orientation. -/
theorem det_fderiv_pos_of_fixed (A : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ w, 1 ≤ ‖w‖ → A w = w)
    (w : ℂ) : 0 < (fderiv ℝ A w).det := by
  have hA' : ContDiff ℝ ∞ A := contMDiff_iff_contDiff.1 A.contMDiff
  have hA'' : ContDiff ℝ ∞ A.symm := contMDiff_iff_contDiff.1 A.symm.contMDiff
  have hne : ∀ x, (fderiv ℝ A x).det ≠ 0 := fun x h0 => by
    have h := fderiv_comp x (hA''.differentiable (by simp) (A x)) (hA'.differentiable (by simp) x)
    rw [show A.symm ∘ A = id from funext A.symm_apply_apply, fderiv_id] at h
    have h2 := congrArg ContinuousLinearMap.det h
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h2
    rw [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at h2
    exact one_ne_zero ((LinearMap.det_id (M := ℂ) (A := ℝ)).symm.trans h2)
  have hc : Continuous fun x => (fderiv ℝ A x).det :=
    ContinuousLinearMap.continuous_det.comp (hA'.continuous_fderiv (by simp))
  by_contra hle
  have h1 : (fderiv ℝ A (3 : ℂ)).det = 1 := by
    have he : ⇑A =ᶠ[𝓝 (3 : ℂ)] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 : ℝ) < ‖(3 : ℂ)‖ by simp)) fun x hx => hA x (le_of_lt hx)
    rw [he.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  obtain ⟨x, hx⟩ := intermediate_value_univ w 3 hc ⟨not_lt.1 hle, by rw [h1]; exact zero_le_one⟩
  exact hne x hx

/-- **Moves along a segment.**  A family of diffeomorphisms of the plane supported in the open
unit disc which at the time `s` moves a point `c s` of the segment to `b` by a translation near
it, with `c 0 = b` and `c 1 = a`. -/
theorem exists_planeMove {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ (B : ℝ → ℂ → ℂ) (c : ℝ → ℂ), Manifold.IsSupportedFamily (ball (0 : ℂ) 1) B ∧
      c 0 = b ∧ c 1 = a ∧ ∀ s, c s ∈ segment ℝ a b ∧ ∀ᶠ w in 𝓝 (c s), B s w = w + (b - c s) := by
  have hseg : segment ℝ a b ⊆ ball (0 : ℂ) 1 :=
    (convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 ha) (mem_ball_zero_iff.2 hb)
  let f : ℝ → ℂ → ℂ := fun s y => y + s • (b - a)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ segment ℝ a b := fun s hs => by
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  obtain ⟨Θ, τ, hΘ, -, -, hτ0, hτ1, hτI, hag⟩ := Manifold.exists_supportedFamily_extending
    (isCompact_singleton (x := a)) isOpen_univ (subset_univ _) (f := f)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn (fun y _ => by simp [f])
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)) isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ => subsingleton_singleton.injOn _)
    (fun s _ y _ => by simp [f, fderiv_add_const, bijective_id])
    (fun s hs y hy => Or.inl (by rw [mem_singleton_iff.1 hy]; exact hseg (hmem s hs)))
  rw [nhdsSet_singleton] at hag
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, hCb, hCid⟩ := hΘ.2.2.2
  obtain ⟨C', hC', hCb', hCid'⟩ := hΘ'.2.2.2
  refine ⟨fun s w => Θ 1 (Θ' (1 - s) w), fun s => a + τ (1 - s) • (b - a),
    ⟨?_, fun w => ?_, ⟨fun s w => Θ (1 - s) (Θ' 1 w), ?_, fun s w => ?_⟩,
      C ∪ C', hC.union hC', union_subset hCb hCb', fun s w hw => ?_⟩, ?_, ?_,
    fun s => ⟨hmem _ (hτI _), ?_⟩⟩
  · exact (hΘ.contDiff 1).comp
      (hΘ'.1.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  · simp only [sub_zero, (hinv 1 w).2]
  · exact hΘ.1.comp ((contDiff_const.sub contDiff_fst).prodMk
      ((hΘ'.contDiff 1).comp contDiff_snd))
  · exact ⟨by simp only [(hinv 1 _).1, (hinv (1 - s) w).2],
      by simp only [(hinv (1 - s) _).1, (hinv 1 w).2]⟩
  · simp only [hCid' _ _ fun h => hw (Or.inr h), hCid _ _ fun h => hw (Or.inl h)]
  · simp [hτ1]
  · simp [hτ0]
  · have ht : Tendsto (fun w : ℂ => w - τ (1 - s) • (b - a)) (𝓝 (a + τ (1 - s) • (b - a)))
        (𝓝 a) := by
      have h := (continuous_sub_right (τ (1 - s) • (b - a))).tendsto (a + τ (1 - s) • (b - a))
      simpa using h
    filter_upwards [ht.eventually hag] with w hw
    have h1 : Θ (1 - s) (w - τ (1 - s) • (b - a)) = w := by
      rw [hw (1 - s)]
      exact sub_add_cancel _ _
    have h2 : Θ' (1 - s) w = w - τ (1 - s) • (b - a) := by
      conv_lhs => rw [← h1]
      exact (hinv _ _).1
    rw [h2, hw 1]
    simp only [f, hτ1, one_smul]
    abel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T) {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}
  {B : Fin m → ℂ → ℂ}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A bijection which fixes the points outside the open unit disc keeps the larger closed discs. -/
theorem norm_le_iff_of_fixed {A : ℂ → ℂ} (hA : Bijective A) (hfix : ∀ w, 1 ≤ ‖w‖ → A w = w)
    {R : ℝ} (hR : 1 ≤ R) (w : ℂ) : ‖A w‖ ≤ R ↔ ‖w‖ ≤ R := by
  rcases lt_or_ge ‖w‖ 1 with h | h
  · refine iff_of_true (le_trans (le_of_lt ?_) hR) (h.le.trans hR)
    by_contra h'
    have e : A w = w := hA.1 (hfix _ (not_lt.1 h'))
    rw [e] at h'
    exact h' h
  · rw [hfix w h]

/-- The flat discs after a move of the first coordinates. -/
theorem coreCarrier_eq_moved (hr : r ≤ 1) (hB : ∀ i, Bijective (B i))
    (hfix : ∀ i w, 1 ≤ ‖w‖ → B i w = w) :
    {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧ x = H a.1 (B a.1 w, a.point)} =
      H.coreCarrier k r := by
  ext x
  constructor
  · rintro ⟨a, w, hw, rfl⟩
    exact ⟨a, _, (norm_le_iff_of_fixed (hB a.1) (hfix a.1) (by linarith) w).2 hw, rfl⟩
  · rintro ⟨a, w, hw, rfl⟩
    obtain ⟨w', rfl⟩ := (hB a.1).2 w
    exact ⟨a, w', (norm_le_iff_of_fixed (hB a.1) (hfix a.1) (by linarith) w').1 hw, rfl⟩

/-- The normals of the flat discs after a move of the first coordinates. -/
theorem coreNormal_eq_moved (hr : r ≤ 1) (hB : ∀ i, Bijective (B i))
    (hfix : ∀ i w, 1 ≤ ‖w‖ → B i w = w) :
    {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧
      x = H.push a.1 (B a.1 w, a.point) (0, Complex.I)} = H.coreNormal k r := by
  ext x
  constructor
  · rintro ⟨a, w, hw, rfl⟩
    exact ⟨a, _, (norm_le_iff_of_fixed (hB a.1) (hfix a.1) (by linarith) w).2 hw, rfl⟩
  · rintro ⟨a, w, hw, rfl⟩
    obtain ⟨w', rfl⟩ := (hB a.1).2 w
    exact ⟨a, w', (norm_le_iff_of_fixed (hB a.1) (hfix a.1) (by linarith) w').1 hw, rfl⟩

/-- The positive bases of the flat discs after an orientation preserving move of the first
coordinates. -/
theorem coreFrames_eq_moved (hr : r ≤ 1) (hB : ∀ i, Bijective (B i))
    (hfix : ∀ i w, 1 ≤ ‖w‖ → B i w = w) (hdet : ∀ i w, 0 < (fderiv ℝ (B i) w).det) :
    {p | ∃ (a : Strand k) (w u v : ℂ), ‖w‖ ≤ 2 - r ∧
      a.direction * (u.re * v.im - u.im * v.re) < 0 ∧
      p = (H.push a.1 (B a.1 w, a.point) (fderiv ℝ (B a.1) w u, 0),
        H.push a.1 (B a.1 w, a.point) (fderiv ℝ (B a.1) w v, 0))} = H.coreFrames k r := by
  ext p
  constructor
  · rintro ⟨a, w, u, v, hw, hd, rfl⟩
    refine ⟨a, _, _, _, (norm_le_iff_of_fixed (hB a.1) (hfix a.1) (by linarith) w).2 hw, ?_, rfl⟩
    rw [area_apply_eq_det_mul, mul_left_comm]
    exact mul_neg_of_pos_of_neg (hdet a.1 w) hd
  · rintro ⟨a, w, u, v, hw, hd, rfl⟩
    obtain ⟨w', rfl⟩ := (hB a.1).2 w
    have hbij : Surjective (fderiv ℝ (B a.1) w') :=
      LinearMap.range_eq_top.1 ((LinearMap.isUnit_iff_range_eq_top _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet a.1 w').ne')))
    obtain ⟨u', rfl⟩ := hbij u
    obtain ⟨v', rfl⟩ := hbij v
    refine ⟨a, w', u', v', (norm_le_iff_of_fixed (hB a.1) (hfix a.1) (by linarith) w').1 hw, ?_,
      rfl⟩
    rw [area_apply_eq_det_mul, mul_left_comm] at hd
    exact ((mul_neg_iff.1 hd).resolve_right fun h => absurd (hdet a.1 w') h.1.not_gt).2

/-- The tangent vectors carried by a chart with moved cocores. -/
theorem push_shift (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w) (i : Fin m) (w z : ℂ)
    (hmem : ((A i w, z) : ℂ × ℂ) ∈ handleDomain) (u v : ℂ) :
    (H.shift A hA).push i (w, z) (u, v) = H.push i (A i w, z) (fderiv ℝ (A i) w u, v) := by
  have hA' : ContDiff ℝ ∞ (A i) := contMDiff_iff_contDiff.1 (A i).contMDiff
  let P : ℂ × ℂ → ℂ × ℂ := fun q => (A i q.1, q.2)
  have hP : HasFDerivAt P ((fderiv ℝ (A i) w).prodMap (ContinuousLinearMap.id ℝ ℂ)) (w, z) :=
    HasFDerivAt.prodMap (p := (w, z)) ((hA'.differentiable (by simp) w).hasFDerivAt)
      (hasFDerivAt_id z)
  show (⟨H i (P (w, z)), mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ P) (w, z) (u, v)⟩ :
      TangentBundle (𝓡∂ 4) W) =
    ⟨H i (A i w, z), mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (A i w, z) (fderiv ℝ (A i) w u, v)⟩
  rw [mfderiv_comp (w, z) ((H.isLocalDiffeomorphAt' i (P (w, z)) hmem).mdifferentiableAt (by simp))
    hP.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hP.fderiv]
  rfl

variable [T2Space W]

/-- **Standard fillings do not see the position of the cocores.** -/
theorem isStandard_shift_iff (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w) {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    {D : Diagram Ls (cable T k)} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} :
    (H.shift A hA).IsStandard r D F ↔ H.IsStandard r D F := by
  refine and_congr_right fun hr => ?_
  have hmem : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r →
      ((A a.1 w, a.point) : ℂ × ℂ) ∈ handleDomain := fun a w hw =>
    ⟨mem_ball_zero_iff.2 (((norm_le_iff_of_fixed (A a.1).bijective (hA a.1)
      (by linarith [hr.2]) w).2 hw).trans_lt (by linarith [hr.1])),
      mem_ball_zero_iff.2 a.norm_point_lt⟩
  have hc : (H.shift A hA).coreCarrier k r = H.coreCarrier k r :=
    H.coreCarrier_eq_moved hr.2.le (fun i => (A i).bijective) hA
  have hn : (H.shift A hA).coreNormal k r = H.coreNormal k r := by
    rw [← H.coreNormal_eq_moved (B := fun i => A i) hr.2.le (fun i => (A i).bijective) hA]
    ext x
    refine exists_congr fun a => exists_congr fun w => and_congr_right fun hw => ?_
    rw [push_shift H A hA _ _ _ (hmem a w hw), map_zero]
  have hf : (H.shift A hA).coreFrames k r = H.coreFrames k r := by
    rw [← H.coreFrames_eq_moved (B := fun i => A i) hr.2.le (fun i => (A i).bijective) hA
      fun i w => det_fderiv_pos_of_fixed (A i) (hA i) w]
    ext p
    refine exists_congr fun a => exists_congr fun w => exists_congr fun u => exists_congr fun v =>
      and_congr_right fun hw => and_congr_right fun _ => ?_
    rw [push_shift H A hA _ _ _ (hmem a w hw), push_shift H A hA _ _ _ (hmem a w hw)]
  rw [hc, hn, hf]

end HandleChart

end Lasagna

end
