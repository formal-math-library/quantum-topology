/-
Frames of two subsets changed so that they agree up to rotations at the common points.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Frames at the common points

Two subsets with frames and finitely many common points form a framed pair when their tangent
spaces at these points differ by rotations: there the frames are changed by real matrices of
positive determinant, and cut-off functions extend these to fields of invertible real matrices.

## Main results

* `SeidelSmith.exists_smoothMatrices`: invertible real matrices with given values at finitely many
  points.
* `SeidelSmith.IsTangentFrame.comp_realMap`: frames changed by real matrices.
* `SeidelSmith.exists_framedTori_of_isTangentFrame`: the framed pair.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Function
open SeidelSmith.StripIndex (IsEndBasis)
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace SeidelSmith

variable {d : ℕ}

/-- The complex linear map of a real matrix. -/
def realMap (A : Matrix (Fin d) (Fin d) ℝ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  (Matrix.toLin' (A.map fun r : ℝ => (r : ℂ))).toContinuousLinearMap

/-- The map of a product. -/
theorem realMap_mul (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℂ) :
    realMap (A * B) v = realMap A (realMap B v) := by
  show (A * B).map Complex.ofRealHom *ᵥ v =
    A.map Complex.ofRealHom *ᵥ (B.map Complex.ofRealHom *ᵥ v)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

/-- The map of the identity. -/
theorem realMap_one (v : Fin d → ℂ) : realMap 1 v = v := by
  show (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofRealHom *ᵥ v = v
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

/-- A real matrix carries real vectors to real vectors. -/
theorem realMap_mem (A : Matrix (Fin d) (Fin d) ℝ) {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    realMap A v ∈ realVectors d := fun k => by
  show (∑ j, (A k j : ℂ) * v j).im = 0
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Complex.im_ofReal_mul, hv j, mul_zero]

/-- An invertible real matrix carries the real vectors onto themselves. -/
theorem image_realMap {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    realMap A '' realVectors d = realVectors d :=
  Subset.antisymm (image_subset_iff.2 fun _ hv => realMap_mem A hv) fun v hv =>
    ⟨realMap A⁻¹ v, realMap_mem _ hv, by
      rw [← realMap_mul, Matrix.mul_nonsing_inv _ hA.isUnit, realMap_one]⟩

/-- The map of an invertible real matrix is bijective. -/
theorem bijective_realMap {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    Bijective (realMap A) :=
  bijective_iff_has_inverse.2 ⟨realMap A⁻¹,
    fun v => by rw [← realMap_mul, Matrix.nonsing_inv_mul _ hA.isUnit, realMap_one],
    fun v => by rw [← realMap_mul, Matrix.mul_nonsing_inv _ hA.isUnit, realMap_one]⟩

/-- An invertible complex linear map that preserves the real vectors is that of a real matrix. -/
theorem exists_realMap {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hW : IsUnit W)
    (hc : Commute W (Gauge.mulI d)) (hr : ∀ v ∈ realVectors d, W v ∈ realVectors d) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.det ≠ 0 ∧ ∀ v, realMap A v = W v := by
  have hA : ((toMatrixC W).map Complex.re).map Complex.ofRealHom = toMatrixC W := by
    ext i j
    refine Complex.ext rfl ?_
    refine (Complex.ofReal_im _).trans (hr _ (fun k => ?_) i).symm
    by_cases h : k = j
    · subst h
      simp
    · simp [h]
  refine ⟨(toMatrixC W).map Complex.re, fun h => det_toMatrixC_ne_zero hc hW ?_, fun v => ?_⟩
  · rw [← hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  · show ofMatrix (((toMatrixC W).map Complex.re).map Complex.ofRealHom) v = W v
    rw [hA, ofMatrix_toMatrixC hc]

/-- Half turns of some components make the determinant of an invertible real matrix positive. -/
theorem exists_halfTurns (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    ∃ (n : Fin d → ℤ) (B : Matrix (Fin d) (Fin d) ℝ), 0 < B.det ∧
      ∀ v, realMap B v = realMap A (TR.endRotation (fun k => n k * Real.pi) 1 v) := by
  rcases hA.lt_or_gt with h | h
  · let k₀ : Fin d := ⟨0, hd⟩
    refine ⟨Pi.single k₀ 1, A * Matrix.diagonal (update 1 k₀ (-1)), ?_, fun v => ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simpa using h
    · rw [realMap_mul]
      congr 1
      funext k
      show ((Matrix.diagonal (update (1 : Fin d → ℝ) k₀ (-1))).map
        (fun r : ℝ => (r : ℂ)) *ᵥ v) k = _
      rw [Matrix.diagonal_map (by simp), Matrix.mulVec_diagonal, TR.endRotation_apply]
      by_cases hk : k = k₀
      · subst hk
        simp
      · simp [hk]
  · exact ⟨0, A, h, fun v => by congr 1; ext k; simp⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The frames at a common point.** After changes by real matrices of positive determinant the
frames of two subsets with an end basis differ by a rotation. -/
theorem exists_matrices_of_isEndBasis (hd : 0 < d) {Tα Tβ : Set X} {x : X}
    {a b : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (ha : Bijective a) (hb : Bijective b)
    (hai : a '' realVectors d = tangentVectors Tα x)
    (hbi : b '' realVectors d = tangentVectors Tβ x)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ} (hB : IsEndBasis Tα Tβ x B θ) :
    ∃ (φ : Fin d → ℝ) (P Q : Matrix (Fin d) (Fin d) ℝ), IsGeneric φ ∧ 0 < P.det ∧ 0 < Q.det ∧
      ∀ v, a (realMap P v) = b (realMap Q (TR.endRotation φ 1 v)) := by
  have key : ∀ {c : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {T : Set X}, Bijective c → c '' realVectors d = tangentVectors T x → IsUnit W →
      Commute W (Gauge.mulI d) →
      (∀ v ∈ realVectors d, W v ∈ tangentVectors T x) →
      ∃ A : Matrix (Fin d) (Fin d) ℝ, A.det ≠ 0 ∧ ∀ v, c (realMap A v) = W v := by
    intro c W T hc hci hW hWI hWr
    have hu : IsUnit (c.restrictScalars ℝ) := ContinuousLinearMap.isUnit_iff_bijective.2 hc
    have hcI : Commute (c.restrictScalars ℝ) (Gauge.mulI d) :=
      ContinuousLinearMap.ext fun v => map_smul c Complex.I v
    have hinv : ∀ v, c ((Ring.inverse (c.restrictScalars ℝ)) v) = v := fun v =>
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
    obtain ⟨A, hA, hAv⟩ := exists_realMap (hu.ringInverse.mul hW)
      ((commute_inverse hcI hu).mul_left hWI) fun v hv => by
        obtain ⟨w, hw, hwv⟩ := hci.symm ▸ hWr v hv
        have : (Ring.inverse (c.restrictScalars ℝ) * W) v = w := hc.1 ((hinv _).trans hwv.symm)
        rwa [this]
    exact ⟨A, hA, fun v => by rw [hAv]; exact hinv _⟩
  obtain ⟨P, hP, hPv⟩ := key ha hai (hB.isUnit.mul (isUnit_endRotation θ 1))
    (hB.commute.mul_left (commute_endRotation θ 1)) hB.fst
  obtain ⟨Q, hQ, hQv⟩ := key hb hbi hB.isUnit hB.commute hB.snd
  obtain ⟨n, P', hP', hPv'⟩ := exists_halfTurns hd hP
  obtain ⟨m, Q', hQ', hQv'⟩ := exists_halfTurns hd hQ
  refine ⟨fun k => θ k + (n k - m k : ℤ) * Real.pi, P', Q', fun k j h => ?_, hP', hQ', fun v => ?_⟩
  · refine hB.isGeneric k (j - (n k - m k)) ?_
    push_cast at h ⊢
    linear_combination h
  · rw [hPv', hPv, hQv', hQv]
    show B (TR.endRotation θ 1 (TR.endRotation _ 1 v)) = B _
    refine congrArg B (funext fun k => ?_)
    simp only [TR.endRotation_apply]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Matrices with given values at finitely many points.** There is a smooth field of invertible
real matrices with given values of positive determinant at finitely many points. -/
theorem exists_smoothMatrices [T2Space X] {n : Type*} [Fintype n] [DecidableEq n] {P : Set X}
    (hP : P.Finite) (A : X → Matrix n n ℝ) (hA : ∀ x ∈ P, 0 < (A x).det) :
    ∃ M : X → Matrix n n ℝ, (∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ fun x => M x i j) ∧
      (∀ x, (M x).det ≠ 0) ∧ ∀ x ∈ P, M x = A x := by
  classical
  suffices h : ∀ s : Finset X, ↑s ⊆ P → ∃ M : X → Matrix n n ℝ,
      (∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ fun x => M x i j) ∧
      (∀ x, (M x).det ≠ 0) ∧ ∀ x ∈ P, M x = if x ∈ s then A x else 1 by
    obtain ⟨M, hs, hd, hM⟩ := h hP.toFinset (by simp)
    exact ⟨M, hs, hd, fun x hx => (hM x hx).trans (if_pos (hP.mem_toFinset.2 hx))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 1, fun _ _ => contMDiff_const, fun _ => by simp,
      fun _ _ => by simp⟩
  | insert x s hx ih =>
    intro hs
    obtain ⟨M, hMs, hMd, hM⟩ := ih fun y hy => hs (Finset.mem_insert_of_mem hy)
    have hxP : x ∈ P := hs (Finset.mem_insert_self x s)
    obtain ⟨γ, hγ, h0, h1, hd⟩ := exists_smoothPath_of_det_pos (hA x hxP)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Fin d → ℂ)) x).mem_iff.1
      ((hP.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    refine ⟨fun y => γ (f y) * M y, fun i j => ?_,
      fun y => by rw [Matrix.det_mul]; exact mul_ne_zero (hd _) (hMd y), fun y hy => ?_⟩
    · simp only [Matrix.mul_apply]
      exact contMDiff_finsetSum fun k _ =>
        ((hγ i k).contMDiff.comp f.contMDiff).mul (hMs k j)
    · simp only [hM y hy]
      by_cases h : y = x
      · subst h
        simp [h1, hx]
      · have : f y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hf h' ⟨hy, h⟩
        simp [this, h0, Finset.mem_insert, h]

/-- Frames along a subset that are changed by smooth invertible real matrices frame it as well. -/
theorem IsTangentFrame.comp_realMap {T : Set X} {a : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (ha : IsTangentFrame T a) {M : X → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ fun x => M x i j)
    (hdet : ∀ x, (M x).det ≠ 0) : IsTangentFrame T fun x => (a x).comp (realMap (M x)) where
  bijective x hx := (ha.bijective x hx).comp (bijective_realMap (hdet x))
  image x hx := by
    rw [ContinuousLinearMap.coe_comp, image_comp, image_realMap (hdet x), ha.image x hx]
  extendsLocally x hx := by
    obtain ⟨O, hO, hxO, hOs, f, hf, hfa⟩ := ha.extendsLocally x hx
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) x with he
    refine ⟨O, hO, hxO, hOs, fun y => f y * ofMatrix ((M (e.symm y)).map fun r : ℝ => (r : ℂ)),
      hf.mul (contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_), fun z hz => ?_⟩
    · simp only [ofMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine ContDiffOn.sum fun j _ => ContDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.1 ((hM i j).comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm x).mono ?_)))) contDiffOn_const
      exact image_subset_iff.2 fun z hz => e.map_source (hOs hz)
    · show _ = f (e z) * ofMatrix ((M (e.symm (e z))).map fun r : ℝ => (r : ℂ))
      rw [← hfa z hz, e.left_inv (hOs hz.2)]
      rfl

/-- **The framed pair.** Frames along two subsets that differ at the finitely many common points by
rotations, up to changes by real matrices, can be changed to a framing of the pair. -/
theorem exists_framedTori_of_isTangentFrame [T2Space X] {Tα Tβ : Set X}
    {a b : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hd : 0 < d) (ha : IsTangentFrame Tα a)
    (hb : IsTangentFrame Tβ b) (hfin : (Tα ∩ Tβ).Finite)
    (hend : ∀ x ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      IsEndBasis Tα Tβ x B θ) :
    ∃ F : FramedTori (d := d) Tα Tβ, F.ExtendsLocally := by
  have h : ∀ x, ∃ (φ : Fin d → ℝ) (P Q : Matrix (Fin d) (Fin d) ℝ), x ∈ Tα ∩ Tβ → IsGeneric φ ∧
      0 < P.det ∧ 0 < Q.det ∧ ∀ v, a x (realMap P v) = b x (realMap Q (TR.endRotation φ 1 v)) := by
    intro x
    by_cases hx : x ∈ Tα ∩ Tβ
    · obtain ⟨B, θ, hB⟩ := hend x hx
      obtain ⟨φ, P, Q, h⟩ := exists_matrices_of_isEndBasis hd (ha.bijective x hx.1)
        (hb.bijective x hx.2) (ha.image x hx.1) (hb.image x hx.2) hB
      exact ⟨φ, P, Q, fun _ => h⟩
    · exact ⟨0, 1, 1, fun h => absurd h hx⟩
  choose φ P Q hφ using h
  obtain ⟨M, hMs, hMd, hM⟩ := exists_smoothMatrices (d := d) hfin P fun x hx => (hφ x hx).2.1
  obtain ⟨N, hNs, hNd, hN⟩ := exists_smoothMatrices (d := d) hfin Q fun x hx => (hφ x hx).2.2.1
  have ha' := ha.comp_realMap hMs hMd
  have hb' := hb.comp_realMap hNs hNd
  exact ⟨{
    frameα := fun x => (a x).comp (realMap (M x))
    frameβ := fun x => (b x).comp (realMap (N x))
    angle := φ
    bijective_α := ha'.bijective
    bijective_β := hb'.bijective
    image_α := ha'.image
    image_β := hb'.image
    smooth_α := fun _ _ hγ hm v =>
      FarFloer.Signs.contMDiffOn_frame_of_extendsLocallyAlong ha'.extendsLocally hγ hm v
    smooth_β := fun _ _ hγ hm v =>
      FarFloer.Signs.contMDiffOn_frame_of_extendsLocallyAlong hb'.extendsLocally hγ hm v
    isGeneric := fun x hx => (hφ x hx).1
    rotation := fun x hx v => by
      show a x (realMap (M x) v) = b x (realMap (N x) _)
      rw [hM x hx, hN x hx]
      exact (hφ x hx).2.2.2 v }, ha'.extendsLocally, hb'.extendsLocally⟩

end SeidelSmith
