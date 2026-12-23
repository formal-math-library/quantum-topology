/-
Positive quadratic coordinates of a function on a surface bordism and oriented Morse charts.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten
import Canon.Published2.Morse.OrientedChart

/-!
# Positive quadratic coordinates

The proofs use positively oriented coordinates `(x, y)` near a point of a surface bordism in which a
function is its value at the point plus or minus `x²` and plus or minus `y²`.  They exist exactly
when the point has an official oriented Morse chart.

## Main result

* `Published2.Links.Morse.hasQuadraticCoords_iff`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Morse

/-- A linear identification of the two models of the plane, as a diffeomorphism. -/
private def planeDiffeomorph (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ where
  toEquiv := L.toEquiv
  contMDiff_toFun := contMDiffOn_univ.1
    (Canon.contMDiffOn_to_plane_iff.2 L.contDiff.contMDiff.contMDiffOn)
  contMDiff_invFun := contMDiffOn_univ.1
    (Canon.contMDiffOn_plane_iff.2 L.symm.contDiff.contMDiff.contMDiffOn)

/-- The two coordinates of the plane. -/
private def coordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

/-- The orientation of the plane in the proofs. -/
private abbrev planeOrientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  Manifold.Orientation.ofOther Canon.TQFT.planeOrientation

/-- The coordinates of the plane, in a given order, become positive after a change of sign. -/
private theorem exists_positive (s : Bool) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ,
      (Manifold.Orientation.euclidean 2).Preserves planeOrientation L ∧
      ∀ v, (L v).1 ^ 2 = v (if s then 1 else 0) ^ 2 ∧ (L v).2 ^ 2 = v (if s then 0 else 1) ^ 2 := by
  set A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    if s then coordinates.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) else coordinates with hA
  have hv (v) : (A v).1 ^ 2 = v (if s then 1 else 0) ^ 2 ∧
      (A v).2 ^ 2 = v (if s then 0 else 1) ^ 2 := by
    cases s <;> exact ⟨rfl, rfl⟩
  rcases (Manifold.Orientation.euclidean 2).preserves_or_neg_of_diffeomorph planeOrientation
    (planeDiffeomorph A) with h | h
  · exact ⟨A, h, hv⟩
  · have hr : (Manifold.Orientation.euclidean 2).Preserves (-Manifold.Orientation.euclidean 2)
        Canon.Cone.reflectPlane :=
      (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2
        (Canon.Cone.det_reflectPlane.trans_lt (by norm_num))
    have hs (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
        Canon.Cone.reflectPlane v i ^ 2 = v i ^ 2 := by
      fin_cases i
      · rfl
      · exact neg_sq (v 1)
    refine ⟨Canon.Cone.reflectPlane.trans A, ?_, fun v => ?_⟩
    · have h' : (-Manifold.Orientation.euclidean 2).Preserves planeOrientation
          (planeDiffeomorph A) := Manifold.Orientation.neg_preserves_iff.2 h
      exact fun v => (h' _).comp (hr v) ((planeDiffeomorph A).mdifferentiable (by simp) _)
        (Canon.Cone.reflectPlane.toDiffeomorph.contMDiff.mdifferentiable (by simp) v)
    · exact ⟨(hv _).1.trans (hs v _), (hv _).2.trans (hs v _)⟩

/-- The coordinates of the plane in an order for which the quadratic form `σ x² + τ y²` is in the
official normal form. -/
private theorem exists_normalForm {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ k ≤ 2, ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ,
      (Manifold.Orientation.euclidean 2).Preserves planeOrientation L ∧
      ∀ v, σ * (L v).1 ^ 2 + τ * (L v).2 ^ 2 =
        ∑ i : Fin 2, if (i : ℕ) < k then -v i ^ 2 else v i ^ 2 := by
  obtain ⟨L, hL, h⟩ := exists_positive false
  obtain ⟨L', hL', h'⟩ := exists_positive true
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · exact ⟨0, by simp, L, hL, fun v => by simp [Fin.sum_univ_two, h]⟩
  · exact ⟨1, by simp, L', hL', fun v => by simp [Fin.sum_univ_two, h']; ring⟩
  · exact ⟨1, by simp, L, hL, fun v => by simp [Fin.sum_univ_two, h]⟩
  · exact ⟨2, le_rfl, L, hL, fun v => by simp [Fin.sum_univ_two, h]⟩

variable {X Y : Canon.ClosedOrientedManifold 1} (W : Canon.Bordism X Y) (f : W.carrier → ℝ)
  (z : W.carrier)

/-- **Positive quadratic coordinates.**  A function on a surface bordism is, in positively oriented
coordinates at a point, its value there plus a signed sum of two squares exactly when the point has
an official oriented Morse chart. -/
theorem hasQuadraticCoords_iff :
    Canon.Bordism.HasQuadraticCoords W f z ↔
      ∃ (k : ℕ) (φ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin 2))),
        Published2.Morse.IsOrientedMorseChart (Manifold.Orientation.ofOther W.orientation)
          f z k φ := by
  constructor
  · rintro ⟨r, ψ, σ, τ, hr, hσ, hτ, h0, -, hd, ho, hf⟩
    obtain ⟨k, hk, L, hL, hLv⟩ := exists_normalForm hσ hτ
    obtain ⟨Φ, hΦ0, hΦ⟩ := hd ⟨0, Metric.mem_ball_self hr⟩
    let Q := Φ.toOpenPartialHomeomorph.restrOpen (Metric.ball 0 r) Metric.isOpen_ball
    have hQ : ∀ q ∈ Q.source, Q q = ψ q := fun q hq => (hΦ hq.1).symm
    have h0' : (0 : ℝ × ℝ) ∈ Q.source := ⟨hΦ0, Metric.mem_ball_self hr⟩
    have hz : Q 0 = z := (hQ 0 h0').trans h0
    have hQL {x : W.carrier} (hx : x ∈ Q.target) : ψ (L (L.symm (Q.symm x))) = x := by
      rw [L.apply_symm_apply, ← hQ _ (Q.map_target hx), Q.right_inv hx]
    have hdL := (planeDiffeomorph L).mdifferentiable (by simp)
    have hc : ContMDiffOn (Canon.collarModel 1) (𝓡 2) ∞
        (Q.symm.transHomeomorph L.symm.toHomeomorph) Q.target :=
      (planeDiffeomorph L).symm.contMDiff.comp_contMDiffOn
        (Φ.contMDiffOn_invFun.mono fun x hx => hx.1)
    refine ⟨k, Q.symm.transHomeomorph L.symm.toHomeomorph, ⟨⟨⟨hc, ?_, ?_, ?_⟩, hk, fun x hx => ?_⟩,
      fun x hx => ?_⟩⟩
    · exact Φ.contMDiffOn_toFun.comp (planeDiffeomorph L).contMDiff.contMDiffOn fun v hv => hv.1
    · exact hz ▸ Q.map_source h0'
    · show L.symm (Q.symm z) = 0
      rw [← hz, Q.left_inv h0', map_zero]
    · have h := hf (Q.symm x) (Q.map_target hx).2
      rw [← hQ _ (Q.map_target hx), Q.right_inv hx, add_assoc] at h
      refine h.trans (congrArg (f z + ·) ?_)
      have h' := hLv (L.symm (Q.symm x))
      rw [L.apply_symm_apply] at h'
      exact h'
    · have hx' := Q.map_target hx
      obtain ⟨v, hv, rfl⟩ : ∃ v, L v ∈ Q.source ∧ ψ (L v) = x :=
        ⟨L.symm (Q.symm x), by rwa [L.apply_symm_apply], hQL hx⟩
      have hψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ψ (L v) :=
        (hd ⟨L v, hv.2⟩).mdifferentiableAt (by simp)
      have hj : (Manifold.Orientation.euclidean 2).PreservesAt
          (Manifold.Orientation.ofOther W.orientation) (ψ ∘ L) v :=
        ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (ho (L v) hv.2)).comp (hL v) hψ
          (hdL v)
      refine Manifold.Orientation.PreservesAt.of_comp_right (j := ψ ∘ L) (w := v) hj
        (((Manifold.Orientation.euclidean 2).preservesAt_id v).congr_of_eventuallyEq ?_)
        ((hc.contMDiffAt (Q.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
        (hψ.comp v (hdL v))
      filter_upwards [L.continuous.continuousAt.eventually (Q.open_source.mem_nhds hv)] with w hw
      show w = L.symm (Q.symm (ψ (L w)))
      rw [← hQ _ hw, Q.left_inv hw, L.symm_apply_apply]
  · rintro ⟨k, φ, h⟩
    obtain ⟨L, hL, hLv⟩ := exists_positive false
    have h0 : L.symm 0 ∈ φ.target := by
      rw [map_zero, ← h.apply_eq_zero]
      exact φ.map_source h.mem_source
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (φ.open_target.preimage L.symm.continuous) 0 h0
    let ψ : ℝ × ℝ → W.carrier := φ.symm ∘ L.symm
    have hd : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r,
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞ ψ q := fun q hq =>
      ((planeDiffeomorph L).symm.isLocalDiffeomorph q).comp _ _
        (Manifold.isLocalDiffeomorphAt_of_contMDiffOn h.contMDiffOn_symm h.contMDiffOn (hball hq))
    refine ⟨r, ψ, if 0 < k then -1 else 1, if 1 < k then -1 else 1, hr, ?_, ?_, ?_, ?_,
      fun q => hd q q.2, fun q hq => ?_, fun q hq => ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
    · show φ.symm (L.symm 0) = z
      rw [map_zero, ← h.apply_eq_zero, φ.left_inv h.mem_source]
    · exact fun q hq q' hq' e => L.symm.injective (φ.symm.injOn (hball hq) (hball hq') e)
    · have hx := φ.map_target (hball hq)
      have hq' : (L ∘ φ) (ψ q) = q :=
        (congrArg L (φ.right_inv (hball hq))).trans (L.apply_symm_apply q)
      have hφ : MDifferentiableAt (Canon.collarModel 1) (𝓡 2) φ (ψ q) :=
        (h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have hdL := (planeDiffeomorph L).mdifferentiable (by simp) (φ (ψ q))
      have hψ := (hd q hq).mdifferentiableAt (by simp)
      rw [← hq'] at hψ
      have key := Manifold.Orientation.PreservesAt.of_comp_right (j := L ∘ φ) (ψ := ψ) (w := ψ q)
        ((hL _).comp (h.preservesAt _ hx) hdL hφ)
        (((Manifold.Orientation.ofOther W.orientation).preservesAt_id _).congr_of_eventuallyEq ?_)
        hψ (hdL.comp _ hφ)
      · rw [hq'] at key
        exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 key
      · filter_upwards [φ.open_source.mem_nhds hx] with y hy
        show y = φ.symm (L.symm (L (φ y)))
        rw [L.symm_apply_apply, φ.left_inv hy]
    · have hv := h.apply_eq (ψ q) (φ.map_target (hball hq))
      have hq' : φ (ψ q) = L.symm q := φ.right_inv (hball hq)
      have hs := hLv (L.symm q)
      rw [L.apply_symm_apply] at hs
      rw [hv, hq', hs.1, hs.2, Fin.sum_univ_two, ← add_assoc]
      simp only [Fin.val_zero, Fin.val_one, Bool.false_eq_true, if_false]
      split_ifs <;> ring

end Published2.Links.Morse

end
