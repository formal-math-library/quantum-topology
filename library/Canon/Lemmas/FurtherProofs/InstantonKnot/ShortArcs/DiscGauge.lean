/-
A gauge over a family of discs in a four-manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Port.Manifold.InjectiveLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ConvexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OneMore
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PositiveComponents
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Basic

/-!
# Gauges over families of discs

A family of discs which is the image of a ball under an embedding lies in the domain of one gauge,
if this gauge is added to the given ones.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isDiscFamily`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Positive

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {T : MetricFrame I M n}
  {j : OpenPartialHomeomorph P M}

/-- A partial diffeomorphism of a connected open set keeps the orientation if it does so at one
point. -/
theorem MetricFrame.isPositive_of_isPreconnected {T' : MetricFrame 𝓘(ℝ, P) P n}
    (hj : ContMDiffOn 𝓘(ℝ, P) I ∞ j j.source) (hj' : ContMDiffOn I 𝓘(ℝ, P) ∞ j.symm j.target)
    (hc : IsPreconnected j.source) {x : P} (hx : x ∈ j.source) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : 0 < B.det)
    (hB' : ∀ i, mfderiv 𝓘(ℝ, P) I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x)) :
    T'.IsPositive T j := by
  refine isPositive_of_connectedComponentIn hj hj' fun y hy => ⟨x, ?_, ?_⟩
  · rw [hc.connectedComponentIn hy]
    exact hx
  set k := T.index (j x)
  set m := T'.index x
  have hk : j x ∈ T.source k := T.mem_source_index _
  have h1 : ContinuousAt (fun y => (T'.pushMatrix T j k m y).det) (j x) :=
    (continuous_id.matrix_det.continuousAt).comp (continuousAt_pi.2 fun i => continuousAt_pi.2
      fun p => (contMDiffOn_pushMatrix hj hj' k m i p).continuousOn.continuousAt
        (((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter (T.isOpen_source k)).mem_nhds
          ⟨⟨j.map_source hx, (congrArg (· ∈ _) (j.left_inv hx)).mpr (T'.mem_source_index x)⟩, hk⟩))
  have h2 : ∀ᶠ y in 𝓝 x, 0 < (T'.pushMatrix T j k m (j y)).det ∧ j y ∈ T.source k :=
    (j.continuousAt hx).eventually ((h1.eventually_const_lt
      (hB.trans_eq (det_pushMatrix hx hk hB').symm)).and ((T.isOpen_source k).mem_nhds hk))
  obtain ⟨s, hs, hso, hxs⟩ := _root_.eventually_nhds_iff.1 h2
  refine ⟨j.restrOpen s hso, ⟨hx, hxs⟩, .rfl, hj.mono inter_subset_left,
    hj'.mono inter_subset_left, fun y hy => ?_⟩
  obtain ⟨A, -, hA⟩ := exists_det_ne_zero (T := T) (T' := T') hj hj' hy.1
  exact ⟨A, (hs y hy.2).1.trans_eq (det_pushMatrix hy.1 (hs y hy.2).2 hA), hA⟩

/-- A connected open set of a normed space has a constant frame which is positive for a given
partial diffeomorphism. -/
theorem MetricFrame.exists_isPositive [NeZero n] (hn : finrank ℝ P = n)
    (hj : ContMDiffOn 𝓘(ℝ, P) I ∞ j j.source) (hj' : ContMDiffOn I 𝓘(ℝ, P) ∞ j.symm j.target)
    (hc : IsConnected j.source) : ∃ (T' : MetricFrame 𝓘(ℝ, P) P n) (m : T'.Index),
      T'.source m = univ ∧ T'.IsPositive T j := by
  have : FiniteDimensional ℝ P := .of_finrank_pos (hn ▸ NeZero.pos n)
  let e (b : Basis (Fin n) ℝ P) (i : Fin n) (x : P) : TangentSpace 𝓘(ℝ, P) x := b i
  have hb (b : Basis (Fin n) ℝ P) : IsLocalFrameOn 𝓘(ℝ, P) P ∞ (e b) univ :=
    ⟨fun _ => b.linearIndependent, fun _ => b.span_eq.ge, fun i =>
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩
  obtain ⟨x, hx⟩ := hc.nonempty
  let b := finBasisOfFinrankEq ℝ P hn
  obtain ⟨B, hB, hB'⟩ := exists_det_ne_zero (T := T) (T' := .ofFrame (hb b)) hj hj' hx
  obtain hB | hB := hB.lt_or_gt
  · let ε (i : Fin n) : ℝˣ := if i = 0 then -1 else 1
    have h1 : ∏ i, (ε i : ℝ) = -1 := by
      rw [← Units.coe_prod, Finset.prod_ite_eq']
      simp
    refine ⟨.ofFrame (hb (b.unitsSMul ε)), (), rfl, isPositive_of_isPreconnected hj hj'
      hc.isPreconnected hx (B := .of fun i l => ε i * B i l) ?_ fun i => ?_⟩
    · rw [Matrix.det_mul_column, h1, neg_one_mul]
      exact neg_pos.2 hB
    · refine (congrArg (mfderiv 𝓘(ℝ, P) I j x) (b.unitsSMul_apply i)).trans ((map_smul _ (ε i : ℝ)
        _).trans ((congrArg ((ε i : ℝ) • ·) (hB' i)).trans ?_))
      simp only [Finset.smul_sum, smul_smul, Matrix.of_apply]
  · exact ⟨.ofFrame (hb b), (), rfl,
      isPositive_of_isPreconnected hj hj' hc.isPreconnected hx hB hB'⟩

end Positive

/-- **A gauge over a family of discs.** -/
theorem QuaternionBundle.exists_isDiscFamily [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {T : MetricFrame I M 4} (F : QuaternionBundle T) (hE : finrank ℝ E = 4) {q : ℂ × ℂ → M}
    (hq : ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ q) {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hV' : closedBall 0 1 ⊆ V)
    (hi : InjOn q V) (hd : ∀ p ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) I q p)) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (k : T₁.Index), T₁.frame = T.frame ∧
      F.IsIdentification F₁.toMetricBundle (.refl M) ∧ T₁.IsDiscFamily k q := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_cthickening_subset_open hV hV'
  rw [cthickening_closedBall hδ.le zero_le_one] at hδV
  have hP : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_prod]
  have hsub : ball (0 : ℂ × ℂ) (δ + 1) ⊆ V := ball_subset_closedBall.trans hδV
  have hl : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ × ℂ) I ∞ q (ball 0 (δ + 1)) := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => hq y) ⟨hd x (hsub x.2),
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := ℂ × ℂ) (V₂ := E)
          (hP.trans hE.symm) (f := (mfderiv 𝓘(ℝ, ℂ × ℂ) I q x).toLinearMap)).1 (hd x (hsub x.2))⟩
  let Φ := hl.toPartialDiffeomorphOfInjOn' (hi.mono hsub) isOpen_ball
  set j := Φ.toOpenPartialHomeomorph
  have hj : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) I ∞ j j.source := Φ.contMDiffOn_toFun
  have hj' : ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞ j.symm j.target := Φ.contMDiffOn_invFun
  have hc : Convex ℝ j.source := convex_ball 0 (δ + 1)
  have h0 : closedBall 0 1 ⊆ j.source := closedBall_subset_ball (by linarith)
  obtain ⟨T', m, hm, hT'⟩ := MetricFrame.exists_isPositive (T := T) hP hj hj'
    ⟨⟨0, h0 (mem_closedBall_self zero_le_one)⟩, hc.isPreconnected⟩
  obtain ⟨U, hU, hU'⟩ := F.exists_isCovered_trivial hj hj' hc
    ((isCompact_closedBall (0 : ℂ × ℂ) (δ + 1)).image hq.continuous)
      (image_mono ball_subset_closedBall) T'
  obtain ⟨T₁, F₁, h1, h2, ⟨k, hk⟩, -⟩ := exists_isIdentification_subset_source hT' hU hU'
    isClosed_closedBall h0 (m := m) (hm ▸ subset_univ _)
  exact ⟨T₁, F₁, k, h1, h2, hq, fun x hx => hk ⟨x, hx, rfl⟩, fun hp => hd _ (hV' hp)⟩

end FurtherProofs.InstantonKnot
