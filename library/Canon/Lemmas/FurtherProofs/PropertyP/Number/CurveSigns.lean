/-
The signs of the right end of the first connection on the cylinder over a slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.ZeroSlice
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.FlatEnds

/-!
# The signs of the first connection

The first connection on the cylinder over a slice is zero on the left.  Its right end is a flat
connection without signs on the upper sheet, since it vanishes away from a strip, and with the sign
`-1` on the lower one, since the charge of the first connection is two.

## Main result

* `FurtherProofs.PropertyP.exists_isNeckFrame_curveStart`
-/

open scoped ContDiff Manifold Quaternion Real Topology
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic
open InstantonFloer.Closed (chernSimons l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
  {l : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)
  {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α l).Cover} {up : ℂ → Curve 2}

/-- **The right end of the first connection** has the sign `-1` on the lower sheet. -/
theorem exists_isNeckFrame_curveStart (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      ((circleProductRoots α l).liftFrame (circleProductFrame n u)) univ) (hl : l ≠ 1)
    (hN : IsGenusTwoNeck (𝓡 3) d d' p q) (hq : IsNeckTwist pairTwist d d')
    (hp : ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α l).proj (p x) = (Circle.exp (2 * π * x.1), up x.2)) :
    ∃ x g g', IsConnection (𝓡 3) pairTwist x ∧
      (∀ t, 3 / 2 < t → IsConstantAt (fun _ => 1) j (curveStart (isStripCover_curve h hr hj)) x t) ∧
      IsNeckFrame hf pairTwist d d' p q x ![1, 1, -1] g g' := by
  have ht' : IsTwist ((circleProductRoots α l).liftFrame (circleProductFrame n u)) pairTwist :=
    RootData.isTwist _ _
  have ht : IsTwist e pairTwist := hj.isTwist ht' fun _ _ => rfl
  set hP := isStripCover_curve h hr hj
  obtain ⟨x, hx, hx0, hxt⟩ := exists_isConstantAt_curveStart h hr hj hn hu he hf
  have h1 : ∀ z ∈ widePlane, ∀ i, x i (p (1 / 2, z)) = 0 := fun z hz i => by
    obtain ⟨s, y, hs, hy⟩ := exists_cylinderCover_eq_of_slice h (p (1 / 2, z))
    have h2 : Circle.exp (2 * π * s) = Circle.exp (2 * π * (1 / 2)) := by
      have h2 := congrArg Prod.fst (hp (1 / 2, z) hz)
      rwa [← show sliceCover h l (s, y) = p (1 / 2, z) from congrArg Prod.snd (hy 0),
        proj_sliceCover] at h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have h3 : s = 1 / 2 - (-m : ℤ) := by
      push_cast
      nlinarith [Real.pi_pos]
    have h4 : 1 / 4 < |s| := h3 ▸ lt_abs_sub_intCast_of_lt (by norm_num) (by norm_num) (-m)
    have h5 : productForm (fun _ => 1) j (curveStart hP) i.succ (2, p (1 / 2, z)) =
        curveStart hP i.succ (j (2, p (1 / 2, z))) := by simp [productForm, Matrix.one_apply]
    rw [← (hxt 2 (by norm_num) (p (1 / 2, z))).2 i, h5, ← hy 2]
    exact (hP.descend_apply (isStripFun_stripStart _ i.succ) (z := (⟨2, s⟩, y)) hs).trans
      (stripStart_eq_zero _ _ h4)
  obtain ⟨s, g, g', hg⟩ := hN.exists_isNeckFrame_of_eq_zero (he := hf) ht' hq hx hx0 h1
  refine ⟨x, g, g', hx, hxt, ?_⟩
  suffices hs : s = -1 by rwa [hs] at hg
  -- the level of the right end
  obtain ⟨o, f, hf'⟩ := exists_orientedFrame hf
  borelize (circleProductRoots α l).Cover
  have hj' : IsProductPart (Fin 2 → ℤˣ) f.toFun e univ τ (fun _ => 1) j := hf' ▸ hj
  have hg' : IsNeckFrame f.isFrame pairTwist d d' p q x ![1, 1, s] g g' := by convert hg
  rw [← hf'] at ht'
  obtain ⟨k, hk, hks⟩ := hg'.exists_chernSimons_eq hN ht' hq hx
  obtain ⟨m, hm⟩ := hj'.exists_charge_eq_of_isConstantAt he ht ht' (isConnection_curveStart hn hP)
    (a := -2) (b := 2) (by norm_num) (fun z hz i k => curvature_curveStart hn hu hP he i k (by
      contrapose! hz
      exact ⟨by linarith [neg_abs_le (τ z)], by linarith [le_abs_self (τ z)]⟩))
    (isConstantAt_curveStart_zero h hr hj (by norm_num)) (hxt 2 (by norm_num))
  have h2 : Nat.card (Fin 2 → ℤˣ) = 4 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [charge_curveStart hn hu he h hr hj hl, show chernSimons f 0 = 0 by
    simp [chernSimons, l2Inner], h2] at hm
  rw [h2] at hk
  push_cast at hm hk
  have h3 : k = 2 * -m + 1 := by
    have h3 : (k : ℝ) = 2 * -m + 1 := by linarith
    exact_mod_cast h3
  exact hks.1 ⟨-m, h3⟩

end FurtherProofs.PropertyP
