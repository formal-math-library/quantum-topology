/-
Two components of a link are joined in the connected sum with `S² × S¹`.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.OneHandles
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.MirrorBalls
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckSum
import Canon.Models.FurtherNotions.KnotFloer.UnlinkKnotification

/-!
# One-handles and connected sums

A one-handle of a connected closed three-manifold may be attached inside a ball, and attached to the
three-sphere it gives `S² × S¹`.  So it adds a summand `S² × S¹`, and the knot of a link with `n`
components lies in the connected sum with `n - 1` copies of `S² × S¹`.

## Main results

* `FurtherNotions.KnotFloer.isConnectedSum_of_isOneHandleSurgery`: a one-handle.
* `FurtherNotions.KnotFloer.JoinsComponents.isConnectedSum`: one step.
* `FurtherNotions.KnotFloer.IsKnotification.exists_isConnectedSum`: all steps.
-/

open Set Function Metric Filter Manifold HeegaardFloer
open FurtherProofs.InvolutiveCobordism FurtherProofs.RibbonDiagrams
open scoped Manifold ContDiff
open Topology (IsOpenEmbedding)

noncomputable section

namespace FurtherNotions.KnotFloer

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Charts

variable {M : Type*} [TopologicalSpace M]

/-- The points of two balls of radius `κ`, mirror images of each other. -/
private def mirrored (κ : ℝ) (j : Bool) (y : E3) : E3 :=
  !₂[κ * y 0, bif j then 1 / 4 + κ * y 1 else -(1 / 4 + κ * y 1), κ * y 2]

private theorem norm_mirrored {κ : ℝ} (hκ : κ ∈ Ioo 0 (1 / 4 / 2)) (j : Bool) {y : E3}
    (hy : y ∈ ball (0 : E3) 1) : ‖mirrored κ j y‖ < 1 / 2 := by
  have h1 : ‖y‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy) two_ne_zero
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h2 : |y 1| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  have h5 : κ ^ 2 < 1 / 64 := by nlinarith [hκ.1, hκ.2]
  have h6 : κ ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≤ 1 / 64 := by
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg κ]
  have h7 : κ * y 1 ≤ 1 / 8 := by nlinarith [hκ.1, hκ.2]
  cases j <;> simp [mirrored] <;> nlinarith

private theorem mirrorBalls_smul (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    {ρ κ : ℝ} (hρ : ρ ≠ 0) (j : Bool) (y : E3) :
    mirrorBalls e (1 / 4) ρ j ((κ / ρ) • y) = e.symm (mirrored κ j y) := by
  have h : ∀ i, ρ * ((κ / ρ) • y) i = κ * y i := fun i => by
    rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hρ]
  rw [mirrorBalls, mirrored, h, h, h]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- An embedded space is the domain of a chart. -/
private theorem exists_chart {q : E3 → M} (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hqi : Injective q) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, e.target = univ ∧ ⇑e.symm = q := by
  have ho : IsOpenEmbedding q := .of_continuous_injective_isOpenMap hq.contMDiff.continuous hqi
    hq.isOpenMap
  let e := (OpenPartialHomeomorph.refl E3).lift_openEmbedding ho
  have he : ⇑e.symm = q := OpenPartialHomeomorph.lift_openEmbedding_symm _ ho
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    OpenPartialHomeomorph.lift_openEmbedding_target _ ho, he⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro _ ⟨x, -, rfl⟩
    refine ((hq x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun y =>
      OpenPartialHomeomorph.lift_openEmbedding_apply _ ho)
  · rw [he]
    exact hq.contMDiff.contMDiffOn

/-- The space is embedded with its standard orientation. -/
private theorem exists_orientedBall [Nonempty M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ q : E3 → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q ∧ Injective q ∧
      (Orientation.euclidean 3).Preserves o q := by
  obtain ⟨q, hq, hqi, -⟩ := exists_ballChart (E := E3) (Classical.arbitrary M)
  rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    (isPreconnected_univ (α := E3)) (fun x _ => hq x) with h | h
  · exact ⟨q, hq, hqi, fun x => h x trivial⟩
  let v : E3 := EuclideanSpace.single 0 1
  let A := (Submodule.span ℝ {v})ᗮ.reflection
  have hA := A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  exact ⟨q ∘ A, fun x => (hA x).comp _ _ (hq _), hqi.comp A.injective, fun x =>
    Orientation.PreservesAt.comp (Orientation.preservesAt_neg_left_iff.2 (h (A x) trivial))
      (Orientation.euclidean_reverses_reflection v (by simp [v]) x)
      ((hq _).mdifferentiableAt (by simp)) ((hA x).mdifferentiableAt (by simp))⟩

end Charts

/-- **A one-handle adds a summand `S² × S¹`** to a connected closed oriented three-manifold. -/
theorem isConnectedSum_of_isOneHandleSurgery {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (h : IsOneHandleSurgery M N) :
    Manifold3.IsConnectedSum M.orientation SphereCircleModel.orientation N.orientation := by
  obtain ⟨q, hq, hqi, hqo⟩ := exists_orientedBall M.orientation
  obtain ⟨e, he, het, heq⟩ := exists_chart hq hqi
  obtain ⟨e₀, he₀, het₀, heq₀⟩ := exists_chart isLocalDiffeomorph_stereoInv Knot.stereoInv_injective
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := connectedSpace_sphere 3
  have h₀ : IsOneHandleSurgery ⟨sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, sphereOrientation 3⟩
      ⟨SphereCircleModel.Space, SphereCircleModel.orientation⟩ := by
    obtain ⟨-, h₁, h₂, h₃, h₄, h₅, -⟩ := HandleUnknot.through
    exact ⟨(JoinsComponents.compactSpace_connectedSpace ⟨_, _, _, HandleUnknot.through⟩).2,
      _, _, _, h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨ρ, hρ, i, G, hn, hno⟩ := exists_isNeck_mirrorBalls h he (d := 1 / 4) (by norm_num)
    (by rw [het]; exact subset_univ _)
  obtain ⟨ρ₀, hρ₀, i₀, G₀, hn₀, hno₀⟩ := exists_isNeck_mirrorBalls h₀ he₀ (d := 1 / 4) (by norm_num)
    (by rw [het₀]; exact subset_univ _)
  have hκ : 0 < min ρ ρ₀ := lt_min hρ.1 hρ₀.1
  refine hn.isConnectedSum hq hqi hqo hno hn₀ hno₀ (β := mirrored (min ρ ρ₀))
    (c := min ρ ρ₀ / ρ) (c₀ := min ρ ρ₀ / ρ₀)
    (fun j y hy => norm_mirrored ⟨hκ, min_lt_of_left_lt hρ.2⟩ j hy)
    ⟨div_pos hκ hρ.1, div_le_one_of_le₀ (min_le_left _ _) hρ.1.le⟩
    ⟨div_pos hκ hρ₀.1, div_le_one_of_le₀ (min_le_right _ _) hρ₀.1.le⟩
    (fun j y _ => ?_) fun j y _ => ?_
  · rw [mirrorBalls_smul e hρ.1.ne', heq]
  · rw [mirrorBalls_smul e₀ hρ₀.1.ne', heq₀]

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {l : ℕ}
  {o : Manifold.Orientation (𝓡 3) X} {o' : Manifold.Orientation (𝓡 3) Y}

/-- **Two components of a link are joined in the connected sum with `S² × S¹`.** -/
theorem JoinsComponents.isConnectedSum [CompactSpace X] [ConnectedSpace X]
    {L : Knot.Link (𝓡 3) X (l + 1)} {L' : Knot.Link (𝓡 3) Y l} (h : JoinsComponents o L o' L') :
    Manifold3.IsConnectedSum o SphereCircleModel.orientation o' := by
  obtain ⟨_, hc⟩ := h.compactSpace_connectedSpace
  obtain ⟨S, i, B, -, h₁, h₂, h₃, h₄, h₅, -⟩ := h
  have : ConnectedSpace (⟨X, o⟩ : BordismB.ClosedOrientedManifold 3).carrier := ‹_›
  exact isConnectedSum_of_isOneHandleSurgery (M := ⟨X, o⟩) (N := ⟨Y, o'⟩)
    ⟨hc, S, i, B, h₁, h₂, h₃, h₄, h₅⟩

private theorem IsKnotification.exists_chain {L : Knot.Link (𝓡 3) X l} {K' : Knot.Link (𝓡 3) Y 1}
    (h : IsKnotification o' K' o L) : ∀ [CompactSpace X] [ConnectedSpace X], ∃ n, l = n + 1 ∧
      ∃ P : ℕ → BordismB.ClosedOrientedManifold 3, P 0 = ⟨X, o⟩ ∧
        (∃ _ : CompactSpace Y, P n = ⟨Y, o'⟩) ∧ ∀ k < n, Manifold3.IsConnectedSum
          (P k).orientation SphereCircleModel.orientation (P (k + 1)).orientation := by
  induction h with
  | knot => exact ⟨0, rfl, fun _ => ⟨Y, o'⟩, rfl, ⟨‹_›, rfl⟩, fun k hk => absurd hk k.not_lt_zero⟩
  | @join l X _ _ _ _ o L _ _ _ _ _ _ _ h _ ih =>
    intro _ _
    obtain ⟨_, _⟩ := h.compactSpace_connectedSpace
    obtain ⟨n, rfl, P, h₀, hY, hP⟩ := ih
    refine ⟨n + 1, rfl, fun k => k.casesOn ⟨X, o⟩ P, rfl, hY, fun k hk => ?_⟩
    cases k with
    | zero =>
      show Manifold3.IsConnectedSum _ _ (P 0).orientation
      rw [h₀]
      exact h.isConnectedSum
    | succ k => exact hP k (Nat.lt_of_succ_lt_succ hk)

/-- **The knot of a link with `n + 1` components** lies in the connected sum of the manifold of the
link with `n` copies of `S² × S¹`: the manifolds `P 0, …, P n` lead from one to the other, and each
is the sum of the one before it and `S² × S¹`. -/
theorem IsKnotification.exists_isConnectedSum [CompactSpace X] [ConnectedSpace X] {n : ℕ}
    {L : Knot.Link (𝓡 3) X (n + 1)} {K' : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K' o L) :
    ∃ P : ℕ → BordismB.ClosedOrientedManifold 3, P 0 = ⟨X, o⟩ ∧
      (∃ _ : CompactSpace Y, P n = ⟨Y, o'⟩) ∧ ∀ k < n, Manifold3.IsConnectedSum
        (P k).orientation SphereCircleModel.orientation (P (k + 1)).orientation := by
  obtain ⟨m, hm, h⟩ := h.exists_chain
  exact Nat.succ_injective hm ▸ h

end FurtherNotions.KnotFloer
