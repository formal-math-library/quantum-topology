/-
The squeezed angle on a closure of a knot with handles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Collapse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Twist
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosedTurn

/-!
# The squeezed angle on a closure with handles

After a twist along the surface of the closure the squeezed angle is pulled back to the closure with
handles.  There it turns outside the side, since on the handles it turns with the coordinate of the
circle.

## Main results

* `MonopoleKnot.exists_twist_closedAngle`: the twist multiplies the angle by the dual function.
* `MonopoleKnot.IsCollapse.turnsOutside`: the squeezed angle turns outside the side.
-/

noncomputable section

open Set Function Topology Filter
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {K : Canon.Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {L : _root_.Knot.Link (𝓡 3) SphereThree 1}
  (T : _root_.Knot.Tube L)

/-- The twist along the surface of the closure and the angle. -/
theorem exists_twist_closedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) :
    ∃ R : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ Closed T,
      (∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p)) ∧
      (∀ p, surfaceDual T (R p) = surfaceDual T p) ∧
      ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 → R ((gluing T).inr q) ∉ range (gluing T).inl := by
  obtain ⟨R, hR, hR1, hR2⟩ := exists_twist T
  refine ⟨R, fun p => ?_, hR1, fun q hq => ?_⟩
  · by_cases hp : p ∈ range (gluing T).inr
    · obtain ⟨y, rfl⟩ := hp
      obtain ⟨y', h1, h2, -⟩ := hR y
      rw [h1, closedAngle_inr T hX hT, closedAngle_inr T hX hT, h2]
    · rw [(hR2 p hp).1, (hR2 p hp).2, mul_neg_one, neg_neg]
  · obtain ⟨y', h1, -, h2, -⟩ := hR q
    rw [h1]
    exact inr_notMem_range_inl T fun h => h.1.not_ge (by rwa [h2])

variable {T} {S W Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {N : Set (Circle × Circle)} {J : Circle × Circle → S}
  {Q : S × Circle → W} {Ψ : Closed T ⊕ W ≃ Z} {x : S → Circle} {C : Z → Closed T} {A : Z → ℂ}
  {ε ρ : ℝ} {h : Closed T → ℝ} {G : Closed T → ℂ} {R : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ Closed T}

/-- The squeezed angle turns on the handles. -/
theorem IsCollapse.exists_turnRate (c : IsCollapse T φ N J Q Ψ x C A)
    (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (H : IsSqueezedAngle T E φ ε ρ h G)
    (hR : ∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p))
    {z : Z} (hz : R (C z) ∉ range (gluing T).inl) : ∃ k > 0, ∀ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) (G ∘ R ∘ C) z = k * (turnRate (fun _ => v) (closedAngle T φ ∘ C) z +
        turnRate (fun _ => v) (surfaceDual T ∘ C) z) := by
  obtain ⟨k, hk, hkv⟩ := H.exists_turn _ hz
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (R ∘ C) := R.contMDiff.comp c.contMDiff
  refine ⟨k, hk, fun v => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), w = mfderiv (𝓡 3) (𝓡 3) (R ∘ C) z v := ⟨_, rfl⟩
  have h2 {Θ : Closed T → ℂ} (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ) :
      turnRate (fun _ => w) Θ (R (C z)) = turnRate (fun _ => v) (Θ ∘ R ∘ C) z :=
    turnRate_of_mfderiv_eq (ι := R ∘ C) (V := fun _ => v) (X := fun _ => w)
      (h1.mdifferentiableAt (by simp)) (hΘ.mdifferentiableAt (by simp)) hw
  have h3 : closedAngle T φ ∘ R ∘ C = fun z => -((closedAngle T φ ∘ C) z * (surfaceDual T ∘ C) z) :=
    funext fun z => hR (C z)
  rw [← h2 H.turnsOutside.contMDiff, hkv, h2 (contMDiff_closedAngle T hX hT), h3, turnRate_neg,
    turnRate_mul]
  · exact ((contMDiff_closedAngle T hX hT).comp c.contMDiff).mdifferentiableAt (by simp)
  · exact ((contMDiff_surfaceDual T).comp c.contMDiff).mdifferentiableAt (by simp)
  · exact norm_closedAngle T hX hT _
  · exact norm_surfaceDual T _

/-- **The squeezed angle turns outside the side.** -/
theorem IsCollapse.turnsOutside [CompactSpace Z] (c : IsCollapse T φ N J Q Ψ x C A)
    (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (H : IsSqueezedAngle T E φ ε ρ h G)
    (hR : ∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p))
    (hR' : ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 →
      R ((gluing T).inr q) ∉ range (gluing T).inl) :
    TurnsOutside (h ∘ R ∘ C) (G ∘ R ∘ C) := by
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (R ∘ C) := R.contMDiff.comp c.contMDiff
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h ∘ R ∘ C) := H.turnsOutside.isCompactSide.contMDiff.comp h1
  have h0 {z : Z} (hz : ∃ q : piece, C z = (gluing T).inr q ∧ (torusCoord 1 q.1 : ℂ).re ≤ 0) :
      R (C z) ∉ range (gluing T).inl := by
    obtain ⟨q, hq, hq'⟩ := hz
    exact hq ▸ hR' q hq'
  have hε {z : Z} (hz : R (C z) ∉ range (gluing T).inl) : h (R (C z)) < 0 := by
    rw [(H.eventually_eq_neg _ hz).self_of_nhds]
    linarith [H.pos]
  refine ⟨⟨hh, fun z hz h2 => ?_, (isClosed_le continuous_const hh.continuous).isCompact⟩,
    H.turnsOutside.contMDiff.comp h1, fun z => H.turnsOutside.norm_eq_one _,
    fun z hz => H.turnsOutside.re_neg _ hz, fun z hz => ?_⟩ <;>
    obtain ⟨h3, -⟩ | ⟨h3, ⟨v, hv, hv'⟩, -⟩ := c.local_or z
  · obtain ⟨D, hD, -⟩ := exists_rates_of_isLocalDiffeomorphAt
      (h3.comp _ _ (R.isLocalDiffeomorph (C z)))
    refine H.turnsOutside.isCompactSide.regular _ hz (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := D.surjective v
    exact (hD (f' := h ∘ R ∘ C) (H.turnsOutside.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      .rfl w).symm.trans (DFunLike.congr_fun h2 w)
  · exact absurd hz (hε (h0 h3.self_of_nhds)).ne
  · obtain ⟨D, hD, hD'⟩ := exists_rates_of_isLocalDiffeomorphAt
      (h3.comp _ _ (R.isLocalDiffeomorph (C z)))
    obtain ⟨v, hv, hv'⟩ := H.turnsOutside.exists_turn _ hz
    refine ⟨D.symm v, ?_, fun h4 => ?_⟩
    · rwa [hD' (E' := G ∘ R ∘ C) (H.turnsOutside.contMDiff.mdifferentiableAt (by simp)) .rfl,
        D.apply_symm_apply]
    · rw [hD (f' := h ∘ R ∘ C) (H.turnsOutside.isCompactSide.contMDiff.mdifferentiableAt
        (by simp)) .rfl, D.apply_symm_apply]
      exact hv' h4
  · obtain ⟨k, hk, hkv⟩ := c.exists_turnRate hX hT H hR (h0 h3.self_of_nhds)
    refine ⟨v, ?_, fun h4 => absurd h4 (hε (h0 h3.self_of_nhds)).ne⟩
    rw [hkv, hv, hv', zero_add, mul_one]
    exact hk

end FurtherProofs.MonopoleKnot
