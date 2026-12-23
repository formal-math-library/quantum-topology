/-
The twist of the transports round a square by an odd function of the holonomy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.OddFunction

/-!
# Transports round a square of loops

Let the curvature of a connection vanish on the time and the disc of a family of loops, and be a
multiple of an odd function of the holonomy round the loops on the disc.  Then the holonomy is
parallel, and the transports along the two ways round a square differ by the exponential of the
integral of the multiple times the value at the corner.

## Main results

* `FurtherProofs.PropertyP.hasDerivAt_oddValue`: odd functions of parallel functions.
* `FurtherProofs.PropertyP.transport_square`: the twist.
-/

noncomputable section

open InstantonFloer.Closed FarTopology.InstantonClosed.Casson MeasureTheory Set
open scoped Manifold ContDiff Quaternion Topology

namespace FurtherProofs.PropertyP

/-- An odd function of a parallel function is parallel. -/
theorem hasDerivAt_oddValue {g : ℝ → ℍ[ℝ]} {a : ℍ[ℝ]} {r : ℝ} (ha : a.re = 0)
    (hg : HasDerivAt g (-⁅a, g r⁆) r) (c : ℕ →₀ ℝ) :
    HasDerivAt (fun r => oddValue c (g r)) (-⁅a, oddValue c (g r)⁆) r := by
  have hpow : ∀ k : ℕ, HasDerivAt (fun r => g r ^ k) (-⁅a, g r ^ k⁆) r := fun k => by
    induction k with
    | zero => simpa [Ring.lie_def] using hasDerivAt_const r (1 : ℍ[ℝ])
    | succ k ih =>
      simp only [pow_succ]
      refine (ih.mul hg).congr_deriv ?_
      simp only [Ring.lie_def]
      noncomm_ring
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := Quaternion.im
      map_add' := Quaternion.im_add
      map_smul' := fun s q => Quaternion.im_smul q s }
  have him : ∀ k : ℕ, HasDerivAt (fun r => (g r ^ k).im) (-⁅a, (g r ^ k).im⁆) r := fun k => by
    refine (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hpow k)).congr_deriv ?_
    show (-⁅a, g r ^ k⁆).im = _
    ext <;> simp [Ring.lie_def, ha] <;> ring
  simp only [oddValue, Finsupp.sum]
  refine (HasDerivAt.fun_sum fun k _ => (him k).const_smul (c k)).congr_deriv ?_
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, neg_sub,
    smul_sub, Finset.sum_sub_distrib]

/-- The lines in the direction of the first coordinate. -/
theorem hasDerivAt_toLp_fst (r v : ℝ) : HasDerivAt (fun r : ℝ => !₂[r, v])
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) r := by
  simp only [toLp_eq_add_smul]
  exact (((hasDerivAt_id' r).smul_const _).add_const _).congr_deriv (one_smul ℝ _)

/-- The lines in the direction of the second coordinate. -/
theorem hasDerivAt_toLp_snd (r v : ℝ) : HasDerivAt (fun v : ℝ => !₂[r, v])
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) v := by
  simp only [toLp_eq_add_smul]
  exact (((hasDerivAt_id' v).smul_const _).const_add _).congr_deriv (one_smul ℝ _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M} {A : Form M}
  (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
  (hper : ∀ y, Function.Periodic (fun τ => φ (τ, y)) (2 * Real.pi)) (hA : IsConnection A)
include hs hper hA

/-- The holonomy is parallel along a line of the disc on which the curvature vanishes on the time
and the line. -/
theorem hasDerivAt_layerHolonomy (τ : ℝ) {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hp : HasDerivAt p w r)
    (hC : ∀ τ', layerCurvature e φ A (τ', p r) (layerVec 0) (0, w) = 0) :
    HasDerivAt (fun r => layerHolonomy e φ A (τ, p r))
      (-⁅layerPullback e φ A (τ, p r) (0, w), layerHolonomy e φ A (τ, p r)⁆) r := by
  have h := (((contDiff_layerHolonomy (e := e) hs hA).differentiable (by simp))
    (τ, p r)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r τ).prodMk hp)
  exact h.congr_deriv (eq_neg_of_add_eq_zero_left
    (fderiv_layerHolonomy_add_lie hs hper hA _ _ fun r => hC _))

/-- **The change of the transports across a square.**  `B`, `U`, `Lf`, `Rt` are the transports
along the bottom, top, left and right sides of the square `[0, 1] × [-1/2, 1/2]` at the time `τ`. -/
theorem transport_square {c : ℕ →₀ ℝ} {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ) (τ : ℝ)
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ τ' w,
      layerCurvature e φ A (τ', !₂[r, v]) (layerVec 0) (0, w) = 0)
    (h12 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      layerCurvature e φ A (τ, !₂[r, v]) (layerVec 1) (layerVec 2) =
        -κ (r, v) • oddValue c (layerHolonomy e φ A (τ, !₂[r, v])))
    {B U Lf Rt : ℝ → ℍ[ℝ]}
    (hB : IsSegmentTransport A e (fun u => φ (τ, !₂[u + 1 / 2, -(1 / 2)])) B)
    (hU : IsSegmentTransport A e (fun u => φ (τ, !₂[u + 1 / 2, 1 / 2])) U)
    (hLf : IsSegmentTransport A e (fun v => φ (τ, !₂[0, v])) Lf)
    (hRt : IsSegmentTransport A e (fun v => φ (τ, !₂[1, v])) Rt) :
    U (1 / 2) * Lf (1 / 2) = Rt (1 / 2) * B (1 / 2) *
      NormedSpace.exp (-(∫ v in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, κ (r, v)) •
        oddValue c (layerHolonomy e φ A (τ, !₂[0, -(1 / 2)]))) := by
  set k : ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun p => (τ, !₂[p.1, p.2])
  have hkc : ContDiff ℝ ∞ k := by simp only [k, toLp_eq_add_smul]; fun_prop
  have hk₁ : ∀ r v : ℝ, HasDerivAt (fun r => k (r, v)) (layerVec 1) r := fun r v =>
    (hasDerivAt_const r τ).prodMk (hasDerivAt_toLp_fst r v)
  have hk₂ : ∀ r v : ℝ, HasDerivAt (fun v => k (r, v)) (layerVec 2) v := fun r v =>
    (hasDerivAt_const v τ).prodMk (hasDerivAt_toLp_snd r v)
  set a : ℝ × ℝ → ℍ[ℝ] := fun p => layerPullback e φ A (k p) (layerVec 1)
  set b : ℝ × ℝ → ℍ[ℝ] := fun p => layerPullback e φ A (k p) (layerVec 2)
  have ha : ContDiff ℝ ∞ a := (contDiff_layerPullback hs hA _).comp hkc
  have hb : ContDiff ℝ ∞ b := (contDiff_layerPullback hs hA _).comp hkc
  have hseg : ∀ (v : ℝ) {W : ℝ → ℍ[ℝ]},
      IsSegmentTransport A e (fun u => φ (τ, !₂[u + 1 / 2, v])) W →
        W (1 / 2) = LinearTransport.transport 0 a (1, v) := fun v W hW => by
    have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => W (r - 1 / 2))
        (-a (r, v) * W (r - 1 / 2)) (Icc 0 1) r := fun r hr => by
      have hr' : r - 1 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
        constructor <;> linarith [hr.1, hr.2]
      have hmap : MapsTo (fun x : ℝ => x - 1 / 2) (Icc 0 1) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ((hW.2 _ hr').scomp r
        ((hasDerivAt_id' r).sub_const (1 / 2)).hasDerivWithinAt hmap).congr_deriv ?_
      rw [one_smul]
      refine congrArg (fun u => -u * W (r - 1 / 2)) ?_
      have hc : HasDerivAt (fun u : ℝ => k (u + 1 / 2, v)) (layerVec 1) (r - 1 / 2) :=
        HasDerivAt.comp_add_const (r - 1 / 2) (1 / 2) (hk₁ _ v)
      refine (alongCurve_comp hs hc).trans ?_
      rw [sub_add_cancel]
    have h := LinearTransport.eq_transport_mul 0 ha (fun p => re_layerPullback hA _ _) v
      (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) hd (right_mem_Icc.2 zero_le_one)
    norm_num [hW.1] at h ⊢
    exact h
  have hside : ∀ (r : ℝ) {W : ℝ → ℍ[ℝ]}, IsSegmentTransport A e (fun v => φ (τ, !₂[r, v])) W →
      ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivWithinAt W (-b (r, v) * W v)
        (Icc (-(1 / 2)) (1 / 2)) v := fun r W hW v hv =>
    (hW.2 v hv).congr_deriv (congrArg (fun u => -u * W v) (alongCurve_comp hs (hk₂ r v)))
  have h := transport_rectangle (a := a) (b := b)
    (P := fun p => oddValue c (layerHolonomy e φ A (k p))) (μ := κ) ha hb
    (fun p => re_layerPullback hA _ _) (fun p => re_layerPullback hA _ _) hκ
    (fun r hr v hv => ?_)
    (fun r hr v hv => hasDerivAt_oddValue (re_layerPullback hA _ _)
      (hasDerivAt_layerHolonomy hs hper hA τ (hasDerivAt_toLp_fst r v)
        fun τ' => h0 r hr v hv τ' _) c)
    (fun v hv => hasDerivAt_oddValue (re_layerPullback hA _ _)
      (hasDerivAt_layerHolonomy hs hper hA τ (hasDerivAt_toLp_snd 0 v)
        fun τ' => h0 0 (left_mem_Icc.2 zero_le_one) v hv τ' _) c)
    hLf.1 hRt.1 (hside 0 hLf) (hside 1 hRt)
  · rwa [← hseg _ hU, ← hseg _ hB] at h
  · have hG := fun v => (contDiff_layerPullback (e := e) hs hA v).differentiable (by simp)
    have h1 : fderiv ℝ b (r, v) (1, 0) =
        fderiv ℝ (fun t => layerPullback e φ A t (layerVec 2)) (k (r, v)) (layerVec 1) :=
      (hasDerivAt_partial hb (r, v)).1.unique
        ((hG _ (k (r, v))).hasFDerivAt.comp_hasDerivAt (f := fun r => k (r, v)) r (hk₁ r v))
    have h2 : fderiv ℝ a (r, v) (0, 1) =
        fderiv ℝ (fun t => layerPullback e φ A t (layerVec 1)) (k (r, v)) (layerVec 2) :=
      (hasDerivAt_partial ha (r, v)).2.unique
        ((hG _ (k (r, v))).hasFDerivAt.comp_hasDerivAt (f := fun v => k (r, v)) v (hk₂ r v))
    rw [h1, h2]
    exact h12 r hr v hv

end FurtherProofs.PropertyP

end
