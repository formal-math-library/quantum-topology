/-
Moved sums of transports as functions on a covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.BaseForm

/-!
# The moved sum of transports on the covering

The sum of the transports to a point, from the base point which is moved by the time and the angle
of this point, is a function on the covering.  Where the connection is flat, it is parallel along
the motions.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.frameDeriv_movedSum_height`: its derivatives.
* `FurtherProofs.PropertyP.IsPlaneMotion.sum_inner_smul_defect`: flat connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]} {x₀ : M}
  {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

/-- The points over which the paths run. -/
theorem place_height (p : h.rootData.Cover) : ρ (μ (-h.height p) (h.rootData.proj p)) = 1 := by
  have hr := RootData.root_ne_zero (a := h.rootData) () p
  have h1 : h.rootData.root () p ^ 2 = ρ (h.rootData.proj p) := RootData.root_sq () p
  have h2 : 2 * Real.pi * -h.height p = -(Complex.log (h.rootData.root () p) +
      Complex.log (h.rootData.root () p)) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [height]
    field_simp
    ring
  rw [h.place_eq, h2, Complex.exp_neg, Complex.exp_add, Complex.exp_log hr, ← h1, pow_two,
    inv_mul_cancel₀ (mul_ne_zero hr hr)]

variable [IsManifold I ∞ M] [BoundarylessManifold I M] (hw : IsTransportWeight γ w)
  (hA : IsConnection I q A)
include hw hA

/-- The moved sum of transports is smooth on the covering. -/
theorem contMDiff_movedSum_height : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p => movedSum q γ w μ A (h.height p) (h.rootData.proj p) :=
  h.contMDiff_comp_height (h.contMDiff_movedSum hw hA) h.periodic_movedSum

/-- **The derivatives of the moved sum of transports** on the covering. -/
theorem frameDeriv_movedSum_height (p : h.rootData.Cover) (i : Fin 4) :
    frameDeriv (h.rootData.liftFrame e) i
        (fun p => movedSum q γ w μ A (h.height p) (h.rootData.proj p)) p =
      movedDeriv e ρ q γ w μ (fun i y => A i (μ (h.height p) y))
        (μ (-h.height p) (h.rootData.proj p)) i := by
  refine (h.frameDeriv_comp_height (h.contMDiff_movedSum hw hA) h.periodic_movedSum p i).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · simp only [← h.movedSum_add]
    rw [fderiv_comp_add_left (f := fun z => movedSum q γ w μ A z (h.rootData.proj p)), add_zero,
      h.placeRate_move]
  · exact h.frameDeriv_comp (z := -h.height p) (((h.contMDiff_transportSum hw hA).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _) i

variable [FiniteDimensional ℝ E]

/-- On flat connections the moved sum of transports carries the values of the connection on the
motions to each other. -/
theorem sum_inner_smul_defect (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    {p : h.rootData.Cover} (hflat : ∀ k, w k (μ (-h.height p) (h.rootData.proj p)) ≠ 0 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, curvature he A i j (μ (h.height p)
        ((γ k).point (s, μ (-h.height p) (h.rootData.proj p)))) = 0) (c : ℂ) :
    ∑ i, inner ℝ c (v i (h.rootData.proj p)) • defect (h.rootData.liftFrame e)
      (fun i p => A i (h.rootData.proj p)) (h.baseForm A he x₀)
        (fun p => movedSum q γ w μ A (h.height p) (h.rootData.proj p)) i p = 0 := by
  set y := μ (-h.height p) (h.rootData.proj p) with hy
  have h1 : ∀ i, v i (h.rootData.proj p) = v i y := fun i => (h.velocity_move he _ i _).symm
  set A' : Fin 4 → M → ℍ[ℝ] := fun i y => A i (μ (h.height p) y)
  have hA' : IsConnection I q A' := h.isConnection_comp hA _
  have h2 := h.fderiv_movedSum he hw ht hA' c y
  have h3 : transportSumDeriv q γ w A' (moveForm he v A' c) y = 0 :=
    transportSumDeriv_moveForm (fun k hk s hs i j => (h.curvature_comp he hA _ i j _).trans
      (hflat k hk s hs i j)) c
  have h4 : moveValue v A' c y = ∑ i, inner ℝ c (v i y) • A i (h.rootData.proj p) := by
    simp only [moveValue, A', hy, h.move_neg]
  have h5 : moveValue v A' c x₀ = ∑ i, inner ℝ c (v i y) • h.baseForm A he x₀ i p := by
    have h6 := congrArg (formPullback he (fun z => μ z x₀) A (h.height p))
      (h.sum_inner_placeRate c (h.rootData.proj p))
    rw [map_sum, h.formPullback_orbit] at h6
    simp only [map_smul, h1] at h6
    simp only [baseForm, h6, moveValue, A', h.velocity_move he]
  rw [h3, zero_add, h4, h5] at h2
  have h6 := congrArg (fderiv ℝ (fun z => movedSum q γ w μ A' z y) 0) (h.sum_inner_placeRate c y)
  rw [map_sum] at h6
  simp only [map_smul] at h6
  have h7 : ∀ (r : Fin 4 → ℝ) (f : Fin 4 → ℍ[ℝ]) (v : ℍ[ℝ]), ∑ i, r i • (v * f i) =
      v * ∑ i, r i • f i := fun r f v => by simp only [Finset.mul_sum, mul_smul_comm]
  have h8 : ∀ (r : Fin 4 → ℝ) (f : Fin 4 → ℍ[ℝ]) (v : ℍ[ℝ]), ∑ i, r i • (f i * v) =
      (∑ i, r i • f i) * v := fun r f v => by simp only [Finset.sum_mul, smul_mul_assoc]
  simp only [defect, h.frameDeriv_movedSum_height hw hA, movedDeriv, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h7, h8]
  refine (congrArg (fun a : ℍ[ℝ] => a + _ + _ - _) (h6.trans h2)).trans ?_
  show _ - _ - _ + _ + _ * transportSum q γ w A' y - transportSum q γ w A' y * _ = 0
  abel

end IsPlaneMotion

end FurtherProofs.PropertyP
