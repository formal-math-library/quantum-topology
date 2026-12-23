/-
Copies of a surface in the slices of a cylinder over its product with a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PolarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RelabelledSlab

/-!
# Copies of a surface in a slice

A slice of a cylinder over the product of a surface and a circle is a neck around the surface if the
labels are exchanged.  So copies of the surface in this neck are surfaces in the slices of a slab.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsPolar.isNeckAngle`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SurfaceNeck} {J : K × ℝ → N} (hJ : IsCircleProduct J) {z : N → ℂ}
  (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) {s ε : ℝ}

include hJ in
/-- The points of a slab in polar coordinates. -/
theorem IsCircleProduct.exists_annulusMap_eq_of_mem (hε : 0 < ε) {t : ℝ}
    (ht : t ∈ Ioo (s - ε) (s + ε)) (y : N) :
    ∃ x : K.piece, annulusMap J s ε (K.base x) = (t, y) := by
  obtain ⟨x, hx, h1⟩ := hJ.exists_annulusMap_eq s ε y
  have h2 : Real.exp ((t - s) / ε) ∈ Ioo (Real.exp (-1)) (Real.exp 1) := by
    constructor <;> rw [Real.exp_lt_exp]
    · rw [lt_div_iff₀ hε]
      linarith [ht.1]
    · rw [div_lt_iff₀ hε]
      linarith [ht.2]
  have h3 : ‖(Real.exp ((t - s) / ε) : ℂ) * K.plane x‖ = Real.exp ((t - s) / ε) := by
    rw [norm_mul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  obtain ⟨w, hw⟩ := (SurfaceNeck.range_base (K := K)).ge
    (show ((Real.exp ((t - s) / ε) : ℂ) * K.plane x, (K.base x).2) ∈ K.region by
      show Real.exp (-1) < ‖_‖ ∧ ‖_‖ < Real.exp 1
      rwa [h3])
  refine ⟨w, ?_⟩
  rw [hw, annulusMap, h3, Real.log_exp, Complex.arg_real_mul _ (Real.exp_pos _),
    mul_div_cancel₀ _ hε.ne', add_sub_cancel]
  exact congrArg (Prod.mk t) (Prod.ext_iff.1 h1).2

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b : N → ℂ}
  {L : List (ℝ × (N → ℂ))} {H : IsStack a b L} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {X : TwistedSpace}
  {j : (H.cylinder hf).piece → X.toPiece}

include hJ hz

/-- **A slice as a neck**, with the angle of the circle. -/
theorem SurfaceNeck.IsPolar.isNeckAngle {k : K.piece → (X.relabel swapSigns).toPiece}
    (h : K.IsPolar J (H.cylinder hf).base j k univ s ε) (hj : Piece.IsPart j) (hk : Piece.IsPart k)
    (hε : 0 < ε) (hsε : s - ε < s + ε)
    (hp : ∀ t ∈ Ioo (s - ε) (s + ε), ∀ y, (t, y) ∈ (H.cylinder hf).part) :
    K.IsNeckAngle ((((H.cylinder hf).slab hsε hp).map hj).relabel swapSigns) k
      (Function.extend (β := X.toPiece) j (fun x => z ((H.cylinder hf).base x).2) 0) where
  isPart := hk
  mem_region y := by
    obtain ⟨x, hx, hb⟩ := h y trivial
    have h1 := SurfaceNeck.log_norm_plane_mem y
    refine ⟨x, ?_, hx⟩
    have h2 : ((H.cylinder hf).base x).1 = s + ε * Real.log ‖K.plane y‖ := congrArg Prod.fst hb
    exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  time_eq y := by
    obtain ⟨x, hx, hb⟩ := h y trivial
    rw [← hx]
    refine (hj.injective.extend_apply _ _ x).trans ?_
    have h2 : ((H.cylinder hf).base x).1 = s + ε * Real.log ‖K.plane y‖ := congrArg Prod.fst hb
    show (((H.cylinder hf).base x).1 - (s - ε)) / (s + ε - (s - ε)) = (Real.log ‖K.plane y‖ + 1) / 2
    rw [h2, div_eq_div_iff (by linarith) two_ne_zero]
    ring
  apply_eq y := by
    obtain ⟨x, hx, hb⟩ := h y trivial
    rw [← hx]
    refine (hj.injective.extend_apply _ _ x).trans ?_
    rw [hb]
    show z (J ((K.base y).2, Complex.arg (K.plane y))) = _
    rw [hz, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (plane_ne_zero y))), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  eq_one {x} hx hxk := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨w, hw⟩ := hJ.exists_annulusMap_eq_of_mem (s := s) hε hy ((H.cylinder hf).base y).2
    obtain ⟨y', hy', hb⟩ := h w trivial
    obtain ⟨g, hg⟩ := HoledCylinder.exists_smul_eq_of_base_eq (hj.relabel swapSigns) y y'
      (hb.trans hw).symm
    exact (hxk ⟨g • w, by rw [hk.map_smul, ← hy']; exact hg.symm⟩).elim

end FurtherProofs.PropertyP
