/-
Insertions over the core of a band in a neck around a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusTube

/-!
# Tori over the core of a band

The product of a circle in the plane and the core of a band is an odd torus in a neck, if the second
map of the neck has an odd degree on the core.

## Main results

* `FurtherProofs.PropertyP.VanishesOnTori.place_dualMap_eq_zero`: insertions at this torus give
  zero.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

namespace SurfaceNeck

variable {K : SurfaceNeck}

/-- The product of a circle and the core of a band on which the second map of a neck has an odd
degree is an odd torus. -/
theorem Tube.exists_isPart (T : K.Tube) : ∃ j : torusPiece 0 isLocalFrameOn_planeFrame → K.piece,
    Piece.IsPart j ∧ ∀ x, K.slab.time x = 1 / 2 → (dualMap T.band (K.angle x).2 : ℂ) = -1 →
      x ∈ range j := by
  let L : (ℂ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Fin 2 → ℝ) × ℂ :=
    (ContinuousLinearEquiv.prodComm ℝ ℂ (EuclideanSpace ℝ (Fin 2))).trans
      ((EuclideanSpace.equiv (Fin 2) ℝ).prodCongr (.refl ℝ ℂ))
  have hL (p) : L p = (p.2.ofLp, p.1) := rfl
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      (T.point ∘ L) := fun p =>
    (L.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (T.isLocalDiffeomorph_point (L p))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  obtain ⟨j, hj, hj1⟩ := exists_isPart_tube (hA := K.isLabelling) (hE := finrank_neck)
    (he := K.isLocalFrameOn) h1 (fun p => T.point_mem _) (ρ := fun i p => T.root i (L p))
    (fun i => (T.continuous_root i).comp L.continuous) (fun i p => T.root_sq i _)
    (fun p s s' m hm => ⟨T.point_eq_iff.2 ⟨rfl, fun i => ⟨m i, hm i⟩⟩, fun i =>
      T.root_add_int i _ _ p m hm⟩)
    fun p p' hp => T.point_eq_iff.1 hp
  refine ⟨j, hj, fun x hx hx1 => (hj1 x).1 ?_⟩
  obtain ⟨t, ht⟩ := T.isAnnularBand.dualMap_eq_exp_pi_iff.1 (Circle.ext (hx1.trans (by simp)))
  have h2 := Complex.norm_mul_exp_arg_mul_I (K.plane x)
  rw [norm_plane_eq_one hx, Complex.ofReal_one, one_mul] at h2
  set θ := (K.plane x).arg
  refine ⟨(0, !₂[(T.sign : ℤ) * (θ / (2 * Real.pi) - T.slope * t), t]), Prod.ext ?_ ht⟩
  have h3 : logRadius 0 = 0 := by rw [logRadius, tubeTime_eq_self (by simp)]; simp
  have h4 : ((T.sign : ℤ) : ℝ) * (T.sign : ℤ) = 1 := by
    rcases Int.units_eq_one_or T.sign with h | h <;> simp [h]
  refine Eq.trans (congrArg Complex.exp (Complex.ext ?_ ?_)) h2
  · exact h3.trans (by simp)
  · show 2 * Real.pi * ((T.sign : ℤ) * ((T.sign : ℤ) * (θ / (2 * Real.pi) - T.slope * t)) +
      T.slope * t) = _
    rw [← mul_assoc, h4, one_mul, sub_add_cancel, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simp

end SurfaceNeck

/-- **Tori over the core of a band**: an insertion where the map across a band is `-1` gives zero,
if the second map of the neck has an odd degree on the core. -/
theorem VanishesOnTori.place_dualMap_eq_zero {n : Counting} (hn : IsInvariant n)
    (h : VanishesOnTori n) {K : SurfaceNeck} {e : ℝ × ℝ → K} {m : ℤ} (he : IsAnnularBand (𝓡 2) e)
    (hm : Odd m) (hd : HasDegree K.right (fun t => e (t, 0)) m) {X : TwistedSpace}
    (hX : X.IsConnected) {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    (hv : K.slab.IsAngle fun x => (dualMap e (K.base x).2 : ℂ)) {a b : ℝ}
    (hab : 0 < a ∧ a < b ∧ b < 1) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlf : (K.slab.map hk).IsFree l a b) :
    n X ((K.slab.map hk).place (hv.map hk) hab :: l) = 0 := by
  obtain ⟨c, hc⟩ := exists_hasDegree (f := K.left) (c := fun t => e (t, 0))
    (K.contMDiff_left.continuous.comp (he.contMDiff.continuous.comp (by fun_prop)))
    (fun t => K.norm_left _) fun t => he.periodic t 0
  obtain ⟨T, rfl, -⟩ := K.exists_tube he (a := -c) (by rwa [neg_neg]) hm hd
  obtain ⟨j, hj, hj1⟩ := T.exists_isPart
  exact h.place_eq_zero hn (E := fun p => (dualMap T.band p.2 : ℂ)) hv hj hj1 hX hk hab hl hlf

end FurtherProofs.PropertyP
