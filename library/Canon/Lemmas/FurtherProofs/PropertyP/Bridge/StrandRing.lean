/-
The part of the ring over the region between two strands.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.RadialShell
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRegion

/-!
# The region off the strands in the ring

The coordinates in which the zeros of `smoothHole` are straight strands give coordinates of the ring
by a circle and a region off two strands.

## Main definitions

* `FurtherProofs.PropertyP.strandPoint`: the point of the ring with an angle over a point of the
  ball.
* `FurtherProofs.PropertyP.IsStrandMap.region`: the part of the ring where the height of the
  region is in an open set.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The point of the ring with an angle over a point of the ball. -/
def pointOver (p : Circle × (ℝ × ℂ)) : ℂ × ℂ := (Real.exp p.2.1 * p.1, p.2.2)

theorem pointOver_ne_zero (p : Circle × (ℝ × ℂ)) : (pointOver p).1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)

theorem norm_pointOver (p : Circle × (ℝ × ℂ)) : ‖(pointOver p).1‖ = Real.exp p.2.1 := by
  rw [pointOver, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

@[simp] theorem ballPoint_pointOver (p : Circle × (ℝ × ℂ)) : ballPoint (pointOver p) = p.2 := by
  refine Prod.ext ?_ rfl
  show Real.log ‖(pointOver p).1‖ = p.2.1
  rw [norm_pointOver, Real.log_exp]

theorem injective_pointOver : Injective pointOver := fun p q h => by
  have h1 : p.2 = q.2 := by rw [← ballPoint_pointOver, h, ballPoint_pointOver]
  have h2 : (Real.exp p.2.1 * p.1 : ℂ) = Real.exp q.2.1 * q.1 := congrArg Prod.fst h
  rw [h1] at h2
  exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) h2))
    h1

theorem exists_pointOver_eq {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ∃ z : Circle, pointOver (z, ballPoint q) = q := by
  have h1 : (‖q.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)
  refine ⟨⟨q.1 / ‖q.1‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hq)])⟩,
    Prod.ext ?_ rfl⟩
  show (Real.exp (Real.log ‖q.1‖) : ℂ) * (q.1 / ‖q.1‖) = q.1
  rw [Real.exp_log (norm_pos_iff.2 hq), mul_div_cancel₀ _ h1]

theorem isLocalDiffeomorph_pointOver :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ pointOver := by
  have h1 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (shellMap 0 Real.exp) :=
    isLocalDiffeomorph_shellMap Real.contDiff_exp Real.exp_pos fun t => by
      rw [Real.deriv_exp]
      exact (Real.exp_pos t).ne'
  let T : (Circle × (ℝ × ℂ)) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ × ℂ),
      ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℂ)⟯ ((Circle × ℝ) × ℂ) :=
    { toEquiv := (Equiv.prodAssoc Circle ℝ ℂ).symm
      contMDiff_toFun := (contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd)).prodMk
        (contDiff_snd.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.fst.prodMk (contMDiff_fst.snd.prodMk_space contMDiff_snd) }
  have h2 : Prod.map (shellMap 0 Real.exp) (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) ∘ T = pointOver :=
    funext fun p => Prod.ext (zero_add _) rfl
  intro p
  have h3 := (T.isLocalDiffeomorph p).comp _ _ (IsLocalDiffeomorphAt.prodMap (h1 (p.1, p.2.1))
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2.2))
  rw [h2, ← modelWithCornersSelf_prod (E := ℂ), chartedSpaceSelf_prod] at h3
  exact h3

/-- The point of the ring with an angle over a point in the coordinates `F` of the ball. -/
def strandPoint (F : ℝ × ℂ → ℝ × ℂ) (p : Circle × (ℝ × ℂ)) : ℂ × ℂ := pointOver (p.1, F p.2)

theorem smoothHole_strandPoint (F : ℝ × ℂ → ℝ × ℂ) (p : Circle × (ℝ × ℂ)) :
    smoothHole (strandPoint F p) = smoothHole (Real.exp (F p.2).1, (F p.2).2) := by
  have h : ‖(Real.exp (F p.2).1 : ℂ)‖ = ‖(strandPoint F p).1‖ := by
    rw [strandPoint, norm_pointOver, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [smoothHole, smoothHole, ringBump, ringBump, h]
  rfl

namespace IsStrandMap

variable {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G)
include h

theorem isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ F := fun p =>
  ⟨{ toFun := F
     invFun := G
     source := univ
     target := {q | q.1 ^ 2 + ‖q.2‖ ^ 2 < 4}
     map_source' := fun q _ => h.lt_four q
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun q _ => h.left_inv q
     right_inv' := fun q hq => h.right_inv q hq
     open_source := isOpen_univ
     open_target := isOpen_lt (by fun_prop) continuous_const
     contMDiffOn_toFun := h.contDiff.contMDiff.contMDiffOn
     contMDiffOn_invFun := h.contDiffOn_symm.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩

theorem isLocalDiffeomorph_strandPoint :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (strandPoint F) := fun p =>
  (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1)
    (h.isLocalDiffeomorph p.2)).comp _ _ (isLocalDiffeomorph_pointOver (p.1, F p.2))

theorem injective_strandPoint : Injective (strandPoint F) := fun p q hpq => by
  have h1 := Prod.ext_iff.1 (injective_pointOver hpq)
  exact Prod.ext h1.1 (LeftInverse.injective h.left_inv h1.2)

theorem symm_ballPoint_strandPoint (p : Circle × (ℝ × ℂ)) :
    G (ballPoint (strandPoint F p)) = p.2 := by
  rw [strandPoint, ballPoint_pointOver, h.left_inv]

theorem ringHeight_strandPoint_lt (p : Circle × (ℝ × ℂ)) : ringHeight (strandPoint F p) < 4 := by
  show (ballPoint (strandPoint F p)).1 ^ 2 + ‖(ballPoint (strandPoint F p)).2‖ ^ 2 < 4
  rw [strandPoint, ballPoint_pointOver]
  exact h.lt_four p.2

/-- The points in the inner part of the ring. -/
theorem exists_strandPoint_eq {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hq' : ringHeight q < 4) :
    ∃ z : Circle, strandPoint F (z, G (ballPoint q)) = q := by
  obtain ⟨z, hz⟩ := exists_pointOver_eq hq
  exact ⟨z, by rw [strandPoint, h.right_inv (ballPoint q) hq', hz]⟩

/-- The part of the ring where the height of the region is in an open set. -/
def region (c : ℝ) {s : Set ℝ} (hs : IsOpen s) : Opens (ℂ × ℂ) where
  carrier := strandPoint F '' {p | strandHeight c p.2 ∈ s}
  is_open' := h.isLocalDiffeomorph_strandPoint.isOpenMap _ (hs.preimage
    ((contDiff_strandHeight c).continuous.comp continuous_snd))

/-- The closure of the region is in the complement of the hole. -/
theorem strandPoint_mem_part {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) {p : Circle × (ℝ × ℂ)}
    (hp : 0 ≤ strandHeight c p.2) : strandPoint F p ∈ smoothRing.part := by
  refine ⟨⟨pointOver_ne_zero _, (h.ringHeight_strandPoint_lt p).trans (by norm_num)⟩, fun h0 => ?_⟩
  have h1 := ne_I_of_strandProfile_nonneg hc hc' (hp.trans (sub_le_self _ (sq_nonneg _)))
  have h2 := h.hole_div_mem p.2 h1.1 h1.2
  rw [← smoothHole_strandPoint, show smoothHole (strandPoint F p) = 0 from h0, zero_div] at h2
  exact Complex.zero_notMem_slitPlane h2

theorem region_le {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) {s : Set ℝ} (hs : IsOpen s)
    (hs0 : s ⊆ Ioi 0) : h.region c hs ≤ smoothRing.part := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.strandPoint_mem_part hc hc' (hs0 hp).le

theorem isLabelling_region {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) {s : Set ℝ} (hs : IsOpen s)
    (hs0 : s ⊆ Ioi 0) (m : ℕ) :
    IsLabelling 𝓘(ℝ, ℂ × ℂ) (smoothRing.label m) (h.region c hs) where
  contMDiffOn i := ((smoothRing.isLabelling m).contMDiffOn i).mono (h.region_le hc hc' hs hs0)
  ne_zero i w hw := (smoothRing.isLabelling m).ne_zero i w (h.region_le hc hc' hs hs0 hw)

end IsStrandMap

end FurtherProofs.PropertyP
