/-
The mean of two framings of the 3-sphere which its Heegaard diagram of genus zero presents.
-/
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Lemmas.Kuperberg.PresentedSphere
import Canon.Lemmas.Kuperberg.RightPartner

/-!
# The presented mean of two framings of the 3-sphere

* `Kuperberg.IsPresentedFraming.isSingularBall_sphere`: the combing `p ↦ p i` of the equator of the
  3-sphere has its zeros in the unit ball of `Kuperberg.equatorChart`.
* `Kuperberg.IsPresentedFraming.exists_quatFrame`: the left-invariant frame of the 3-sphere is the
  first framing of a presented mean.
-/

open Metric
open scoped Manifold ContDiff

namespace Kuperberg.IsPresentedFraming

variable (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The unit ball of `Kuperberg.equatorChart` holds the zeros of the combing of the equator. -/
theorem isSingularBall_sphere :
    IsSingularBall (I := 𝓡 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β
      equatorChart := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := -(EuclideanSpace.proj (0 : Fin 4)) with hl
  have hgrad : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 3),
      frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l (q : EuclideanSpace ℝ (Fin 4))) p i =
          (p : EuclideanSpace ℝ (Fin 4)) i.succ := frameGradient_quatFrame_neg_proj_zero
  have h0 (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hp : l (p : EuclideanSpace ℝ (Fin 4)) = 0) : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    neg_eq_zero.1 hp
  refine ⟨fun q => l (q : EuclideanSpace ℝ (Fin 4)), l.contMDiff.comp contMDiff_coe_sphere, ?_, ?_,
    fun p hp => ?_, fun p hp hz => .inr (.inr ?_)⟩
  · ext p
    simp [hl, EuclideanSpace.inner_single_right]
  · ext p
    simp [hl, EuclideanSpace.inner_single_right]
  · by_contra! hcon
    simp only [hgrad] at hcon
    have hsq := Manifold.sum_sq_of_mem_sphere_fin_four p
    have h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = 0 := hcon 0
    have h2 : (p : EuclideanSpace ℝ (Fin 4)) 2 = 0 := hcon 1
    have h3 : (p : EuclideanSpace ℝ (Fin 4)) 3 = 0 := hcon 2
    rw [h0 p hp, h1, h2, h3] at hsq
    norm_num at hsq
  · obtain ⟨h1, h2⟩ := hz
    rw [hgrad] at h1 h2
    obtain ⟨v, -, hv, hvp⟩ := exists_equatorChart_eq p (h0 p hp) h1 h2
    exact ⟨v, mem_closedBall_zero_iff.2 hv.le, hvp⟩

/-- The diagram of genus zero of the 3-sphere on the two hemispheres presents a mean whose first
framing is the left-invariant frame. -/
theorem exists_quatFrame :
    ∃ G, IsPresentedFraming (Manifold.sphereOrientation 3) Manifold.quatFrame G
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β := by
  have hc := isFramedHeegaardCode_sphere α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  have h := isPresentedIn_sphere α β
  obtain ⟨G, hG⟩ := exists_rightPartner hc.1 h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.1
  exact ⟨G, hc.1, hG.1, ⟨0, _, _, _, _, hc⟩, equatorChart, isSingularBall_sphere α β, h, hG⟩

end Kuperberg.IsPresentedFraming
