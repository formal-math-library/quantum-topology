/-
The part of the two solid tori away from the fibre along which they are twisted.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Regluing

/-!
# The glued manifold away from the fibre

Away from the fibre over `(0, -1, 0)` the two inclusions of the two solid tori are one map, and it
carries the first framing of the product of the 2-sphere and the circle to the framing of the glued
manifold.

## Main results

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.IsRegluing.exists_inclusion`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Kuperberg Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The points away from the fibre over `(0, -1, 0)`. -/
def farPart : Set Space := {p | -(19 / 20) < (p.1 : EuclideanSpace ℝ (Fin 3)) 1}

theorem isOpen_farPart : IsOpen farPart := isOpen_lt continuous_const
  ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp (continuous_subtype_val.comp continuous_fst))

variable {G f : ℝ → ℝ} {p : Space}

/-- Away from the fibre the twist is the identity. -/
theorem twist_of_mem_farPart (h : IsTwist G) (hp : p ∈ farPart)
    (hp' : |height p| < 1 / 6) : twist G p = p := by
  rcases le_or_gt 0 ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) with h1 | h1
  · exact if_neg h1.not_gt
  · refine twist_of_exp_eq_one (h.exp_eq_one _ ?_)
    have h2 := sum_sq_of_norm (mem_sphere_zero_iff_norm.1 p.1.2)
    have h3 : ((p.1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 < (1 / 6) ^ 2 :=
      sq_lt_sq' (abs_lt.1 hp').1 (abs_lt.1 hp').2
    have h4 : ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 < (19 / 20) ^ 2 :=
      sq_lt_sq' hp (by linarith)
    refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_)
    rw [sq_abs]
    linarith

variable {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : Space → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- **Away from the fibre the two inclusions are one map**, which carries the first framing to the
framing of the glued manifold. -/
theorem IsRegluing.exists_inclusion (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwist G) :
    ∃ J : Space → N.carrier, (∀ p ∈ farPart, IsLocalDiffeomorphAt model (𝓡 3) ∞ J p) ∧
      InjOn J farPart ∧ (∀ p ∈ farPart, orientation.PreservesAt N.orientation J p) ∧
      (∀ p ∈ farPart, ∀ v, F (J p) v = mfderiv model (𝓡 3) J p (frame p v)) ∧
      (∀ p ∈ farPart, k (J p) = height p) ∧ (∀ p ∈ farPart, height p ≤ 0 → J p = j₁ p) ∧
      ∀ p ∈ farPart, 0 ≤ height p → J p = j₂ p := by
  have hU := isOpen_farPart
  have heq : ∀ p ∈ farPart, |height p| < 1 / 6 → j₂ p = j₁ p := fun p hp hp' => by
    rw [H.snd_eq p hp', twist_of_mem_farPart h hp hp']
  have hframe : ∀ g : ℝ → ℝ, ∀ p ∈ farPart, frameOf (direct g) p = frame p := fun g p hp =>
    frameOf_eq (direct_of_ge (le_of_lt hp))
  classical
  let J : Space → N.carrier := fun p => if height p ≤ 0 then j₁ p else j₂ p
  have hJ₁ : ∀ p ∈ farPart, height p < 1 / 6 → J p = j₁ p := fun p hp hp' => by
    by_cases h : height p ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (heq p hp (abs_lt.2 ⟨by linarith, hp'⟩))
  have hJ₂ : ∀ p ∈ farPart, -(1 / 6) < height p → J p = j₂ p := fun p hp hp' => by
    by_cases h : height p ≤ 0
    · exact (if_pos h).trans (heq p hp (abs_lt.2 ⟨hp', by linarith⟩)).symm
    · exact if_neg h
  have hc := contMDiff_height.continuous
  have hE₁ : ∀ p ∈ farPart, height p < 1 / 6 → j₁ =ᶠ[𝓝 p] J := fun p hp hp' => by
    filter_upwards [hU.mem_nhds hp, (isOpen_lt hc continuous_const).mem_nhds hp'] with z hz hz'
    exact (hJ₁ z hz hz').symm
  have hE₂ : ∀ p ∈ farPart, -(1 / 6) < height p → j₂ =ᶠ[𝓝 p] J := fun p hp hp' => by
    filter_upwards [hU.mem_nhds hp, (isOpen_lt continuous_const hc).mem_nhds hp'] with z hz hz'
    exact (hJ₂ z hz hz').symm
  have hcases : ∀ p, height p < 1 / 6 ∨ -(1 / 6) < height p := fun p => by
    rcases lt_or_ge (height p) (1 / 6) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  have hk : ∀ p ∈ farPart, k (J p) = height p := fun p hp => by
    rcases hcases p with h | h
    · rw [hJ₁ p hp h, H.apply_fst p h]
    · rw [hJ₂ p hp h, H.apply_snd p h]
  refine ⟨J, fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_, fun p hp v => ?_, hk,
    fun p hp h => hJ₁ p hp (by linarith), fun p hp h => hJ₂ p hp (by linarith)⟩
  · rcases hcases p with h | h
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (H.isLocalDiffeomorphAt_fst p h)
        (hE₁ p hp h)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (H.isLocalDiffeomorphAt_snd p h)
        (hE₂ p hp h)
  · have hlev : height p = height q := by rw [← hk p hp, ← hk q hq, hpq]
    rcases hcases p with h | h
    · have h' : height q < 1 / 6 := hlev ▸ h
      rw [hJ₁ p hp h, hJ₁ q hq h'] at hpq
      exact H.injOn_fst h h' hpq
    · have h' : -(1 / 6) < height q := hlev ▸ h
      rw [hJ₂ p hp h, hJ₂ q hq h'] at hpq
      exact H.injOn_snd h h' hpq
  · rcases hcases p with h | h
    · exact (H.preservesAt_fst p h).congr_of_eventuallyEq (hE₁ p hp h)
    · exact (H.preservesAt_snd p h).congr_of_eventuallyEq (hE₂ p hp h)
  · have h1 : ∀ q q' : N.carrier, q = q' →
        ((F q v : TangentSpace (𝓡 3) q) : EuclideanSpace ℝ (Fin 3)) =
          (F q' v : TangentSpace (𝓡 3) q') := by
      rintro q _ rfl
      rfl
    rcases hcases p with h | h
    · have h3 := H.frame_fst p h v
      rw [hframe _ p hp] at h3
      exact (h1 _ _ (hJ₁ p hp h)).trans (h3.trans
        (DFunLike.congr_fun (hE₁ p hp h).mfderiv_eq (frame p v)))
    · have h3 := H.frame_snd p h v
      rw [hframe _ p hp] at h3
      exact (h1 _ _ (hJ₂ p hp h)).trans (h3.trans
        (DFunLike.congr_fun (hE₂ p hp h).mfderiv_eq (frame p v)))

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
