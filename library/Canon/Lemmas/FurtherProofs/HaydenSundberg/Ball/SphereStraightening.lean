/-
Diffeomorphisms of the four-ball that fix its boundary sphere.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.CollarTwist

/-!
# Straightening the boundary sphere

A diffeomorphism of the ball that carries one surface with boundary `K` to another restricts to a
symmetry of `K`.  If `K` has trivial symmetry group, the inverse of this symmetry is the end of a
path of symmetries.  Spread over a collar, where the second surface is the cone over `K`, the path
keeps this surface, and it makes the diffeomorphism the identity on the sphere.

## Main results

* `FurtherProofs.HaydenSundberg.exists_cone`: near the sphere the surface in the ball is a cone.
* `FurtherProofs.HaydenSundberg.exists_diffeomorph_fixing_sphere`: the sphere straightened.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Its unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}

/-- A bijection that keeps a set in both directions maps it onto itself. -/
private theorem image_eq_of_mapsTo (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) {B : Set E4} (h : MapsTo f B B)
    (h' : MapsTo f.symm B B) : f '' B = B :=
  h.image_subset.antisymm fun y hy => ⟨f.symm y, h' hy, f.apply_symm_apply y⟩

/-- **Near the sphere the surface in the ball is the cone over the link.** -/
theorem exists_cone (C : Knot.LinkCobordism L M) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ r : ℝ, 1 - ε < r → r ≤ 1 → ∀ p : S3,
      r • (p : E4) ∈ C.ballSurface ↔ p ∈ L.toSphere.carrier := by
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  refine ⟨min (ε / 2) (1 / 4), by positivity, by
    linarith [min_le_right (ε / 2) (1 / 4)], fun r h0 h1 p => ?_⟩
  have hr : 0 < r := by linarith [min_le_right (ε / 2) (1 / 4)]
  have ht : 2 * (1 - r) < ε := by linarith [min_le_left (ε / 2) (1 / 4)]
  have ht1 : 2 * (1 - r) ≤ 1 := by linarith [min_le_right (ε / 2) (1 / 4)]
  rw [Knot.Link.carrier_toSphere]
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht0, ht1⟩, e⟩
    have hn := congrArg norm e
    simp only at ht0 ht1
    rw [Knot.slabToBall, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      mul_one, mul_one, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr.le] at hn
    have hte : t = 2 * (1 - r) := by linarith
    refine ⟨x, ((hb t (hte ▸ ht)).1 x).1 hx, Subtype.ext ?_⟩
    rw [Knot.slabToBall, hn] at e
    exact smul_right_injective E4 hr.ne' e
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x, 2 * (1 - r)), ⟨((hb _ ht).1 x).2 hx, by simp only; linarith, ht1⟩, ?_⟩
    rw [Knot.slabToBall]
    congr 1
    simp only
    ring

/-- A diffeomorphism of space that keeps the ball, on the sphere. -/
theorem exists_sphereDiffeomorph (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hB : Φ '' closedBall 0 1 = closedBall 0 1) :
    ∃ h : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, ∀ p : S3, (h p : E4) = Φ p := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have hS : Φ '' sphere 0 1 = sphere 0 1 := by
    have h := Φ.toHomeomorph.image_frontier (closedBall (0 : E4) 1)
    rw [frontier_closedBall _ one_ne_zero] at h
    exact h.trans ((congrArg frontier hB).trans (frontier_closedBall _ one_ne_zero))
  have hm : ∀ p : S3, Φ p ∈ sphere (0 : E4) 1 := fun p => hS.subset ⟨p, p.2, rfl⟩
  have hm' : ∀ p : S3, Φ.symm p ∈ sphere (0 : E4) 1 := fun p => by
    obtain ⟨q, hq, e⟩ := hS.superset p.2
    rwa [← e, Φ.symm_apply_apply]
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun p : S3 => (⟨Φ p, hm p⟩ : S3) :=
    ((Φ.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere hm)
  have hs' : ContMDiff (𝓡 3) (𝓡 3) ∞ fun p : S3 => (⟨Φ.symm p, hm' p⟩ : S3) :=
    ((Φ.symm.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere hm')
  exact ⟨{
    toFun := fun p => ⟨Φ p, hm p⟩
    invFun := fun p => ⟨Φ.symm p, hm' p⟩
    left_inv := fun p => Subtype.ext (Φ.symm_apply_apply _)
    right_inv := fun p => Subtype.ext (Φ.apply_symm_apply _)
    contMDiff_toFun := hs
    contMDiff_invFun := hs' }, fun p => rfl⟩

/-- **The sphere straightened.**  If the boundary knot has trivial symmetry group, a diffeomorphism
that keeps the ball and carries one surface to another can be taken to fix the sphere. -/
theorem exists_diffeomorph_fixing_sphere {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} (hL : Knot.HasTrivialSymmetryGroup L.toSphere)
    {C C' : Knot.LinkCobordism L M} (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (h1 : ∀ x, 6 / 5 ≤ ‖x‖ → Φ x = x) (hB : Φ '' closedBall 0 1 = closedBall 0 1)
    (hΦ : Φ '' C.ballSurface = C'.ballSurface) :
    ∃ Φ' : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ x, 6 / 5 ≤ ‖x‖ → Φ' x = x) ∧ (∀ x, ‖x‖ = 1 → Φ' x = x) ∧
      Φ' '' closedBall 0 1 = closedBall 0 1 ∧ Φ' '' C.ballSurface = C'.ballSurface := by
  obtain ⟨h, hh⟩ := exists_sphereDiffeomorph Φ hB
  obtain ⟨ε, hε, hε1, hC⟩ := exists_cone C
  obtain ⟨ε', hε', hε1', hC'⟩ := exists_cone C'
  have hhK : h.symm '' L.toSphere.carrier = L.toSphere.carrier := by
    ext p
    have e : p ∈ h.symm '' L.toSphere.carrier ↔ h p ∈ L.toSphere.carrier :=
      ⟨fun ⟨q, hq, e⟩ => by rwa [← e, h.apply_symm_apply],
        fun hp => ⟨h p, hp, h.symm_apply_apply p⟩⟩
    have hp := hC 1 (by linarith) le_rfl p
    have hp' := hC' 1 (by linarith) le_rfl (h p)
    rw [one_smul] at hp hp'
    rw [e, ← hp', ← hp, hh, ← hΦ]
    exact ⟨fun ⟨x, hx, e⟩ => Φ.injective e ▸ hx, fun hx => ⟨_, hx, rfl⟩⟩
  obtain ⟨k, hk, hk0, hk1, hkK⟩ := hL h.symm hhK
  obtain ⟨Θ, hΘ, hΘ1, hΘs⟩ := exists_collarTwist hk (fun p => by rw [hk0]; rfl)
    (ε := min ε' (1 / 5)) (by positivity) (by linarith [min_le_left ε' (1 / 5)])
  have hmin := min_le_right ε' (1 / 5)
  have hmin' := min_le_left ε' (1 / 5)
  have hdir : ∀ x : E4, x ≠ 0 → ∃ p : S3, x = ‖x‖ • (p : E4) := fun x hx =>
    ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩, by simp [smul_smul, hx]⟩
  have hΘ' : ∀ x, min ε' (1 / 5) ≤ |‖x‖ - 1| → Θ.symm x = x := fun x hx => by
    conv_lhs => rw [← hΘ x hx]
    exact Θ.symm_apply_apply x
  have hΘn : ∀ x, ‖Θ x‖ = ‖x‖ ∧ ‖Θ.symm x‖ = ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : min ε' (1 / 5) ≤ |‖(0 : E4)‖ - 1| := by
        rw [norm_zero, zero_sub, abs_neg, abs_one]
        linarith
      rw [hΘ _ h0, hΘ' _ h0]
      exact ⟨rfl, rfl⟩
    · obtain ⟨p, hp⟩ := hdir x hx
      obtain ⟨s, e1, e2⟩ := hΘs ‖x‖ (norm_pos_iff.2 hx) p
      rw [← hp] at e1 e2
      rw [e1, e2]
      simp [norm_smul]
  have hle : ∀ x ∈ C'.ballSurface, ‖x‖ ≤ 1 := by
    rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    simp only at ht
    rw [Knot.slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hΘS : MapsTo Θ C'.ballSurface C'.ballSurface ∧
      MapsTo Θ.symm C'.ballSurface C'.ballSurface := by
    have key : ∀ x ∈ C'.ballSurface,
        Θ x ∈ C'.ballSurface ∧ Θ.symm x ∈ C'.ballSurface := fun x hx => by
      rcases le_or_gt (min ε' (1 / 5)) |‖x‖ - 1| with h | h
      · rw [hΘ _ h, hΘ' _ h]
        exact ⟨hx, hx⟩
      · have hx1 := hle x hx
        rw [abs_of_nonpos (by linarith)] at h
        have hx0 : 0 < ‖x‖ := by linarith
        obtain ⟨p, hp⟩ := hdir x (norm_pos_iff.1 hx0)
        obtain ⟨s, e1, e2⟩ := hΘs ‖x‖ hx0 p
        have hc := hC' ‖x‖ (by linarith) hx1
        have hpK : p ∈ L.toSphere.carrier := (hc p).1 (hp ▸ hx)
        rw [← hp] at e1 e2
        rw [e1, e2, hc, hc]
        refine ⟨(hkK s).subset ⟨p, hpK, rfl⟩, ?_⟩
        obtain ⟨q, hq, e⟩ := (hkK s).superset hpK
        rwa [← e, (k s).symm_apply_apply]
    exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  have hΘB : Θ '' closedBall 0 1 = closedBall 0 1 := image_eq_of_mapsTo Θ
    (fun x hx => by rw [mem_closedBall_zero_iff, (hΘn x).1]; exact mem_closedBall_zero_iff.1 hx)
    fun x hx => by rw [mem_closedBall_zero_iff, (hΘn x).2]; exact mem_closedBall_zero_iff.1 hx
  refine ⟨Φ.trans Θ, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · show Θ (Φ x) = x
    rw [h1 x hx]
    refine hΘ x (hmin.trans ?_)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · show Θ (Φ x) = x
    have e := hh ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    rw [← e, hΘ1, hk1, h.symm_apply_apply]
  · show Θ ∘ Φ '' _ = _
    rw [image_comp, hB, hΘB]
  · show Θ ∘ Φ '' _ = _
    rw [image_comp, hΦ, image_eq_of_mapsTo Θ hΘS.1 hΘS.2]

end FurtherProofs.HaydenSundberg

end
