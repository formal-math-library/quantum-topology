/-
The fans of a turned framing.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn

/-!
# Fans of a turned framing

A framing is turned at every point by a unit quaternion which depends continuously on the point.
A fan of a handlebody for the framing is one for the turned framing, if nothing is turned near the
base points and the turned first vector stays away from the opposite direction of the fan.

## Main results

* `FurtherProofs.KuperbergFramed.isFan_of_rotor`: the fan of the turned framing.
* `FurtherProofs.KuperbergFramed.isFan_congr`: a fan depends on the framing of the handlebody
  only.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan IsFanNear IsFanNear.congr fanVelocity planeVelocity)
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A turn by a unit quaternion keeps the length. -/
theorem norm_rotor {p : ℍ[ℝ]} (hp : Quaternion.normSq p = 1) (v : VecThree) :
    ‖rotor p v‖ = ‖v‖ := by
  have h1 := inner_rotor p v v
  rw [hp, one_pow, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The points of a closed half space are limits of points of the open one. -/
theorem neBot_nhdsWithin_half {ε : ℝ} (hε : ε ≠ 0) {x : VecThree} (hx : 0 ≤ ε * x 2) :
    (𝓝[{v : VecThree | 0 < ε * v 2}] x).NeBot := by
  have h1 : Tendsto (fun s : ℝ => x + s • EuclideanSpace.single 2 ε) (𝓝[>] 0) (𝓝 x) := by
    have h2 : Continuous fun s : ℝ => x + s • EuclideanSpace.single 2 ε := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_smul, add_zero] at h3
  refine (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩).neBot
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h4 : 0 < s * (ε * ε) := mul_pos hs (mul_self_pos.2 hε)
  have h5 : ε * (x + s • EuclideanSpace.single 2 ε : VecThree) 2 = ε * x 2 + s * (ε * ε) := by
    simp
    ring
  change 0 < ε * (x + s • EuclideanSpace.single 2 ε : VecThree) 2
  linarith

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {q : M → ℍ[ℝ]} {H S : Set M}
  {g : ℕ} {γ : Fin g → Circle → M} {ε : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- The velocity of a fan does not vanish. -/
theorem fanVelocity_ne_zero {v : EuclideanSpace ℝ (Fin 3)}
    (h : Function.Injective (mfderiv (𝓡 3) I Θ v)) : fanVelocity F Θ v ≠ 0 := fun h0 => by
  have h1 : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 :=
    h (((F (Θ v)).symm.map_eq_zero_iff.1 h0).trans (map_zero (mfderiv (𝓡 3) I Θ v)).symm)
  simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h1

/-- **A fan is one for the turned framing**, if near every point of the handlebody nothing is
turned, or at the point the first vector is not turned, or the turned first vector stays away from
the opposite of the fan. -/
theorem isFan_of_rotor (hF : IsFan F H S γ ε e Θ) (hε : ε ≠ 0) (hq : Continuous q)
    (hq1 : ∀ p, Quaternion.normSq (q p) = 1) (hG : ∀ p v, G p v = F p (rotor (q p) v))
    (hturn : ∀ p ∈ H, (∀ᶠ x in 𝓝 p, q x = 1) ∨ (∀ j, p ≠ γ j 1) ∧
      (rotor (q p) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∨
        ∃ κ < 1, ∀ᶠ x in 𝓝 p, ∀ v, 0 < ε * v 2 → Θ v = x → ε * inner ℝ (fanVelocity F Θ v)
          (rotor (q x) (EuclideanSpace.single 0 1)) ≤ κ * ‖fanVelocity F Θ v‖)) :
    IsFan G H S γ ε e Θ := by
  obtain ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, hopp, harr, hnear⟩ := hF
  have hstar : ∀ p, Quaternion.normSq (star (q p)) = 1 := fun p => by
    rw [Quaternion.normSq_star, hq1]
  have hsymm : ∀ p w, (G p).symm w = rotor (star (q p)) ((F p).symm w) := fun p w =>
    symm_apply_of_rotor (hq1 p) (hG p) w
  have hvel : ∀ v, fanVelocity G Θ v = rotor (star (q (Θ v))) (fanVelocity F Θ v) := fun v =>
    hsymm _ _
  have hzero : ∀ p (v : VecThree), rotor (star (q p)) v 0 =
      inner ℝ v (rotor (q p) (EuclideanSpace.single 0 1)) := fun p v => by
    rw [real_inner_comm, inner_rotor_left (hq1 p), EuclideanSpace.inner_single_left]
    simp
  have hone : ∀ {p : M}, q p = 1 → ∀ v, rotor (star (q p)) v = v := fun hp v => by
    rw [hp, star_one, rotor_one]
    rfl
  have hinner : ∀ p (u v : VecThree), inner ℝ (rotor (star (q p)) u) (rotor (star (q p)) v) =
      inner ℝ u v := fun p u v => by
    rw [inner_rotor, hstar, one_pow, one_mul]
  have hfix : ∀ {p : M}, rotor (q p) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 →
      ∀ v, rotor (star (q p)) v 0 = v 0 := fun hp v => by
    rw [hzero, hp, EuclideanSpace.inner_single_right]
    simp
  have hopen : ∀ v, 0 < ε * v 2 → Θ v ∈ H := fun v hv =>
    (hop.subset (mem_image_of_mem Θ hv)).1.1
  have hdisc : ∀ j, range (d j) ⊆ H := fun j => (hd j).2.1
  have hplane : ∀ x, x 2 = 0 → Θ x ∈ H := fun x hx => by
    rcases hpl (mem_image_of_mem Θ hx) with h1 | h1
    · exact h1.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      exact hdisc j hj
  have hbase : ∀ j, γ j 1 ∈ H := fun j => by
    rw [← (hd j).2.2.2.1 ⟨1, by simp⟩ 1 (by simp)]
    exact hdisc j ⟨_, rfl⟩
  refine ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, fun v hv => ?_, fun x hx hxγ => ?_,
    fun j => ?_⟩
  · rw [hvel, norm_rotor (hstar _)]
    rcases hturn (Θ v) (hopen v hv) with h1 | ⟨-, h1 | ⟨κ, hκ, h1⟩⟩
    · rw [hone h1.self_of_nhds]
      exact hopp v hv
    · rw [hfix h1]
      exact hopp v hv
    · rw [hzero]
      exact (h1.self_of_nhds v hv rfl).trans_lt (mul_lt_of_lt_one_left
        (norm_pos_iff.2 (fanVelocity_ne_zero (hbij v hv).1)) hκ)
  · obtain ⟨ν, hν, hν1, hcurve, hpv⟩ := harr x hx hxγ
    have hx0 : 0 ≤ ε * x 2 := by rw [hx, mul_zero]
    have hΘ : Tendsto Θ (𝓝[{v | 0 < ε * v 2}] x) (𝓝 (Θ x)) :=
      (hc x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < ε * v 2) => hv.le)
    have hrot : Continuous fun z : ℍ[ℝ] × VecThree => rotor (star z.1) z.2 :=
      (continuous_rotor.comp (continuous_star.comp continuous_fst)).clm_apply continuous_snd
    refine ⟨rotor (star (q (Θ x))) ν, ?_, ?_, fun c hc' hcS hc0 => ?_, fun hxS =>
      ⟨(hpv hxS).1, fun w r hw => (hpv hxS).2 w r ?_⟩⟩
    · refine ((hrot.tendsto (q (Θ x), ν)).comp
        (((hq.tendsto _).comp hΘ).prodMk_nhds hν)).congr fun v => ?_
      change rotor (star (q (Θ v))) (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) = _
      rw [hvel, norm_rotor (hstar _), map_smul]
    · rcases hturn (Θ x) (hplane x hx) with h1 | ⟨-, h1 | ⟨κ, hκ, h1⟩⟩
      · rwa [hone h1.self_of_nhds]
      · rwa [hfix h1]
      · rw [hzero]
        refine lt_of_le_of_lt ?_ hκ
        have hlim : Tendsto (fun v => ε * inner ℝ (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)
            (rotor (q (Θ v)) (EuclideanSpace.single 0 1))) (𝓝[{v | 0 < ε * v 2}] x)
            (𝓝 (ε * inner ℝ ν (rotor (q (Θ x)) (EuclideanSpace.single 0 1)))) :=
          (hν.inner ((((continuous_rotor.comp hq).clm_apply continuous_const).tendsto _).comp
            hΘ)).const_mul ε
        have := neBot_nhdsWithin_half hε hx0
        refine le_of_tendsto hlim ?_
        filter_upwards [hΘ.eventually h1, self_mem_nhdsWithin] with v hv hv0
        rw [real_inner_smul_left, mul_left_comm, inv_mul_le_iff₀
          (norm_pos_iff.2 (fanVelocity_ne_zero (hbij v hv0).1)), mul_comm _ κ]
        exact hv v hv0 rfl
    · exact (congrArg (inner ℝ _) (hsymm _ _)).trans ((hinner _ _ _).trans (hcurve c hc' hcS hc0))
    · have h1 : rotor (star (q (Θ x))) (planeVelocity F Θ x w) =
          rotor (star (q (Θ x))) (r • ν) := by
        rw [map_smul, ← hw]
        exact (hsymm _ _).symm
      have h2 := congrArg (rotor (q (Θ x))) h1
      rwa [← rotor_mul_apply, ← rotor_mul_apply, Quaternion.self_mul_star, hq1, Quaternion.coe_one,
        rotor_one] at h2
  · refine (hnear j).congr hc ?_
    rcases hturn (γ j 1) (hbase j) with h1 | ⟨h1, -⟩
    · filter_upwards [h1] with x hx
      refine LinearEquiv.ext fun v => ?_
      rw [hG, hx, rotor_one]
      rfl
    · exact absurd rfl (h1 j)

/-- **A fan depends on the framing of the handlebody only.** -/
theorem isFan_congr (hF : IsFan F H S γ ε e Θ) (hFG : ∀ p ∈ H, G p = F p) :
    IsFan G H S γ ε e Θ := by
  obtain ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, hopp, harr, hnear⟩ := hF
  have hopen : ∀ v, 0 < ε * v 2 → G (Θ v) = F (Θ v) := fun v hv =>
    hFG _ (hop.subset (mem_image_of_mem Θ hv)).1.1
  have hplane : ∀ x, x 2 = 0 → G (Θ x) = F (Θ x) := fun x hx => by
    rcases hpl (mem_image_of_mem Θ hx) with h1 | h1
    · exact hFG _ h1.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      exact hFG _ ((hd j).2.1 hj)
  have hvel : ∀ v, 0 < ε * v 2 → fanVelocity G Θ v = fanVelocity F Θ v := fun v hv => by
    rw [fanVelocity, hopen v hv]
    rfl
  refine ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, fun v hv => ?_, fun x hx hxγ => ?_,
    fun j => ?_⟩
  · rw [hvel v hv]
    exact hopp v hv
  · obtain ⟨ν, hν, hν1, hcurve, hpv⟩ := harr x hx hxγ
    refine ⟨ν, hν.congr' ?_, hν1, fun c hc' hcS hc0 => ?_, fun hxS => ⟨(hpv hxS).1, fun w r hw =>
      (hpv hxS).2 w r ?_⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hvel v hv]
    · rw [hplane x hx]
      exact hcurve c hc' hcS hc0
    · rwa [planeVelocity, hplane x hx] at hw
  · obtain ⟨f, hf, hf', hfd, hfan⟩ := hnear j
    refine ⟨f, hf, hf', hfd, fun x hx hxp => ?_⟩
    filter_upwards [hfan x hx hxp, self_mem_nhdsWithin] with v hv hv0
    have h1 : frameGradient G (f ^ 2) (Θ v) = frameGradient F (f ^ 2) (Θ v) := by
      funext i
      rw [frameGradient, frameGradient, hopen v hv0]
    rwa [h1, hvel v hv0]

end FurtherProofs.KuperbergFramed

end
