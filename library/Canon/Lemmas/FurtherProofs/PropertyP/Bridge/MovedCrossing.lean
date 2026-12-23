/-
The holes in a ring of a cylinder are moved.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleShift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingTurn

/-!
# Moving the holes in a ring of a cylinder

A motion of the ring gives an isotopy of every cylinder which contains the ring.

## Main result

* `FurtherProofs.PropertyP.HoledCylinder.IsRing.exists_moved`: the holes are moved.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.HoledCylinder

variable {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {f g : ℂ × ℂ → ℂ} {F G W : ℝ × C → ℂ}
  {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
  {hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region} {K : Set (ℝ × C)}

private theorem IsEqualOff.mem_part_iff (h : (C.withHole F hF).IsEqualOff G K) {p : ℝ × C}
    (hp : p ∉ K) : p ∈ (C.withHole G hG).part ↔ p ∈ (C.withHole F hF).part :=
  and_congr_right fun hpC => (h.hole_eq_zero hpC hp).not

theorem IsEqualOff.symm (h : (C.withHole F hF).IsEqualOff G K)
    (hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region) :
    (C.withHole G hG).IsEqualOff F K where
  hole_eq_zero hp hpK := (h.hole_eq_zero hp hpK).symm
  exists_root := by
    obtain ⟨r, hr, hr'⟩ := h.exists_root
    have h1 : ∀ p, p ∈ (C.withHole F hF).part → p ∉ K → r p ≠ 0 := fun p hp hpK h1 => by
      have h2 := hr' p ⟨hp, hpK⟩
      rw [h1] at h2
      exact hp.2 ((h.hole_eq_zero hp.1 hpK).1 (h2.trans (by ring)))
    refine ⟨fun p => (r p)⁻¹, (hr.inv₀ fun p hp => h1 p hp.1 hp.2).mono fun p hp =>
      ⟨(h.mem_part_iff hp.2).1 hp.1, hp.2⟩, fun p hp => ?_⟩
    have h3 := (h.mem_part_iff hp.2).1 hp.1
    have h2 : G p = r p ^ 2 * F p := hr' p ⟨h3, hp.2⟩
    show F p = (r p)⁻¹ ^ 2 * G p
    rw [h2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (h1 p h3 hp.2), one_pow, one_mul]

theorem IsEqualOff.trans (h : (C.withHole F hF).IsEqualOff G K)
    (h' : (C.withHole G hG).IsEqualOff W K) : (C.withHole F hF).IsEqualOff W K where
  hole_eq_zero hp hpK := (h'.hole_eq_zero hp hpK).trans (h.hole_eq_zero hp hpK)
  exists_root := by
    obtain ⟨r, hr, hr'⟩ := h.exists_root
    obtain ⟨s, hs, hs'⟩ := h'.exists_root
    have h1 : ∀ p, p ∈ (C.withHole F hF).part → p ∉ K → p ∈ (C.withHole G hG).part :=
      fun p hp hpK => (h.mem_part_iff hpK).2 hp
    refine ⟨fun p => s p * r p, (hs.mono fun p hp => ⟨h1 p hp.1 hp.2, hp.2⟩).mul hr, fun p hp =>
      (hs' p ⟨h1 p hp.1 hp.2, hp.2⟩).trans ?_⟩
    have h2 : G p = r p ^ 2 * F p := hr' p hp
    show s p ^ 2 * G p = (s p * r p) ^ 2 * F p
    rw [h2]
    ring

/-- **The holes in a ring are moved.** -/
theorem IsRing.exists_moved (h : (C.withHole F hF).IsRing κ f) {Θ : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΘ : IsRingMotion f g Θ) (hK : κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 4} ⊆ K) :
    ∃ (G : ℝ × C → ℂ) (hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region),
      (C.withHole G hG).IsRing κ g ∧
      (C.withHole F hF).IsEqualOff G (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}) ∧
      (∃ m : (C.withHole G hG).piece → (C.withHole F hF).piece, IsShift K m) ∧
      ∃ m : (C.withHole F hF).piece → (C.withHole G hG).piece, IsShift K m := by
  obtain ⟨Ω, hΩ, hΘΩ⟩ := hΘ.isSupportedFamily.exists_inverse
  have h23 : ring 2 ⊆ ring 3 := ring_mono zero_le_two (by norm_num)
  have hκ : ∀ q ∈ ring 3, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ q := fun q hq =>
    h.isLocalDiffeomorphAt hq
  let θ : (ℝ → ℂ × ℂ → ℂ × ℂ) → ℝ × (ℝ × C) → ℝ × C := fun Θ p =>
    implantOn κ (ring 3) (Θ p.1) p.2
  have hθ : ∀ {Θ}, IsSupportedFamily (ring 2) Θ →
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓘(ℝ).prod (𝓡 3)) ∞ (θ Θ) := fun {Θ} hΘ => by
    obtain ⟨h1, h2, h3, L, hL, hL2, hΘL⟩ := id hΘ
    exact contMDiff_implantOn (h := Function.uncurry Θ) (isOpen_ring 3) hκ h.injOn hL
      (hL2.trans h23) h1 hΘL fun t q hq => (hΘ.mono h23).mapsTo t hq
  have hθq : ∀ Θ t, ∀ q ∈ ring 3, θ Θ (t, κ q) = κ (Θ t q) := fun Θ t q hq =>
    implantOn_apply h.injOn _ hq
  have hθn : ∀ Θ t, ∀ p ∉ κ '' ring 3, θ Θ (t, p) = p := fun Θ t p hp => implantOn_of_notMem _ hp
  have hθ0 : ∀ {Θ}, IsSupportedFamily (ring 2) Θ → ∀ p, θ Θ (0, p) = p := fun {Θ} hΘ p =>
    implantOn_of_notMem_image (C := ∅) h.injOn (fun q _ => hΘ.2.1 q) fun ⟨_, hq, _⟩ => hq
  have hinv : ∀ {Θ Ω}, IsSupportedFamily (ring 2) Θ → (∀ t q, Ω t (Θ t q) = q) →
      ∀ t p, θ Ω (t, θ Θ (t, p)) = p := fun {Θ Ω} hΘ hΩ t p => by
    by_cases hp : p ∈ κ '' ring 3
    · obtain ⟨q, hq, rfl⟩ := hp
      rw [hθq Θ t q hq, hθq Ω t _ ((hΘ.mono h23).mapsTo t hq), hΩ]
    · rw [hθn Θ t p hp, hθn Ω t p hp]
  have hreg : ∀ {Θ}, IsSupportedFamily (ring 2) Θ → ∀ t p, θ Θ (t, p) ∈ C.region ↔ p ∈ C.region :=
    fun {Θ} hΘ t p => by
      by_cases hp : p ∈ κ '' ring 3
      · obtain ⟨q, hq, rfl⟩ := hp
        rw [hθq Θ t q hq]
        exact iff_of_true (h.mapsTo ((hΘ.mono h23).mapsTo t hq)) (h.mapsTo hq)
      · rw [hθn Θ t p hp]
  have hθK : ∀ {Θ}, IsSupportedFamily (ring 2) Θ → ∀ t, ∀ p ∉ K, θ Θ (t, p) = p :=
    fun {Θ} hΘ t p hpK => by
      by_cases hp : p ∈ κ '' ring 3
      · obtain ⟨q, hq, rfl⟩ := hp
        rw [hθq Θ t q hq, hΘ.eq_of_notMem t fun hq2 => hpK (hK ⟨q, ⟨hq.1, ?_⟩, rfl⟩)]
        exact (hq2.2.trans_le (by norm_num)).le
      · exact hθn Θ t p hp
  have hΘ2 := hΘ.isSupportedFamily
  have hF0 : ∀ t, ∀ p ∉ κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}, F (θ Θ (t, p)) = 0 ↔ F p = 0 :=
    fun t p hpK => by
      by_cases hp : p ∈ κ '' ring 3
      · obtain ⟨q, hq, rfl⟩ := hp
        rw [hθq Θ t q hq]
        exact (h.hole_eq_zero ((hΘ2.mono h23).mapsTo t hq)).trans ((hΘ.eq_zero_iff hq (not_le.1
          fun h2 => hpK ⟨q, ⟨hq.1, h2⟩, rfl⟩)).trans (h.hole_eq_zero hq).symm)
      · rw [hθn Θ t p hp]
  have hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => F (θ Θ (1, p))) C.region :=
    hF.comp ((hθ hΘ2).comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn fun p hp =>
      (hreg hΘ2 1 p).2 hp
  refine ⟨_, hG, h.withHole (hΘ2.contDiff 1).continuous.continuousOn ((hΘ2.mono h23).mapsTo 1) hG
    (fun q hq => congrArg F (hθq Θ 1 q hq)) (fun q hq => hΘ.apply_one_eq_zero_iff hq)
    hΘ.isSquareTimes, ⟨fun {p} hp hpK => ?_, ?_⟩,
    exists_isShift (hθ hΘ2) (hθ hΩ) (hθ0 hΘ2) (hinv hΘ2 fun t q => (hΘΩ t q).1)
      (hinv hΩ fun t q => (hΘΩ t q).2) (hreg hΘ2 1) (hθK hΘ2 1) fun p _ => rfl,
    exists_isShift (hθ hΩ) (hθ hΘ2) (hθ0 hΩ) (hinv hΩ fun t q => (hΘΩ t q).2)
      (hinv hΘ2 fun t q => (hΘΩ t q).1) (hreg hΩ 1) (hθK hΩ 1) fun p _ => congrArg F
        (hinv hΩ (fun t q => (hΘΩ t q).2) 1 p)⟩
  · exact hF0 1 p hpK
  · let U : Set (ℝ × C) := {p | p ∈ C.region ∧ F p ≠ 0} \ κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}
    obtain ⟨r, hr, hr'⟩ := IsSquareTimes.of_homotopy (U := U) (K := fun q => F (θ Θ q))
      (hF.continuousOn.comp (hθ hΘ2).continuous.continuousOn fun q hq =>
        (hreg hΘ2 q.1 q.2).2 hq.2.1.1) fun t _ p hp => (hF0 t p hp.2).not.2 hp.1.2
    exact ⟨r, hr, fun p hp => (hr' p hp).2.trans
      (congrArg (fun p' => r p ^ 2 * F p') (hθ0 hΘ2 p))⟩

end FurtherProofs.PropertyP.HoledCylinder
