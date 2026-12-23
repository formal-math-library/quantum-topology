import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.Pushes

/-!
# The torus twist as a push

In a marking the torus twist `D = (x 1 x 2) ^ 6 = f² x 1 ^ 4` lifts to a triple that, filled,
moves nothing and carries the rim to its conjugate by a conjugate of the partner.  So if `D` is a
product of a push and a power of `x 1`, the push is the inverse of a conjugate of the relator,
and that conjugate commutes with the turn, as `D` and `x 1` do.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.exists_commute_flipWord_pushRelator`
-/

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {h : ℕ} {G M : Type*} [Group G] [Group M] {x : ℕ → G} {φ : G →* M}
  (Mk : TwistMarking (h + 1) x φ)

include Mk

/-- **The torus twist is a push.** If it lies among the pushes and the powers of the first twist,
then a conjugate of the relator of the pushes commutes with the turn. -/
theorem exists_commute_flipWord_pushRelator (R : Relations (h + 1) x)
    (hD : (x 1 * x 2) ^ 6 ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1)) :
    ∃ c ∈ pushGroup (h + 1) x, Commute (flipWord x) (c * pushRelator x h * c⁻¹) := by
  have hh : 2 ≤ h := by have := R.three_le; omega
  obtain ⟨b, hb, hle, hge, hbr⟩ := exists_pushHom x h
  obtain ⟨n, hn, k, hnk⟩ := R.exists_eq_of_mem_sup hD
  obtain ⟨d, rfl⟩ := hle hn
  obtain ⟨T, hT, h1, -, -, -, hsq, hrim⟩ := exists_turnTriple (h := h) (by omega)
  obtain ⟨m, hm⟩ := Mk.twist 1 (show 0 < h + 1 by omega) (by omega)
  obtain ⟨m', hm'⟩ := Mk.twist 2 (show 0 < h + 1 by omega) (by omega)
  have hTl : (flipWord x, T) ∈ Mk.lifts := Mk.mem_lifts hT (by
    rw [h1]
    refine ⟨mul_mem (mul_mem (mul_mem m' m) m) m', ?_⟩
    rw [flipWord, map_mul, map_mul, map_mul, ← hm, ← hm', ← map_mul, ← map_mul, ← map_mul]
    rfl)
  obtain ⟨t, hp⟩ := Mk.exists_word_lift hb hh d
  obtain ⟨s, hs, hs1, -⟩ := Mk.exists_rim_lift (k - 4)
  obtain ⟨hf1, hf2⟩ := R.flipWord_one
  set f := flipWord x
  have hword : φ (b d * x 1 ^ (k - 4) * (f * f)⁻¹) = 1 := by
    have e : b d * x 1 ^ (k - 4) = f * f := by
      rw [zpow_sub, ← mul_assoc, ← hnk, ← hf2, show x 1 ^ (4 : ℤ) = x 1 * x 1 * (x 1 * x 1) by
        simp [zpow_ofNat, pow_succ, mul_assoc]]
      group
    rw [e, mul_inv_cancel, map_one]
  obtain ⟨e, N, hen, -⟩ := Mk.exists_eq_conjTriple (by omega)
    (mul_mem (mul_mem hp.1 hs) (inv_mem (mul_mem hTl hTl))) hword
  set Q := e * rimLoop h ^ N
  have hact : ∀ z, t.2.1 z = Q * T.2.1 (T.2.1 z) * Q⁻¹ := fun z => by
    have this : (t.2.1 * s.2.1 * (T.2.1 * T.2.1)⁻¹) (T.2.1 (T.2.1 z)) =
        MulAut.conj Q (T.2.1 (T.2.1 z)) := DFunLike.congr_fun hen _
    simpa [hs1, MulAut.inv_def] using this
  set q := (cutTail h ((puncturedTuple h).s 0))⁻¹ * partnerLoop h *
    cutTail h ((puncturedTuple h).s 0) with hq
  -- the conjugating element is a power of the rim times the inverse of `q`
  have hQq : Commute (Q * q) (rimLoop h) := mul_inv_eq_iff_eq_mul.1 (by
    have e := (hact (rimLoop h)).symm.trans hp.2.1
    rw [hrim] at e
    exact (by group : Q * q * rimLoop h * (Q * q)⁻¹ = Q * (q * rimLoop h * q⁻¹) * Q⁻¹).trans e)
  obtain ⟨a, ha⟩ := mem_zpowers_of_commute_rim (g := h + 1) (k := 0) (by omega) (by omega)
    (c := cutHom h (Q * q)) (by simpa using hQq.map (cutHom h))
  have hQa : Q * q = rimLoop h ^ a :=
    cutHom_injective (by rw [map_zpow, cutHom_rimLoop]; exact ha.symm)
  set u := ((puncturedTuple h).s 0)⁻¹ with hu
  have hd : d = u * (puncturedRelator h)⁻¹ * u⁻¹ := by
    have hcent : ∀ w, Commute (u * puncturedRelator h * u⁻¹ * d) w := fun w => by
      have e1 := hp.2.2 (cutTail h w)
      rw [hact, eq_mul_inv_iff_mul_eq.2 hQa] at e1
      simp only [hq, map_mul, map_inv, map_zpow, hsq, fillHom_rimLoop, one_zpow, one_mul,
        fillHom_cutTail, fillHom_partnerLoop] at e1
      calc u * puncturedRelator h * u⁻¹ * d * w
          = u * puncturedRelator h * u⁻¹ * (d * w * d⁻¹) * d := by group
        _ = w * (u * puncturedRelator h * u⁻¹ * d) := by rw [← e1, hu]; group
    have h1' : u * puncturedRelator h * u⁻¹ * d = 1 := by
      apply Function.LeftInverse.injective (g := fillHom h) (f := cutTail h) fillHom_cutTail
      apply cutHom_injective
      rw [map_one, map_one]
      have hx : ∀ j, j < h → Commute (cutHom h (cutTail h (u * puncturedRelator h * u⁻¹ * d)))
          ((universalTuple (h + 1)).x (j + 1)) := fun j hj => by
        rw [← (cutHom_cutTail_tuple hj).1]
        exact ((hcent _).map (cutTail h)).map (cutHom h)
      exact eq_one_of_commute_rims (g := h + 1) (i := 1) (j := 2) (by omega) (by omega) (by omega)
        (by omega) (hx 0 (by omega)) (hx 1 (by omega))
    rw [eq_inv_of_mul_eq_one_right h1']
    group
  refine ⟨b u, hge ⟨u, rfl⟩, ?_⟩
  have hc : b u * pushRelator x h * (b u)⁻¹ = (b d)⁻¹ := by
    rw [hd, ← hbr, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    group
  rw [hc]
  have hfD : Commute f ((x 1 * x 2) ^ 6) := by
    rw [← hf2]
    exact ((Commute.refl f).mul_right (Commute.refl f)).mul_right
      ((hf1.mul_right hf1).mul_right (hf1.mul_right hf1))
  have : Commute f (b d) := by
    rw [show b d = (x 1 * x 2) ^ 6 * (x 1 ^ k)⁻¹ by rw [hnk, mul_inv_cancel_right]]
    exact hfD.mul_right (hf1.zpow_right k).inv_right
  exact this.inv_right

end FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking
