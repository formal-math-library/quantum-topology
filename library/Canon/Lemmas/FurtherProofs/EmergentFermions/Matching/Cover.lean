import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Recovery

/-!
# Supergroups as quotients of double covers

Let a group `K` with a central involution carry the data of a cocycle on a supergroup. A double
cover of `K` with bits whose coboundary is the twist of the cocycle maps to the supergroup.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {G K : Type} [Group G] [Group K] {c : CentralInvolution K} {S : FiniteSupergroup.{0}}
  {z : Supersimplex S.carrier} {p : K → S.carrier}

namespace IsInvariant

variable (hz : IsInvariant (move S) z)
include hz

/-- The bit of an element and its coset determine it. -/
theorem eq_of_congruent {a b : S.carrier} (h : (superInvolution S).Congruent a b)
    (h' : z.parity a 1 = z.parity b 1) : a = b := by
  obtain ⟨e, rfl⟩ := h
  rw [hz.parity_shift, add_eq_left] at h'
  rw [h', CentralInvolution.shift_zero]

theorem twist_congr {a b d a' b' d' : S.carrier} (h₁ : (superInvolution S).Congruent a a')
    (h₂ : (superInvolution S).Congruent b b') (h₃ : (superInvolution S).Congruent d d') :
    twist z.parity a b d = twist z.parity a' b' d' := by
  obtain ⟨f, hf⟩ := hz.exists_pullback_eq (u := ![a, b, d]) (v := ![a', b', d']) fun i => by
    fin_cases i
    exacts [h₁, h₂, h₃]
  refine (congrArg (fun y => twist y.parity 0 1 2) hf).trans ?_
  exact congrFun (congrFun (congrFun (twist_add _ f) 0) 1) 2

/-- **A double cover with bits maps to the supergroup.** -/
theorem exists_hom (h₁ : z.parity 1 1 = 0) (hp : IsIsoModulo c (superInvolution S) p)
    {π : G →* K} (hπ : Function.Surjective π) {c' u : CentralInvolution G}
    (hc : π c'.elt = c.elt) (hu : ∀ g, π g = 1 ↔ g = 1 ∨ g = u.elt) {b : G → ZMod 2}
    (hb : ∀ g h, b (g * h) = b g + b h + twist (pullback p z).parity (π (g * h)) (π h) 1)
    (hbu : b u.elt = 1) (hbc : b c'.elt = 0) :
    ∃ φ : G →* S.carrier, Function.Surjective φ ∧ φ u.elt = S.parity ∧
      (∀ g h, φ g = φ h → c'.Congruent g h) ∧
        ∀ g, (superInvolution S).Congruent (φ g) (p (π g)) := by
  let φ (g : G) : S.carrier := (superInvolution S).shift (b g + z.parity (p (π g)) 1) (p (π g))
  have h2 (g) : (superInvolution S).Congruent (φ g) (p (π g)) := .shift _ _
  have h3 (g) : z.parity (φ g) 1 = b g := by
    rw [hz.parity_shift, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h4 : (superInvolution S).Congruent (p 1) 1 := hp.congruent_one
  have hu' : π u.elt = 1 := (hu _).2 (.inr rfl)
  have h5 (g h : G) : b (g * h) = z.parity (φ g * φ h) 1 := by
    have h5 := hz.parity_mul (p := fun a => a) (q := fun a => a) (fun _ => .of_eq rfl) (φ g) (φ h)
    have h6 : twist z.parity (φ g * φ h) (φ h) 1 =
        twist z.parity (p (π (g * h))) (p (π h)) (p 1) := by
      refine hz.twist_congr (((h2 g).mul (h2 h)).trans ?_) (h2 h) h4.symm
      rw [map_mul]
      exact (hp.map_mul _ _).symm
    have h7 : (2 : ZMod 2) = 0 := rfl
    have h8 := hb g h
    change _ = _ + _ + twist z.parity (p _) (p _) (p _) at h8
    change _ = twist z.parity _ _ _ at h5
    rw [h3, h3, h6] at h5
    linear_combination h8 - h5 + (b g + b h) * h7
  let ψ : G →* S.carrier := MonoidHom.mk' φ fun g h => by
    refine hz.eq_of_congruent ((h2 _).trans ?_) ((h3 _).trans (h5 g h))
    rw [map_mul]
    exact (hp.map_mul _ _).trans ((h2 g).mul (h2 h)).symm
  have h6 : ψ u.elt = S.parity := by
    refine hz.eq_of_congruent ((h2 _).trans ?_) ((h3 _).trans ?_)
    · rw [hu']
      exact h4.trans CentralInvolution.Congruent.elt_one.symm
    · have h := hz.parity_shift 1 1
      rw [CentralInvolution.shift_one, mul_one, h₁, zero_add] at h
      exact hbu.trans h.symm
  have h7 : ψ c'.elt = 1 := by
    refine hz.eq_of_congruent ((h2 _).trans ?_) ((h3 _).trans (hbc.trans h₁.symm))
    rw [hc]
    exact (hp.congruent_iff.2 .elt_one).trans h4
  have h8 (g) : b (u.elt * g) = b g + 1 := by
    rw [← h3, ← h3]
    change z.parity (ψ (u.elt * g)) 1 = _
    rw [map_mul, h6]
    have h := hz.parity_shift 1 (ψ g)
    rwa [CentralInvolution.shift_one] at h
  refine ⟨ψ, fun s => ?_, h6, fun g h hgh => ?_, h2⟩
  · obtain ⟨k, hk⟩ := hp.exists_congruent s
    obtain ⟨g, rfl⟩ := hπ k
    have h9 (e) : π (u.shift e g) = π g := by
      obtain rfl | rfl := bit_cases e
      · rw [u.shift_zero]
      · rw [u.shift_one, map_mul, hu', one_mul]
    have h10 (e) : b (u.shift e g) = b g + e := by
      obtain rfl | rfl := bit_cases e
      · rw [u.shift_zero, add_zero]
      · rw [u.shift_one, h8]
    refine ⟨u.shift (b g + z.parity s 1) g, hz.eq_of_congruent ((h2 _).trans ?_) ((h3 _).trans ?_)⟩
    · rwa [h9]
    · rw [h10, CharTwo.add_cancel_left]
  · obtain ⟨e, he⟩ := hp.congruent_iff.1 ((h2 g).symm.trans (.trans (.of_eq hgh) (h2 h)))
    rw [← CentralInvolution.map_shift π hc] at he
    have h9 : b (c'.shift e h) = b h := by
      rw [← h3, ← h3]
      change z.parity (ψ _) 1 = z.parity (ψ _) 1
      obtain rfl | rfl := bit_cases e
      · rw [c'.shift_zero]
      · rw [c'.shift_one, map_mul, h7, one_mul]
    have h10 : b g = b h := (h3 g).symm.trans ((congrArg (z.parity · 1) hgh).trans (h3 h))
    refine ⟨e, ?_⟩
    have h11 : π (g * (c'.shift e h)⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    obtain h | h := (hu _).1 h11
    · exact mul_inv_eq_one.1 h
    · rw [mul_inv_eq_iff_eq_mul] at h
      rw [h, h8, h9, add_eq_left] at h10
      exact absurd h10 one_ne_zero

end IsInvariant

end FurtherProofs.EmergentFermions
