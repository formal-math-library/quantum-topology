import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Unique

/-!
# The supergroup of the data of a fermion delooping

A supergroup and the group of the data of a cocycle on it have the same elements. Their products
differ by the twist (`FurtherProofs.EmergentFermions.Matches.exists_carrier_equiv`).
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K : Type} [Group K] {c : CentralInvolution K} {S : FiniteSupergroup.{0}}

/-- The supergroup of a cocycle is the group of its data with the product changed by the twist. -/
theorem Matches.exists_carrier_equiv {y : Supersimplex S.carrier} (hy : IsInvariant (move S) y)
    {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} (h : Matches y x L) :
    ∃ φ : S.carrier ≃ K, (∀ a b, φ (a * b) = c.shift (x.twist (φ a) (φ b)) (φ a * φ b)) ∧
      ∀ a, φ (S.parity * a) = c.elt * φ a := by
  obtain ⟨p, i, hp, h⟩ := h
  have hγ (e e' : ZMod 2) (a b g : S.carrier) : y.parity ((superInvolution S).shift e (a * g))
      ((superInvolution S).shift e' (b * g)) = y.parity a b + (e + e') := by
    rw [← move_eq, ← move_eq, hy.parity]
  have ex (a : S.carrier) : ∃ k, i k = y.parity a 1 ∧ (superInvolution S).Congruent (p k) a := by
    obtain ⟨k, hk⟩ := hp.exists_congruent a
    refine ⟨c.shift (i k + y.parity a 1) k, ?_, (hp.congruent_iff.2 (.shift _ _)).trans hk⟩
    rw [h.bit_shift, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have un {k l : K} (hkl : (superInvolution S).Congruent (p k) (p l)) (e : i k = i l) : k = l := by
    obtain ⟨f, rfl⟩ := hp.congruent_iff.1 hkl
    rw [h.bit_shift, add_eq_left] at e
    rw [e, c.shift_zero]
  choose φ hφ hpφ using ex
  have hs (e : ZMod 2) (a : S.carrier) :
      y.parity ((superInvolution S).shift e a) 1 = y.parity a 1 + e := by
    simpa using hγ e 0 a 1 1
  have hinj : Function.Injective φ := fun a b e => by
    obtain ⟨f, rfl⟩ : (superInvolution S).Congruent a b := (hpφ a).symm.trans (e ▸ hpφ b)
    have h₁ := hφ b
    rw [← e, hφ, hs, add_eq_left] at h₁
    rw [h₁, CentralInvolution.shift_zero]
  have hsur : Function.Surjective φ := fun k => by
    refine ⟨(superInvolution S).shift (i k + y.parity (p k) 1) (p k),
      un ((hpφ _).trans (.shift _ _)) ?_⟩
    rw [hφ, hs, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have hmul (a b : S.carrier) : φ (a * b) = c.shift (x.twist (φ a) (φ b)) (φ a * φ b) := by
    have h₁ := h.twist (φ a) (φ b) 1
    have h₂ := h.bit_add (φ a) (φ b)
    obtain ⟨e₁, h₃⟩ := (hp.map_mul (φ a) (φ b)).trans ((hpφ a).mul (hpφ b))
    obtain ⟨e₂, h₄⟩ := hpφ b
    obtain ⟨e₃, h₅⟩ := hp.congruent_one
    have h₆ : Supercocycle.twist (Supersimplex.pullback p y).parity (φ a * φ b) (φ b) 1 =
        y.parity b 1 + y.parity (a * b) 1 + y.parity a 1 := by
      change y.parity (p (φ b)) (p 1) + y.parity (p (φ a * φ b)) (p 1) +
        y.parity (p (φ a * φ b)) (p (φ b)) = _
      have h₇ := hγ e₂ e₃ b 1 1
      have h₈ := hγ e₁ e₃ (a * b) 1 1
      have h₉ := hγ e₁ e₂ a 1 b
      simp only [mul_one, one_mul] at h₇ h₈ h₉
      rw [h₃, h₄, h₅, h₇, h₈, h₉]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination (e₁ + e₂ + e₃) * h2
    refine un ((hpφ _).trans (((hpφ a).mul (hpφ b)).symm.trans ((hp.map_mul _ _).symm.trans
      (hp.congruent_iff.2 (.shift _ _)).symm))) ?_
    rw [mul_one, h₆] at h₁
    rw [hφ, h.bit_shift, h₁]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [hφ, hφ] at h₂
    linear_combination h₂ - (i (φ a * φ b) + y.parity b 1 + y.parity a 1) * h2
  refine ⟨.ofBijective φ ⟨hinj, hsur⟩, hmul, fun a => ?_⟩
  have h₁ := hs 1 a
  have h₂ := h.bit_shift 1 (φ a)
  rw [CentralInvolution.shift_one] at h₁ h₂
  refine un ((hpφ _).trans (.trans ⟨1, ((superInvolution S).shift_one a).symm⟩
    ((hpφ a).symm.trans (hp.congruent_iff.2 ⟨1, (c.shift_one _).symm⟩).symm))) ?_
  exact (hφ _).trans (h₁.trans ((congrArg (· + 1) (hφ a).symm).trans h₂.symm))

end FurtherProofs.EmergentFermions
