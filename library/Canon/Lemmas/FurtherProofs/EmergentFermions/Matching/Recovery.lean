import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Pullback

/-!
# Supergroups of cocycles with the same twist

A cocycle on a supergroup gives bits of the elements of the supergroup, and their coboundary is the
twist. Hence the group of the data and the twist determine the supergroup.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K : Type} [Group K] {c : CentralInvolution K} {S T : FiniteSupergroup.{0}}
  {x : Supersimplex S.carrier} {y : Supersimplex T.carrier}

namespace IsInvariant

theorem parity_mul_inv (hx : IsInvariant (move S) x) (a b : S.carrier) :
    x.parity (a * b⁻¹) 1 = x.parity a b := by
  have h := hx.parity 0 0 b (a * b⁻¹) 1
  simpa [move_eq, eq_comm] using h

theorem parity_shift (hx : IsInvariant (move S) x) (e : ZMod 2) (a : S.carrier) :
    x.parity ((superInvolution S).shift e a) 1 = x.parity a 1 + e := by
  have h := hx.parity e 0 1 a 1
  rwa [move_eq, move_eq, mul_one, mul_one, CentralInvolution.shift_zero, add_zero] at h

omit [Group K] in
/-- The coboundary of the bits is the twist. -/
theorem parity_mul (hx : IsInvariant (move S) x) {p : K → S.carrier} {q : S.carrier → K}
    (h : ∀ a, (superInvolution S).Congruent (p (q a)) a) (k l : S.carrier) :
    x.parity (k * l) 1 + x.parity k 1 + x.parity l 1 =
      twist (pullback p x).parity (q (k * l)) (q l) (q 1) := by
  obtain ⟨f, hf⟩ := hx.exists_pullback_eq h
  have h1 := congrArg (fun w : Supersimplex S.carrier => twist w.parity (k * l) l 1) hf
  have h2 : twist (translate f (pullback (fun a => a) x)).parity = twist x.parity := twist_add _ _
  have h3 := hx.parity_mul_inv (k * l) l
  rw [mul_inv_cancel_right] at h3
  refine Eq.trans ?_ (h1.trans (congrFun (congrFun (congrFun h2 (k * l)) l) 1)).symm
  rw [twist, ← h3]
  ring

/-- **Two supergroups with cocycles of the same twist are isomorphic.** -/
theorem exists_iso (hx : IsInvariant (move S) x) (hy : IsInvariant (move T) y)
    {p : K → S.carrier} {p' : K → T.carrier} (hp : IsIsoModulo c (superInvolution S) p)
    (hp' : IsIsoModulo c (superInvolution T) p')
    (ht : twist (pullback p x).parity = twist (pullback p' y).parity) :
    ∃ e : FiniteSupergroup.Iso S T, (pullback e.1 y).parity = x.parity ∧
      ∀ k, (superInvolution T).Congruent (e.1 (p k)) (p' k) := by
  obtain ⟨q, hq, hpq, hqp⟩ := hp.exists_inverse
  obtain ⟨q', hq', hpq', -⟩ := hp'.exists_inverse
  obtain ⟨e, he, hi, hqe⟩ := hq.exists_equiv hq' (i := fun a => x.parity a 1)
    (i' := fun a => y.parity a 1) hx.parity_shift hy.parity_shift fun {k l k' l'} hk hl => by
      obtain ⟨e₁, h₁⟩ := (hq.map_mul k l).trans ((hk.mul hl).trans (hq'.map_mul k' l').symm)
      obtain ⟨e₂, h₂⟩ := hl
      obtain ⟨e₃, h₃⟩ := hq.congruent_one.trans hq'.congruent_one.symm
      rw [hx.parity_mul hpq, hy.parity_mul hpq', ht, h₁, h₂, h₃]
      simpa using (hy.isShiftInvariant hp').twist e₁ e₂ e₃ (q' (k' * l')) (q' l') (q' 1) 1
  refine ⟨⟨e, he⟩, funext fun a => funext fun b => ?_, fun k => ?_⟩
  · rw [← hx.parity_mul_inv, ← hi, map_mul, map_inv]
    exact (hy.parity_mul_inv (e a) (e b)).symm
  · exact (hpq' (e (p k))).symm.trans (hp'.congruent_iff.2 ((hqe (p k)).symm.trans (hqp k)))

end IsInvariant

end FurtherProofs.EmergentFermions
