import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Basic

/-!
# The data of a cocycle are unique

Two groups with cochains and scalars that belong to one cocycle on a supergroup are isomorphic, and
the isomorphism keeps the cochains and scalars.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K K' G G' : Type} [Group K] [Group K'] [Group G] [Group G'] {c : CentralInvolution K}
  {c' : CentralInvolution K'} {d : CentralInvolution G} {d' : CentralInvolution G'}

namespace IsIsoModulo

theorem comp_equiv {p : K → G} (h : IsIsoModulo c d p) (f : G ≃* G') (hf : f d.elt = d'.elt) :
    IsIsoModulo c d' (f ∘ p) where
  map_mul k l := by
    rw [Function.comp, Function.comp, Function.comp, ← _root_.map_mul f]
    exact (CentralInvolution.congruent_map_iff f hf).2 (h.map_mul k l)
  congruent_iff := (CentralInvolution.congruent_map_iff f hf).trans h.congruent_iff
  exists_congruent a := by
    obtain ⟨k, hk⟩ := h.exists_congruent (f.symm a)
    refine ⟨k, ?_⟩
    rw [← CentralInvolution.congruent_map_iff f hf, f.apply_symm_apply] at hk
    exact hk

theorem congruent_one {p : K → G} (h : IsIsoModulo c d p) : d.Congruent (p 1) 1 := by
  have h1 := h.map_mul 1 1
  rw [mul_one] at h1
  have h2 := (CentralInvolution.Congruent.of_eq (c := d) (rfl : (p 1)⁻¹ = _)).mul h1
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  exact h2.symm

/-- Two groups over one group with bits that have the same coboundary are isomorphic. -/
theorem exists_equiv {p : K → G} {p' : K' → G} (h : IsIsoModulo c d p) (h' : IsIsoModulo c' d p')
    {i : K → ZMod 2} {i' : K' → ZMod 2} (hi : ∀ e k, i (c.shift e k) = i k + e)
    (hi' : ∀ e k, i' (c'.shift e k) = i' k + e)
    (hm : ∀ {k l k' l'}, d.Congruent (p k) (p' k') → d.Congruent (p l) (p' l') →
      i (k * l) + i k + i l = i' (k' * l') + i' k' + i' l') :
    ∃ q : K ≃* K', q c.elt = c'.elt ∧ (∀ k, i' (q k) = i k) ∧
      ∀ k, d.Congruent (p k) (p' (q k)) := by
  have ex (k : K) : ∃ k', i' k' = i k ∧ d.Congruent (p k) (p' k') := by
    obtain ⟨k', hk⟩ := h'.exists_congruent (p k)
    refine ⟨c'.shift (i k + i' k') k', ?_, hk.symm.trans (h'.congruent_iff.2 (.symm (.shift _ _)))⟩
    rw [hi', add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have ex' (k' : K') : ∃ k, i' k' = i k ∧ d.Congruent (p k) (p' k') := by
    obtain ⟨k, hk⟩ := h.exists_congruent (p' k')
    refine ⟨c.shift (i k + i' k') k, ?_, (h.congruent_iff.2 (.shift _ _)).trans hk⟩
    rw [hi, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have un {a b : K'} (hab : d.Congruent (p' a) (p' b)) (e : i' a = i' b) : a = b := by
    obtain ⟨f, rfl⟩ := h'.congruent_iff.1 hab
    rw [hi', add_eq_left] at e
    rw [e, c'.shift_zero]
  have un' {a b : K} (hab : d.Congruent (p a) (p b)) (e : i a = i b) : a = b := by
    obtain ⟨f, rfl⟩ := h.congruent_iff.1 hab
    rw [hi, add_eq_left] at e
    rw [e, c.shift_zero]
  choose q hq hpq using ex
  let f : K →* K' := MonoidHom.mk' q fun k l => by
    refine un ((hpq _).symm.trans ((h.map_mul k l).trans
      (((hpq k).mul (hpq l)).trans (h'.map_mul _ _).symm))) ?_
    have h1 := hm (hpq k) (hpq l)
    rw [hq, hq, add_left_inj, add_left_inj] at h1
    rw [hq, h1]
  refine ⟨MulEquiv.ofBijective f ⟨fun k l hkl => ?_, fun k' => ?_⟩, ?_, hq, hpq⟩
  · refine un' ((hpq k).trans (.trans ?_ (hpq l).symm)) ((hq k).symm.trans (.trans ?_ (hq l)))
    · exact .of_eq (congrArg p' hkl)
    · exact congrArg i' hkl
  · obtain ⟨k, hk, hk'⟩ := ex' k'
    exact ⟨k, un ((hpq k).symm.trans hk') ((hq k).trans hk.symm)⟩
  · have h1 := hm (h.congruent_one.trans h'.congruent_one.symm)
      (h.congruent_one.trans h'.congruent_one.symm)
    rw [mul_one, mul_one, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
      at h1
    have h2 := hi 1 1
    have h3 := hi' 1 1
    rw [CentralInvolution.shift_one, mul_one] at h2 h3
    exact un ((hpq _).symm.trans ((h.congruent_iff.2 .elt_one).trans (h.congruent_one.trans
      (h'.congruent_one.symm.trans (h'.congruent_iff.2 .elt_one).symm))))
      ((hq _).trans (by rw [h2, h3, h1]))

end IsIsoModulo

variable {S T : FiniteSupergroup.{0}}

/-- Isomorphisms of supergroups keep the data. -/
theorem Matches.pullback (f : FiniteSupergroup.Iso S T) {y : Supersimplex T.carrier}
    {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} (h : Matches y x L) :
    Matches (Supersimplex.pullback f.1 y) x L := by
  obtain ⟨p, i, hp, h⟩ := h
  refine ⟨f.1.symm ∘ p, i, hp.comp_equiv f.1.symm (f.1.symm_apply_eq.2 f.2.symm), ?_⟩
  have h1 : Supersimplex.pullback (f.1.symm ∘ p) (Supersimplex.pullback f.1 y) =
      Supersimplex.pullback p y :=
    congrArg (Supersimplex.pullback · y) (funext fun k => f.1.apply_symm_apply (p k))
  rwa [h1]

theorem IsInvariant.exists_pullback_eq {y : Supersimplex S.carrier} (hy : IsInvariant (move S) y)
    {κ : Type} {u v : κ → S.carrier} (h : ∀ a, (superInvolution S).Congruent (u a) (v a)) :
    ∃ f, Supersimplex.pullback u y = translate f (Supersimplex.pullback v y) := by
  choose f hf using h
  refine ⟨f, (congrArg (Supersimplex.pullback · y) (funext fun a => ?_)).trans
    (hy.pullback_act v f 1)⟩
  rw [hf, move_eq, mul_one]

theorem IsDatum.bit_add {z : Supersimplex K} {i : K → ZMod 2} {x : AssociatorCochain c}
    {L : K → K → K → K → ℂˣ} (h : IsDatum z i x L) (k l : K) :
    i (k * l) + i k + i l = z.majorana (k * l) l 1 := by
  rw [h.majorana_apply]
  simp only [stepBit, mul_inv_cancel_right, inv_one, mul_one]
  ring

/-- **The data of a cocycle are unique.** -/
theorem Matches.exists_equiv {y : Supersimplex S.carrier} (hy : IsInvariant (move S) y)
    {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} {x' : AssociatorCochain c'}
    {L' : K' → K' → K' → K' → ℂˣ} (h : Matches y x L) (h' : Matches y x' L') :
    ∃ q : K ≃* K', q c.elt = c'.elt ∧ (∀ k l, x'.twist (q k) (q l) = x.twist k l) ∧
      (∀ k l m, x'.charge (q k) (q l) (q m) = x.charge k l m) ∧
        ∀ k l m n, L' (q k) (q l) (q m) (q n) = L k l m n := by
  obtain ⟨p, i, hp, h⟩ := h
  obtain ⟨p', i', hp', h'⟩ := h'
  obtain ⟨q, hq, hi, hpq⟩ := hp.exists_equiv hp' h.bit_shift h'.bit_shift
    fun {k l k' l'} hk hl => by
      rw [h.bit_add, h'.bit_add]
      obtain ⟨e₁, h1⟩ := (hp.map_mul k l).trans ((hk.mul hl).trans (hp'.map_mul k' l').symm)
      obtain ⟨e₂, h2⟩ := hl
      obtain ⟨e₃, h3⟩ := hp.congruent_one.trans hp'.congruent_one.symm
      change y.majorana (p (k * l)) (p l) (p 1) = y.majorana (p' (k' * l')) (p' l') (p' 1)
      simpa [h1, h2, h3, move_eq] using hy.majorana e₁ e₂ e₃ 1 (p' (k' * l')) (p' l') (p' 1)
  obtain ⟨f, hf⟩ := hy.exists_pullback_eq hpq
  replace h : IsDatum (Supersimplex.pullback (fun k => p' (q k)) y) i x L := by
    refine h.congr ?_ (congrArg (·.majorana) hf :).symm
      (congrArg (·.fermion) hf :).symm (congrArg (·.phase) hf :).symm
    rw [hf]
    exact (twist_add _ _).symm
  have hs (k l : K) : stepBit i' (q k) (q l) = stepBit i k l := by
    rw [stepBit, stepBit, ← map_inv, ← map_mul, hi]
  refine ⟨q, hq, fun k l => ?_, fun k l m => ?_, fun k l m n => ?_⟩
  · have h1 := h'.twist (q k) (q l) (q 1)
    simp only [← map_mul] at h1
    exact h1.trans (h.twist k l 1).symm
  · have h1 := h'.charge (q k) (q l) (q m) (q 1)
    simp only [← map_mul, closedFermion, hs] at h1
    exact h1.trans (h.charge k l m 1).symm
  · have h1 := h'.phase (q k) (q l) (q m) (q n) (q 1)
    simp only [← map_mul, trivialisationRoot, closedFermion, hs] at h1
    exact h1.trans (h.phase k l m n 1).symm

end FurtherProofs.EmergentFermions
