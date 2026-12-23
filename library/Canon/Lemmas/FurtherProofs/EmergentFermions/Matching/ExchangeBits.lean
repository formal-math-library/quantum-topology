import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.MarkedComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Descent

/-!
# The marked groups of a cocycle and of its sum with the twist

The group of the data of a cocycle is an extension by the Majorana layer, and the marks extend it by
the sum of this layer and the twist. If the twist is added to the Majorana layer, the two bits
change places, and the groups with marks are isomorphic.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

section Exchange

variable {K K' G : Type} [Group K] [Group K'] [Group G] {c : CentralInvolution K}
  {c' : CentralInvolution K'} {d : CentralInvolution G}

/-- Let two groups over one group have bits, such that the coboundary of the bits of each is a
cocycle on the other one. Then the extensions by these cocycles are isomorphic. -/
theorem IsIsoModulo.exists_equiv_bitExtension {p : K → G} {p' : K' → G} (h : IsIsoModulo c d p)
    (h' : IsIsoModulo c' d p') {i : K → ZMod 2} {i' : K' → ZMod 2}
    (hi : ∀ e k, i (c.shift e k) = i k + e) (hi' : ∀ e k, i' (c'.shift e k) = i' k + e)
    {t : BitCocycle K} {t' : BitCocycle K'}
    (ht : ∀ {k l k' l'}, d.Congruent (p k) (p' k') → d.Congruent (p l) (p' l') →
      i' (k' * l') = i' k' + i' l' + t.val k l ∧ i (k * l) = i k + i l + t'.val k' l') :
    ∃ q : BitExtension t ≃* BitExtension t', ∀ {g g'}, q g = g' ↔ g'.bit = i g.elt ∧
      i' g'.elt = g.bit ∧ d.Congruent (p g.elt) (p' g'.elt) := by
  have ex (g : BitExtension t) : ∃ g' : BitExtension t', g'.bit = i g.elt ∧ i' g'.elt = g.bit ∧
      d.Congruent (p g.elt) (p' g'.elt) := by
    obtain ⟨k', hk⟩ := h'.exists_congruent (p g.elt)
    refine ⟨⟨c'.shift (g.bit + i' k') k', i g.elt⟩, rfl, ?_,
      hk.symm.trans (h'.congruent_iff.2 (.symm (.shift _ _)))⟩
    rw [hi', add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have ex' (g' : BitExtension t') : ∃ g : BitExtension t, g'.bit = i g.elt ∧ i' g'.elt = g.bit ∧
      d.Congruent (p g.elt) (p' g'.elt) := by
    obtain ⟨k, hk⟩ := h.exists_congruent (p' g'.elt)
    refine ⟨⟨c.shift (g'.bit + i k) k, i' g'.elt⟩, ?_, rfl,
      (h.congruent_iff.2 (.shift _ _)).trans hk⟩
    rw [hi, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have un {a b : BitExtension t'} (hab : d.Congruent (p' a.elt) (p' b.elt))
      (e : i' a.elt = i' b.elt) (e' : a.bit = b.bit) : a = b := by
    obtain ⟨f, hf⟩ := h'.congruent_iff.1 hab
    rw [hf, hi', add_eq_left] at e
    exact BitExtension.ext (by rw [hf, e, c'.shift_zero]) e'
  have un' {a b : BitExtension t} (hab : d.Congruent (p a.elt) (p b.elt))
      (e : i a.elt = i b.elt) (e' : a.bit = b.bit) : a = b := by
    obtain ⟨f, hf⟩ := h.congruent_iff.1 hab
    rw [hf, hi, add_eq_left] at e
    exact BitExtension.ext (by rw [hf, e, c.shift_zero]) e'
  choose q hq hq' hpq using ex
  let f : BitExtension t →* BitExtension t' := MonoidHom.mk' q fun g g' => by
    obtain ⟨h1, h2⟩ := ht (hpq g) (hpq g')
    refine un ((hpq _).symm.trans ((h.map_mul _ _).trans
      (((hpq g).mul (hpq g')).trans (h'.map_mul _ _).symm))) ?_ ?_
    · rw [hq', BitExtension.elt_mul, h1, hq', hq', BitExtension.bit_mul]
    · rw [hq, BitExtension.elt_mul, h2, BitExtension.bit_mul, hq, hq]
  refine ⟨MulEquiv.ofBijective f ⟨fun a b hab => ?_, fun g' => ?_⟩, fun {g g'} => ⟨?_, ?_⟩⟩
  · have hab' : q a = q b := hab
    refine un' ((hpq a).trans (.trans (.of_eq (by rw [hab'])) (hpq b).symm)) ?_ ?_
    · rw [← hq, ← hq, hab']
    · rw [← hq', ← hq', hab']
  · obtain ⟨g, h1, h2, h3⟩ := ex' g'
    exact ⟨g, un ((hpq g).symm.trans h3) ((hq' g).trans h2.symm) ((hq g).trans h1.symm)⟩
  · rintro rfl
    exact ⟨hq g, hq' g, hpq g⟩
  · rintro ⟨h1, h2, h3⟩
    exact un ((hpq g).symm.trans h3) ((hq' g).trans h2.symm) ((hq g).trans h1.symm)

end Exchange

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2} {d d' : FermionDatum}

/-- **The groups with marks of a cocycle and of its sum with the twist are isomorphic.** The deck
transformation goes to its product with the involution. -/
theorem GroupCocycle.exists_equiv_marked (x : GroupCocycle S γ) {p : d.group → S.carrier}
    {p' : d'.group → S.carrier} {i : d.group → ZMod 2} {i' : d'.group → ZMod 2}
    (hp : IsIsoModulo d.involution (superInvolution S) p)
    (hp' : IsIsoModulo d'.involution (superInvolution S) p')
    (h : IsDatum (pullback p x.val) i d.cochain d.scalar)
    (h' : IsDatum (pullback p' x.addTwist.val) i' d'.cochain d'.scalar) :
    ∃ q : d.marked.group ≃* d'.marked.group, q d.marked.involution.elt = d'.marked.involution.elt ∧
      q d.deck.elt = d'.marked.involution.elt * d'.deck.elt ∧ ∀ g, (q g).bit = i g.elt ∧
        i' (q g).elt = g.bit ∧ (superInvolution S).Congruent (p g.elt) (p' (q g).elt) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨q, hq⟩ := hp.exists_equiv_bitExtension hp' h.bit_shift h'.bit_shift
    (t := d.twistCocycle) (t' := d'.twistCocycle) fun {k l k' l'} hk hl => by
      obtain ⟨f, hf⟩ := x.isInvariant.exists_pullback_eq (u := ![p (k * l), p l, p 1])
        (v := ![p' (k' * l'), p' l', p' 1]) fun j => by
          fin_cases j
          exacts [(hp.map_mul k l).trans ((hk.mul hl).trans (hp'.map_mul k' l').symm), hl,
            hp.congruent_one.trans hp'.congruent_one.symm]
      let m := x.val.majorana (p' (k' * l')) (p' l') (p' 1)
      let w := twist x.val.parity (p' (k' * l')) (p' l') (p' 1)
      have hm : x.val.majorana (p (k * l)) (p l) (p 1) = m := congrArg (·.majorana 0 1 2) hf
      have hw : twist x.val.parity (p (k * l)) (p l) (p 1) = w :=
        (congrArg (fun y => twist y.parity 0 1 2) hf).trans
          (congrFun (congrFun (congrFun (twist_add _ f) 0) 1) 2)
      have h3 : _ = m := (h.bit_add k l).trans hm
      have h4 : _ = m + w := h'.bit_add k' l'
      have h5 := h.twist k l 1
      have h6 := h'.twist k' l' 1
      rw [mul_one] at h5 h6
      replace h5 : _ = w + m := h5.trans (congrArg₂ (· + ·) hw hm)
      change _ = w + (m + w) at h6
      constructor
      · change _ = _ + d.cochain.twist k l
        linear_combination h4 - h5 - (i' k' + i' l') * h2
      · change _ = _ + d'.cochain.twist k' l'
        linear_combination h3 - h6 - (i k + i l + w) * h2
  have i1 := h.bit_one (x.isNormalised.pullback p)
  have i1' := h'.bit_one (x.addTwist.isNormalised.pullback p')
  have ic := h.bit_shift 1 1
  have ic' := h'.bit_shift 1 1
  rw [CentralInvolution.shift_one, mul_one, i1, zero_add] at ic
  rw [CentralInvolution.shift_one, mul_one, i1', zero_add] at ic'
  have t1 := (h.isNormal (x.isNormalised.pullback p)).twist_one_left 1
  have t1' := (h'.isNormal (x.addTwist.isNormalised.pullback p')).twist_one_left 1
  have hp₁ : (superInvolution S).Congruent (p 1) (p' d'.involution.elt) :=
    hp.congruent_one.trans (hp'.congruent_one.symm.trans (hp'.congruent_iff.2 .elt_one).symm)
  refine ⟨q, hq.2 ⟨?_, ?_, (hp.congruent_iff.2 .elt_one).trans hp₁⟩, hq.2 ⟨?_, ?_, ?_⟩,
    fun g => hq.1 rfl⟩
  · change d'.cochain.twist 1 1 + 1 = i d.involution.elt
    rw [t1', ic, zero_add]
  · change i' d'.involution.elt = d.cochain.twist 1 1 + 1
    rw [t1, ic', zero_add]
  · change d'.cochain.twist 1 1 + 1 + (d'.cochain.twist 1 1 + 1) +
      d'.cochain.twist d'.involution.elt 1 = i 1
    rw [CharTwo.add_self_eq_zero, d'.twist_involution_left, t1', i1, zero_add]
  · change i' (d'.involution.elt * 1) = d.cochain.twist 1 1 + 1
    rw [mul_one, t1, ic', zero_add]
  · change (superInvolution S).Congruent (p 1) (p' (d'.involution.elt * 1))
    rwa [mul_one]

end FurtherProofs.EmergentFermions
