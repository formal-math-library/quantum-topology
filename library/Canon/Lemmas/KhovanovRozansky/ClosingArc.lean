import Canon.Lemmas.KhovanovRozansky.CrossinglessHomology

/-!
# Any arc may close a circle

Erasing the marks of a circle without crossings reads a chain at the odd generator of one arc, the
one from the last mark to the first.  A cycle has at every arc of the circle the same coefficient,
once the marks are made equal and powers from the `n`-th on are dropped, so the choice of the arc
does not matter.

## Main results

* `KhovanovRozansky.LinkMarking.forget_apply_of_arcLoop`: on a cycle, the marks can be erased with
  any choice of one arc on each circle.
-/

noncomputable section

open MvPolynomial
open MatrixFactorization (paritySign)

namespace KhovanovRozansky

/-- The polynomial of an arc has no derivative in a mark that is not an end of the arc. -/
theorem pderiv_arcPoly_of_ne {σ : Type*} (n : ℕ) {x s t : σ} (hs : s ≠ x) (ht : t ≠ x) :
    pderiv x (arcPoly n (X s : MvPolynomial σ ℚ) (X t)) = 0 := by
  simp [arcPoly, pderiv_X_of_ne hs, pderiv_X_of_ne ht]

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} [IsEmpty X.1.Crossing] {n : ℕ} (m : LinkMarking X)

/-- The arcs come circle by circle. -/
theorem arcLoop_mono : Monotone m.arcLoop := by
  have key : (m.linkArcs.map fun p => m.markLoop p.1).Pairwise (· ≤ ·) := by
    rw [linkArcs_eq_loopArcs, List.map_flatten, List.pairwise_flatten]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_map, List.mem_ofFn]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      rw [List.pairwise_map, Marking.loopArcs, List.pairwise_ofFn]
      exact fun i j _ => le_rfl
    · rw [List.pairwise_map, List.pairwise_ofFn]
      intro i j hij x hx y hy
      simp only [Marking.loopArcs, List.mem_map, List.mem_ofFn] at hx hy
      obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hx
      obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hy
      exact hij.le
  rw [List.pairwise_map, List.pairwise_iff_get] at key
  exact fun a b hab => hab.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => key a b h

/-- An arc ends on its circle. -/
theorem markLoop_get_snd (a : Fin m.linkArcs.length) :
    m.markLoop (m.linkArcs.get a).2 = m.arcLoop a := by
  obtain ⟨l, r, h⟩ := m.exists_get_eq a
  rw [arcLoop, h]
  rfl

variable (hm : ∀ l, 0 < m.loopMarks l)

open Classical in
/-- At a set of arcs with none on a circle, a cycle has the same coefficient for each arc of the
circle that is put in, once the marks of each circle are made equal and `n`-th powers dropped. -/
theorem coeff_rename_insert_eq {v : m.Chain n} (hv : m.factorDifferential n v = 0)
    {S : Finset (Fin m.linkArcs.length)} {a a' : Fin m.linkArcs.length}
    (h : m.arcLoop a = m.arcLoop a') (hS : ∀ b ∈ S, m.arcLoop b ≠ m.arcLoop a)
    {e : Fin X.1.loops →₀ ℕ} (he : ∀ l, e l < n) :
    coeff e (rename m.markLoop (v (m.onesIndex hm (insert a S)))) =
      coeff e (rename m.markLoop (v (m.onesIndex hm (insert a' S)))) := by
  have hsign : S.filter (· < a) = S.filter (· < a') := by
    refine Finset.filter_congr fun b hb => ?_
    have key : ∀ {c c' : Fin m.linkArcs.length}, m.arcLoop c = m.arcLoop c' →
        m.arcLoop b ≠ m.arcLoop c → b < c → b < c' := fun hc hne hlt =>
      lt_of_not_ge fun hle => hne (le_antisymm (m.arcLoop_mono hlt.le) (hc ▸ m.arcLoop_mono hle))
    exact ⟨key h (hS b hb), key h.symm (h ▸ hS b hb)⟩
  set w : Fin m.linkArcs.length → ℚ := fun c =>
    if m.arcLoop c = m.arcLoop a then
      (paritySign ((S.filter (· < c)).card : ZMod 2) : ℚ) *
        coeff e (rename m.markLoop (v (m.onesIndex hm (insert c S)))) else 0 with hw
  have hflow : w a = w a' := by
    refine m.apply_eq_of_flow w (fun x => ?_) h
    by_cases hx : m.markLoop x = m.arcLoop a
    · have h₀ := congrArg (fun p => coeff e (rename m.markLoop (pderiv x p)))
        ((m.factorDifferential_apply_crossingless hm v S).symm.trans
          ((DFunLike.congr_fun hv _).trans Finsupp.zero_apply))
      simp only [map_sum, map_zero, map_zsmul, coeff_sum, coeff_zero, coeff_smul] at h₀
      refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h₀
      have hfst : (m.linkArcs.get c).1 = x → m.arcLoop c = m.arcLoop a := fun e₁ =>
        (congrArg m.markLoop e₁).trans hx
      have hsnd : (m.linkArcs.get c).2 = x → m.arcLoop c = m.arcLoop a := fun e₂ =>
        (m.markLoop_get_snd c).symm.trans ((congrArg m.markLoop e₂).trans hx)
      by_cases hc : c ∈ S
      · have h₁ : (m.linkArcs.get c).1 ≠ x := fun e₁ => hS c hc (hfst e₁)
        have h₂ : (m.linkArcs.get c).2 ≠ x := fun e₂ => hS c hc (hsnd e₂)
        have hr : rename m.markLoop (arcPoly n (MvPolynomial.X (m.linkArcs.get c).2 :
            MvPolynomial m.MarkVar ℚ) (MvPolynomial.X (m.linkArcs.get c).1)) =
            monomial (Finsupp.single (m.arcLoop c) n) (n + 1 : ℚ) := by
          refine (map_arcPoly (rename m.markLoop : MvPolynomial m.MarkVar ℚ →ₐ[ℚ]
            MvPolynomial (Fin X.1.loops) ℚ).toRingHom n _ _).trans ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, markLoop_get_snd]
          refine (arcPoly_diagonal n _).trans ?_
          rw [X_pow_eq_monomial, ← C_eq_coe_nat, C_mul_monomial]
          simp
        rw [if_neg h₁, if_neg h₂, if_pos hc, sub_zero, pderiv_mul, pderiv_arcPoly_of_ne n h₂ h₁,
          zero_mul, zero_add, map_mul, hr, coeff_monomial_mul', if_neg, smul_zero]
        exact fun hle => (he (m.arcLoop c)).not_ge (by simpa using hle (m.arcLoop c))
      · rw [if_neg hc]
        have h0 : rename m.markLoop (MvPolynomial.X (m.linkArcs.get c).2 -
            MvPolynomial.X (m.linkArcs.get c).1 : MvPolynomial m.MarkVar ℚ) = 0 := by
          rw [map_sub, rename_X, rename_X, markLoop_get_snd]
          exact sub_self _
        rw [pderiv_mul, map_add, map_mul, map_mul, h0, zero_mul, add_zero, map_sub, pderiv_X,
          pderiv_X]
        simp only [Pi.single_apply, hw]
        by_cases e₁ : (m.linkArcs.get c).1 = x <;> by_cases e₂ : (m.linkArcs.get c).2 = x
        · simp only [e₁, e₂, if_true, sub_self, map_zero, zero_mul, coeff_zero, smul_zero]
        · simp only [e₁, e₂, hfst e₁, if_true, if_false, map_neg, map_one, zero_sub, neg_mul,
            one_mul, coeff_neg, zsmul_eq_mul, mul_neg]
        · simp only [e₁, e₂, hsnd e₂, if_true, if_false, map_one, sub_zero, one_mul,
            zsmul_eq_mul]
        · simp only [e₁, e₂, if_false, map_zero, sub_self, zero_mul, coeff_zero, smul_zero]
    · refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : m.arcLoop c = m.arcLoop a
      · rw [if_neg fun e₂ => hx ((congrArg m.markLoop e₂).symm.trans
          ((m.markLoop_get_snd c).trans hc)),
          if_neg fun e₁ => hx ((congrArg m.markLoop e₁).symm.trans hc), sub_zero]
      · simp [hw, hc]
  rw [hw] at hflow
  simp only [if_true, ← h, hsign] at hflow
  refine mul_left_cancel₀ ?_ hflow
  unfold paritySign
  split_ifs <;> norm_num

open Classical in
/-- On a cycle the marks of the circles can be erased with any choice of one arc on each circle:
the arc from the last mark to the first, which the definition takes, is as good as any other. -/
theorem forget_apply_of_arcLoop {v : m.Chain n} (hv : m.factorDifferential n v = 0)
    {c : Fin X.1.loops → Fin m.linkArcs.length} (hc : ∀ l, m.arcLoop (c l) = l)
    (μ : (minimalMarking X).Index n) :
    m.forget n v μ = C (coeff (loopExponent n μ)
      (rename m.markLoop (v (m.onesIndex hm (Finset.univ.image c))))) := by
  have hinj : Function.Injective fun a : m.closingArcs => m.arcLoop a.1 := fun a b h =>
    Subtype.ext (m.eq_of_mem_closingArcs a.2 b.2 h)
  have hbij := (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by rw [Fintype.card_coe, m.card_closingArcs hm, Fintype.card_fin]⟩
  choose c₀ hc₀ using hbij.2
  change ∀ l, m.arcLoop (c₀ l).1 = l at hc₀
  have hS : m.closingArcs = Finset.univ.image fun l => (c₀ l).1 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ha => ⟨m.arcLoop a, congrArg Subtype.val (hinj (hc₀ (m.arcLoop a)) :
      c₀ (m.arcLoop a) = ⟨a, ha⟩)⟩, fun ⟨l, hl⟩ => hl ▸ (c₀ l).2⟩
  rw [forget_apply_crossingless m hm, hS]
  refine congrArg C ?_
  suffices key : ∀ Λ : Finset (Fin X.1.loops),
      coeff (loopExponent n μ) (rename m.markLoop
        (v (m.onesIndex hm (Finset.univ.image fun l => (c₀ l).1)))) =
      coeff (loopExponent n μ) (rename m.markLoop (v (m.onesIndex hm
        (Finset.univ.image fun l => if l ∈ Λ then c l else (c₀ l).1)))) by
    refine (key Finset.univ).trans ?_
    simp
  intro Λ
  induction Λ using Finset.induction_on with
  | empty => simp
  | insert l Λ hl ih =>
    have hins : ∀ f : Fin X.1.loops → Fin m.linkArcs.length,
        Finset.univ.image f = insert (f l) ((Finset.univ.erase l).image f) := fun f => by
      rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ l)]
    have hrest : ((Finset.univ.erase l).image fun l' =>
          if l' ∈ insert l Λ then c l' else (c₀ l').1) =
        (Finset.univ.erase l).image fun l' => if l' ∈ Λ then c l' else (c₀ l').1 :=
      Finset.image_congr fun l' hl' => if_congr
        (by simp [Finset.mem_insert, (Finset.mem_erase.1 (Finset.mem_coe.1 hl')).1]) rfl rfl
    rw [ih, hins, hins fun l' => if l' ∈ insert l Λ then _ else _, hrest, if_neg hl,
      if_pos (Finset.mem_insert_self l Λ)]
    refine m.coeff_rename_insert_eq hm hv ((hc₀ l).trans (hc l).symm) ?_ (loopExponent_lt n μ)
    simp only [Finset.mem_image, Finset.mem_erase]
    rintro _ ⟨l', ⟨hne, -⟩, rfl⟩
    rw [hc₀ l]
    split_ifs
    · rwa [hc l']
    · exact (hc₀ l').symm ▸ hne

end LinkMarking

end KhovanovRozansky

end
