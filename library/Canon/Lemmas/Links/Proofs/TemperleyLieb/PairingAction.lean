import Canon.Lemmas.Tangle.BracketClosure
import Canon.TemperleyLieb.LinkModule

/-!
# The Temperley–Lieb generators on pairings of points

The link module `TemperleyLiebB.linkModule` of the Temperley–Lieb algebra has a basis of link
states, and the algebra acts by stacking diagrams. The link states on `2 N` points without defects
are the crossingless pairings of these points. `TangleB.RawPD.Matching.cupCap k` is the effect of
the `k`-th generator on pairings, and `TangleB.RawPD.capOp k` is its transpose, an operator on the
functions of pairings with values in the Laurent polynomials.

## Main definitions

* `Published.Links.PairingAction.linkStateEquiv`: the crossingless pairings are the link states
  without defects.

## Main results

* `Published.Links.PairingAction.gen_smul_linkState`: a generator sends the link state of a pairing
  `κ` to that of `κ.cupCap k`, times the loop value when `κ` joins the two points of the generator.
* `Published.Links.PairingAction.stack_cupCap`: the same for the pairings with crossings, which are
  no link states, in terms of the stacking of diagrams.
* `Published.Links.PairingAction.capOp_apply_eq`: the operator `capOp k` is the transpose of the
  generator.
-/

universe u

open TemperleyLiebB TangleB Equiv Sum LaurentPolynomial

namespace Published.Links.PairingAction

section Stack

variable {n l : ℕ} {i : ℕ} (h : i + 1 < n) {κ : Perm (Fin n ⊕ Fin l)}

/-- A colouring is compatible with the pairing of a generator exactly when it gives one colour to
the two bottom points, one colour to the two top points, and is the same at the bottom and at the
top elsewhere. -/
theorem compat_cupCapPartner_iff (a b : Fin n → Bool) :
    Compat (cupCapPartner i h) (Sum.elim a b) ↔
      a ⟨i, Nat.lt_of_succ_lt h⟩ = a ⟨i + 1, h⟩ ∧ b ⟨i, Nat.lt_of_succ_lt h⟩ = b ⟨i + 1, h⟩ ∧
        ∀ k, k ≠ ⟨i, Nat.lt_of_succ_lt h⟩ → k ≠ ⟨i + 1, h⟩ → a k = b k := by
  rw [compat_cupCap_iff (isPairing_cupCapPartner i h) (isCupCapAt_cupCapPartner i h)]
  simp only [ne_eq, Fin.ext_iff, h, exists_true_left]

/-- The colouring matrix of a pairing `κ` that does not join the bottom points `i` and `i + 1`, with
a generator placed below it. -/
theorem colMatrix_cupCapPartner_mul (hinv : ∀ x, κ (κ x) = x) (hne : ∀ x, κ x ≠ x)
    (hij : κ (inl ⟨i, Nat.lt_of_succ_lt h⟩) ≠ inl ⟨i + 1, h⟩) :
    colMatrix Bool (cupCapPartner i h) * colMatrix Bool ⇑κ =
      colMatrix Bool ⇑(cupCapAt (inl ⟨i, Nat.lt_of_succ_lt h⟩) (inl ⟨i + 1, h⟩) κ) := by
  classical
  have hu := compat_cupCapPartner_iff h
  have hIJ : (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ≠ ⟨i + 1, h⟩ := by simp [Fin.ext_iff]
  generalize (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) = I at *
  generalize (⟨i + 1, h⟩ : Fin n) = J at *
  have hIJ' : (inl I : Fin n ⊕ Fin l) ≠ inl J := fun e => hIJ (inl_injective e)
  have hji : κ (inl J) ≠ inl I := fun e => hij (by rw [← e, hinv])
  have hcases := cupCapAt_apply_cases hinv hne hIJ'
  ext x z
  rw [Matrix.mul_apply]
  -- the only middle colouring that can contribute
  set p : Bool := Sum.elim x z (κ (inl I)) with hp
  set g : Fin n → Bool := Function.update (Function.update x I p) J p with hg
  have hgI : g I = p := by simp [hg, hIJ]
  have hgJ : g J = p := by simp [hg]
  have hgk : ∀ k, k ≠ I → k ≠ J → x k = g k := fun k h1 h2 => by simp [hg, h1, h2]
  have hG : ∀ a : Fin n → Bool, (∀ k, k ≠ I → k ≠ J → x k = a k) → ∀ w : Fin n ⊕ Fin l,
      w ≠ inl I → w ≠ inl J → Sum.elim a z w = Sum.elim x z w := by
    rintro a ha (k | k) h1 h2
    · exact (ha k (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])).symm
    · rfl
  rw [Finset.sum_eq_single g]
  · simp only [colMatrix, wt, hu]
    have hgI' : Sum.elim g z (κ (inl I)) = Sum.elim x z (κ (inl I)) := hG g hgk _ (hne _) hij
    have hgJ' : Sum.elim g z (κ (inl J)) = Sum.elim x z (κ (inl J)) := hG g hgk _ hji (hne _)
    by_cases hx : x I = x J
    · rw [if_pos ⟨hx, hgI.trans hgJ.symm, hgk⟩, one_mul]
      refine if_congr ⟨fun hc w => ?_, fun hc w => ?_⟩ rfl rfl
      · have hq : Sum.elim x z (κ (inl J)) = p := by
          rw [← hgJ', hc (inl J)]
          exact hgJ
        rcases hcases w with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h1, h2, h3, h4, e⟩
        · rw [e]; exact hx.symm
        · rw [e]; exact hx
        · rw [e, hq]
        · rw [e, hq]
        · rw [e, ← hG g hgk w h1 h2, ← hG g hgk (κ w) (fun e' => h3 (by rw [← e', hinv]))
            fun e' => h4 (by rw [← e', hinv])]
          exact hc w
      · have hq : Sum.elim x z (κ (inl J)) = p := by
          rw [hp, ← hc (κ (inl I)), cupCapAt_apply_apply_left hne hIJ']
        rcases hcases w with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h1, h2, h3, h4, e⟩
        · rw [hgI', ← hp]; exact hgI.symm
        · rw [hgJ', hq]; exact hgJ.symm
        · rw [hinv, hgI', ← hp]; exact hgI
        · rw [hinv, hgJ', hq]; exact hgJ
        · rw [hG g hgk w h1 h2, hG g hgk (κ w) (fun e' => h3 (by rw [← e', hinv]))
            fun e' => h4 (by rw [← e', hinv]), ← e]
          exact hc w
    · rw [if_neg fun h1 => hx h1.1, zero_mul, if_neg]
      intro hc
      have := hc (inl I)
      rw [cupCapAt_apply_left hne hIJ'] at this
      exact hx this.symm
  · intro a _ ha
    simp only [colMatrix, wt, hu]
    by_cases h1 : x I = x J ∧ a I = a J ∧ ∀ k, k ≠ I → k ≠ J → x k = a k
    · rw [if_pos h1, one_mul, if_neg]
      intro h2
      have e : p = a I := by rw [hp, ← hG a h1.2.2 _ (hne _) hij]; exact h2 (inl I)
      refine ha (funext fun k => ?_)
      by_cases hkI : k = I
      · rw [hkI, hgI, e]
      by_cases hkJ : k = J
      · rw [hkJ, hgJ, e, h1.2.1]
      · rw [← hgk k hkI hkJ, h1.2.2 k hkI hkJ]
    · rw [if_neg h1, zero_mul]
  · exact fun h0 => absurd (Finset.mem_univ _) h0

/-- **A pairing stacked on a generator.** The bottom points `i` and `i + 1` of the pairing `κ` are
joined to each other, and so are the points that `κ` joined to them. One closed loop appears when
`κ` joined the two points to each other, and none otherwise. -/
theorem stack_cupCapPartner (hinv : ∀ x, κ (κ x) = x) (hne : ∀ x, κ x ≠ x) :
    stack (cupCapPartner i h) ⇑κ =
      (⇑(cupCapAt (inl ⟨i, Nat.lt_of_succ_lt h⟩) (inl ⟨i + 1, h⟩) κ),
        if κ (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩ then 1 else 0) := by
  have hκ : IsPairing ⇑κ ∅ := ⟨hinv, fun x => ⟨fun e => absurd e (hne x), fun e => e.elim⟩⟩
  by_cases hij : κ (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩
  · have h1 := cupCap_stack hκ (isPairing_cupCapPartner i h) (isCupCapAt_cupCapPartner i h)
      fun _ => hij
    rw [if_pos hij, cupCapAt_of_apply_eq hij]
    exact Prod.ext h1.2 h1.1
  · have h1 := colMatrix_mul (C := Bool) (isPairing_cupCapPartner i h) hκ
    rw [colMatrix_cupCapPartner_mul h hinv hne hij, Fintype.card_bool] at h1
    have h2 := eq_of_pow_smul_colMatrix_eq (i := 0) (j := (stack (cupCapPartner i h) ⇑κ).2)
      ⟨cupCapAt_involutive _ _ hinv, fun x =>
        ⟨fun e => absurd e (cupCapAt_apply_ne _ _ hne x), fun e => e.elim⟩⟩
      (isPairing_stack (isPairing_cupCapPartner i h) hκ) (by rw [pow_zero, one_smul, h1])
    rw [if_neg hij]
    exact Prod.ext h2.2.symm h2.1.symm

end Stack

variable {N : ℕ}

/-- A position `k` of a generator on `2 N` strands: the strand `k + 1` exists. -/
theorem succ_lt (k : Fin (2 * N - 1)) : (k : ℕ) + 1 < 2 * N := by
  have := k.isLt
  omega

/-- The pairing `TangleB.RawPD.Matching.cupCap k κ` is the pairing `κ`, with or without crossings,
stacked on the `k`-th generator. One closed loop appears when `κ` joins the points `k` and `k + 1`,
and none otherwise. -/
theorem stack_cupCap (κ : RawPD.Matching N) (k : Fin (2 * N - 1)) :
    stack (cupCapPartner k (succ_lt k)) ⇑κ.1 =
      (⇑(κ.cupCap k).1, if κ.1 (RawPD.endL k) = RawPD.endR k then 1 else 0) :=
  stack_cupCapPartner (succ_lt k) κ.2.1 κ.2.2

/-! ### Crossingless pairings as link states -/

/-- The link state of a crossingless pairing `κ` of `2 N` points: it exchanges the points that `κ`
joins. -/
def linkState (κ : RawPD.Matching N) (hκ : IsDiagram ⇑κ.1) : LinkState (2 * N) :=
  ⟨(Diagram.flip ⟨κ.1, hκ⟩).top, (Diagram.flip ⟨κ.1, hκ⟩).flip.comp (Diagram.flip ⟨κ.1, hκ⟩),
    funext (topHalf_stack_flipPartner (Diagram.isPairing (Diagram.flip ⟨κ.1, hκ⟩)))⟩

theorem inl_linkState (κ : RawPD.Matching N) (hκ : IsDiagram ⇑κ.1) (i : Fin (2 * N)) :
    inl ((linkState κ hκ).1 i) = κ.1 (inl i) := by
  change inl (Sum.elim (fun _ => i) (fun j => j) (Sum.swap (κ.1 (inl i)))) = κ.1 (inl i)
  rcases κ.1 (inl i) with j | j
  · rfl
  · exact j.elim0

/-- The pairing of `2 N` points that is given by a link state without defects. -/
def pairing (s : LinkState (2 * N)) (hs : ∀ i, s.1 i ≠ i) : RawPD.Matching N :=
  have hinv : Function.Involutive s.1 := fun i => by
    obtain ⟨d, hd⟩ := s.2
    rw [← hd]
    exact topHalf_topHalf d.isPairing i
  ⟨Equiv.sumCongr hinv.toPerm (Equiv.refl _), by
    constructor
    · rintro (i | i)
      · exact congrArg inl (hinv i)
      · exact i.elim0
    · rintro (i | i)
      · exact fun e => hs i (inl_injective e)
      · exact i.elim0⟩

theorem pairing_inl (s : LinkState (2 * N)) (hs : ∀ i, s.1 i ≠ i) (i : Fin (2 * N)) :
    (pairing s hs).1 (inl i) = inl (s.1 i) := rfl

theorem isDiagram_pairing (s : LinkState (2 * N)) (hs : ∀ i, s.1 i ≠ i) :
    IsDiagram ⇑(pairing s hs).1 := by
  refine ⟨(pairing s hs).2.1, (pairing s hs).2.2, ?_⟩
  rintro (i | i) (a | a) h1 h2 h3
  · obtain ⟨d, hd⟩ := s.2
    rw [pairing_inl] at h2 h3
    have h4 := d.2.topHalf_between (i := i) (a := a) (j := s.1 i) (by rw [← hd]; rfl) h1 h2
    have h5 : s.1 a < s.1 i := by rw [← hd]; rw [← hd] at h4; exact h4.2.1
    exact absurd h5 (not_lt_of_gt h3)
  · exact a.elim0
  · exact i.elim0
  · exact i.elim0

/-- The crossingless pairings of `2 N` points are the link states on these points without defects.
-/
def linkStateEquiv (N : ℕ) : {κ : RawPD.Matching N // IsDiagram ⇑κ.1} ≃
    {s : LinkState (2 * N) // ∀ i, s.1 i ≠ i} where
  toFun κ := ⟨linkState κ.1 κ.2, fun i e => κ.1.2.2 (inl i) (by rw [← inl_linkState κ.1 κ.2, e])⟩
  invFun s := ⟨pairing s.1 s.2, isDiagram_pairing s.1 s.2⟩
  left_inv κ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext ?_))
    rintro (i | i)
    · exact inl_linkState κ.1 κ.2 i
    · exact i.elim0
  right_inv s := Subtype.ext (Subtype.ext (funext fun i =>
    inl_injective (inl_linkState (pairing s.1 s.2) (isDiagram_pairing s.1 s.2) i)))

/-! ### The action of the generators -/

theorem isDiagram_cupCap {κ : RawPD.Matching N} (hκ : IsDiagram ⇑κ.1) (k : Fin (2 * N - 1)) :
    IsDiagram ⇑(κ.cupCap k).1 :=
  hκ.cupCapAt k (succ_lt k)

/-- Concatenation of a generator with the link state of a crossingless pairing `κ`. -/
theorem concat_cupCap (κ : RawPD.Matching N) (hκ : IsDiagram ⇑κ.1) (k : Fin (2 * N - 1)) :
    (linkState κ hκ).concat (Diagram.cupCap k (succ_lt k)) =
      (linkState (κ.cupCap k) (isDiagram_cupCap hκ k),
        if κ.1 (RawPD.endL k) = RawPD.endR k then 1 else 0) := by
  set g : Diagram (2 * N) (2 * N) := Diagram.cupCap k (succ_lt k) with hg
  set d : Diagram (2 * N) 0 := ⟨κ.1, hκ⟩ with hd
  have hgf : g.flip = g := Diagram.flip_cupCap _ _
  have hs : stack g.1 d.1 = _ := stack_cupCap κ k
  have htop : (d.flip.flip.comp d.flip).top = (linkState κ hκ).1 :=
    funext (topHalf_stack_flipPartner d.flip.isPairing)
  obtain ⟨h1, h2⟩ := stack_topHalf_congr (d.flip.flip.comp d.flip).isPairing d.flip.isPairing
    g.isPairing (topHalf_stack_flipPartner d.flip.isPairing)
  have h3 : d.flip.comp g = (g.comp d).flip := by rw [Diagram.flip_comp, hgf]
  have h4 : d.flip.loops g = g.loops d := by rw [← Diagram.loops_flip g d, hgf]
  rw [LinkState.concat_eq _ _ htop]
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) ?_
  · have h5 : g.comp d = ⟨(κ.cupCap k).1, isDiagram_cupCap hκ k⟩ :=
      Subtype.ext (congrArg Prod.fst hs)
    refine (h2 j).trans ?_
    change (d.flip.comp g).top j = (Diagram.flip ⟨(κ.cupCap k).1, _⟩).top j
    rw [h3, h5]
  · exact h1.trans (h4.trans (congrArg Prod.snd hs))

/-- The pairing `TangleB.RawPD.Matching.cupCap k κ` is the result of the `k`-th generator of the
Temperley–Lieb algebra on the crossingless pairing `κ`. In the link module
`TemperleyLiebB.linkModule`, over every ring and for every loop value `δ`, the generator sends the
link state of `κ` to that of `κ.cupCap k`, with the factor `δ` when `κ` joins the points `k` and
`k + 1`. -/
theorem gen_smul_linkState (R : Type u) [CommRing R] (δ : R) (κ : RawPD.Matching N)
    (hκ : IsDiagram ⇑κ.1) (k : Fin (2 * N - 1)) :
    TL.gen R δ k (succ_lt k) • linkModule.of R δ (Finsupp.single (linkState κ hκ) 1) =
      linkModule.of R δ (Finsupp.single (linkState (κ.cupCap k) (isDiagram_cupCap hκ k))
        (if κ.1 (RawPD.endL k) = RawPD.endR k then δ else 1)) := by
  refine (linkAct_single_single R δ (Diagram.cupCap k (succ_lt k)) (linkState κ hκ) 1 1).trans ?_
  rw [concat_cupCap]
  split_ifs <;> simp <;> rfl

/-- The linear functional on the link module with loop value `q + q⁻¹` that a function `F` of
pairings defines: its value is `F κ` at the link state of a crossingless pairing `κ`, and zero at
the link states with defects. -/
noncomputable def functional (F : RawPD.Matching N → ℤ[T;T⁻¹]) :
    linkModule ℤ[T;T⁻¹] (T 1 + T (-1)) (2 * N) →+ ℤ[T;T⁻¹] :=
  (Finsupp.linearCombination ℤ[T;T⁻¹] fun s : LinkState (2 * N) =>
    if h : ∀ i, s.1 i ≠ i then F (pairing s h) else 0).toAddMonoidHom

theorem functional_single (F : RawPD.Matching N → ℤ[T;T⁻¹]) (κ : RawPD.Matching N)
    (hκ : IsDiagram ⇑κ.1) (r : ℤ[T;T⁻¹]) :
    functional F (linkModule.of _ _ (Finsupp.single (linkState κ hκ) r)) = r * F κ := by
  refine (Finsupp.linearCombination_single _ _ _).trans (congrArg (r * ·) ?_)
  refine (dif_pos (linkStateEquiv N ⟨κ, hκ⟩).2).trans (congrArg F ?_)
  exact congrArg Subtype.val ((linkStateEquiv N).symm_apply_apply ⟨κ, hκ⟩)

/-- The operator `TangleB.RawPD.capOp k` on the functions of pairings is the transpose of the `k`-th
generator of the Temperley–Lieb algebra on the link module `TemperleyLiebB.linkModule` with loop
value `q + q⁻¹`: the value of `capOp k F` at a crossingless pairing `κ` is the value of `F`,
extended linearly, at the product of the generator with the link state of `κ`. -/
theorem capOp_apply_eq (F : RawPD.Matching N → ℤ[T;T⁻¹]) (κ : RawPD.Matching N)
    (hκ : IsDiagram ⇑κ.1) (k : Fin (2 * N - 1)) :
    RawPD.capOp k F κ = functional F (TL.gen ℤ[T;T⁻¹] (T 1 + T (-1)) k (succ_lt k) •
      linkModule.of _ _ (Finsupp.single (linkState κ hκ) 1)) := by
  rw [gen_smul_linkState, functional_single, RawPD.capOp_apply]

end Published.Links.PairingAction
