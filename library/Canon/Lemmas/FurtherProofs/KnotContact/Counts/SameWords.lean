/-
Equal discs of a link have equal words.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.KnotContact.LinkArcs

/-!
# The words of equal discs

The class of a boundary arc is read off a lift of the arc.  Two discs that are the same up to an
affine change of the variable and a scaling of the covectors have the same lifts.

## Main results

* `KnotContact.LinkDisc.IsSame.hasKnotWord`: equal discs have equal words.
* `KnotContact.LinkDisc.HasKnotWord.eq`: a disc has one word.
-/

open Set Filter Topology ContactCurves.ConormalDGA

noncomputable section

namespace KnotContact.LinkDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {D E : LinkDisc K p J}
  {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}

/-- Equal discs have equal words. -/
theorem IsSame.hasKnotWord (h : D.IsSame E) {lo m : ℕ} {β : Fin (m + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin m → {c : LinkChord K p // c.IsPure}} (hD : D.HasKnotWord N coord lo β b) :
    E.HasKnotWord N coord lo β b := by
  obtain ⟨k, x, hx, σ, u, top, chord, h0, h1, h2, h3, h4, h5, h6, h7⟩ := E
  obtain ⟨r, hr, t, c, hc, e, ht, hi, hE⟩ := h
  dsimp only at e ht hi hE
  subst e ht
  obtain rfl : chord = D.chord := funext fun i => (hi i).1
  obtain rfl : σ = D.isPositive := funext fun i => (hi i).2.1
  replace hi : ∀ i, D.puncture i = r * x i + t := fun i => (hi i).2.2
  obtain ⟨hm, hb, hβ⟩ := hD
  refine ⟨hm, hb, fun i => ?_⟩
  obtain ⟨hN, hc', lift, hlift, hp, hbegin, hend⟩ := hβ i
  set j : Fin (D.arity + 1) := ⟨lo + i, by omega⟩ with hj
  set E : LinkDisc K p J :=
    ⟨_, x, hx, D.isPositive, u, D.top, D.chord, h0, h1, h2, h3, h4, h5, h6, h7⟩
  have harc (s : ℝ) (hs : s ∈ E.arc j) : r * s + t ∈ D.arc j := fun i => by
    have hs := hs i
    rw [hi]
    exact ⟨fun h => by linarith [mul_lt_mul_of_pos_left (hs.1 h) hr],
      fun h => by linarith [mul_lt_mul_of_pos_left (hs.2 h) hr]⟩
  refine ⟨hN, hc', fun s => lift (r * s + t), hlift.comp (by fun_prop) harc, fun s hs => ?_,
    hbegin.comp ?_, hend.comp ?_⟩
  · have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => by
      have h := Complex.ofReal_injective h
      obtain h' | h' := lt_or_ge (i : ℕ) j
      exacts [((hs i).1 h').ne' h, ((hs i).2 h').ne h]⟩
    rw [hp _ (harc s hs)]
    change _ = ((u s).1, direction (u s))
    rw [hE s hs', direction_smul hc]
    push_cast
    rfl
  · rw [LinkDisc.arcBegin, LinkDisc.arcBegin]
    split_ifs with h
    · rw [hi]
      exact (tendsto_lineMap hr t _).2.2.2
    · exact (tendsto_lineMap hr t 0).2.1
  · rw [LinkDisc.arcEnd, LinkDisc.arcEnd]
    split_ifs with h
    · rw [hi]
      exact (tendsto_lineMap hr t _).2.2.1
    · exact (tendsto_lineMap hr t 0).1

/-- A disc has one word. -/
theorem HasKnotWord.eq {lo m : ℕ} {β β' : Fin (m + 1) → Multiplicative (ℤ × ℤ)}
    {b b' : Fin m → {c : LinkChord K p // c.IsPure}} (h : D.HasKnotWord N coord lo β b)
    (h' : D.HasKnotWord N coord lo β' b') : β = β' ∧ b = b' := by
  obtain ⟨hm, hb, hβ⟩ := h
  obtain ⟨_, hb', hβ'⟩ := h'
  refine ⟨funext fun i => ?_, funext fun i => Subtype.ext ((hb i).2.symm.trans (hb' i).2)⟩
  obtain ⟨hN, -, f, hf, hfp, hf0, hf1⟩ := hβ i
  obtain ⟨-, -, g, hg, hgp, hg0, hg1⟩ := hβ' i
  set j : Fin (D.arity + 1) := ⟨lo + i, by omega⟩ with hj
  have := D.arcBegin_neBot j
  have := D.arcEnd_neBot j
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (D.arc_mem_arcBegin j)
  -- the two lifts differ by a constant, which is zero
  have h1 : ∀ s ∈ D.arc j, f s - g s = f t - g t := fun s hs =>
    lift_sub_const hN (D.isPreconnected_arc j) hf hg
      (fun r hr => (hfp r hr).trans (hgp r hr).symm) hs ht
  have h2 : f t - g t = 0 := by
    have h3 := hf0.sub hg0
    rw [sub_self] at h3
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h3
      (eventually_of_mem (D.arc_mem_arcBegin j) fun s hs => (h1 s hs).symm)
  have h3 := add_left_cancel (tendsto_nhds_unique_of_eventuallyEq hf1 hg1
    (eventually_of_mem (D.arc_mem_arcEnd j) fun s hs => sub_eq_zero.1 ((h1 s hs).trans h2)))
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_eq_mul_left_iff, Int.cast_inj,
    Real.two_pi_pos.ne', or_false] at h3
  exact Multiplicative.toAdd.injective (Prod.ext h3.1 h3.2)

end KnotContact.LinkDisc
