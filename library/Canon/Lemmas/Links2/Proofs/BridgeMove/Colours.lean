import Canon.Lemmas.BorderedKnot.Invariance.WordPairing
import Canon.Lemmas.Links2.Proofs.BridgeMove.Rows

/-!
# Colours of the strands of a word without circles

In a word of pieces without closed circles every strand meets the last line.  So colours that are
constant along the strands vanish if they vanish on the last line.

## Main results

* `Published2.Links.BridgeMove.eq_false_of_isCircleFree`: colours of a word without circles.
-/

open BorderedKnot Diagram Finset

namespace Published2.Links.BridgeMove

/-- The colours `P` of the `m` points above a piece and `Q` of those below it are constant along the
strands of the piece. -/
def IsColoured : Piece → ℕ → (ℕ → Bool) → (ℕ → Bool) → Prop
  | (.max, c, _), m, P, Q => Q c = Q (c + 1) ∧ ∀ t ∈ Icc 1 m, P t = Q (shiftUp c t)
  | (.min, c, _), m, P, Q => ∀ t ∈ Icc 1 m, P t = fillEnds c (P c) (P c) Q t
  | (_, c, _), m, P, Q => ∀ t ∈ Icc 1 m, P t = Q (Equiv.swap c (c + 1) t)

variable {x : Piece} {k l m : List Bool} {f : ℕ → ℕ} {P Q : ℕ → Bool}

/-- Colours that agree on the pairs above a piece agree on the pairs below it. -/
theorem respectsPairs_of_isColoured (hx : x.nextLine k = some m) (hf : IsPairedLine k.length f)
    (hP : RespectsPairs k.length f P) (h : IsColoured x k.length P Q) :
    IsPairedLine m.length (x.pairingBelow f) ∧
      RespectsPairs m.length (x.pairingBelow f) Q := by
  classical
  have hg : CountsPairs (fun χ => if RespectsPairs k.length f χ then 1 else 0) k.length f 1 :=
    fun χ => rfl
  obtain ⟨h1, h2⟩ := Piece.colourStep_spec hx hf hg
  refine ⟨h1, ?_⟩
  by_contra hne
  have h3 := h2 Q
  rw [if_neg hne] at h3
  have hR : ∀ χ : ℕ → Bool, (∀ t ∈ Icc 1 k.length, P t = χ t) → RespectsPairs k.length f χ :=
    fun χ hχ t ht => by rw [← hχ t ht, ← hχ _ (hf t ht).1, hP t ht]
  have hid := (Piece.nextLine_spec hx).1
  obtain ⟨e, c, u⟩ := x
  cases e with
  | id => exact hid rfl
  | max =>
    simp [Piece.colourStep, h.1] at h3
    exact h3 (hR _ h.2)
  | min =>
    have := hR _ h
    cases hc : P c <;> simp [Piece.colourStep, hc] at this h3 <;> simp [this] at h3
  | crossPos | crossNeg =>
    simp [Piece.colourStep] at h3
    exact h3 (hR _ h)

/-- Colours that vanish below a piece vanish above it, unless the piece is a minimum that joins the
two points of a pair. -/
theorem eq_false_above (hx : x.nextLine k = some m) (hf : IsPairedLine k.length f)
    (hP : RespectsPairs k.length f P) (h : IsColoured x k.length P Q)
    (hfree : x.1 = .min → f x.2.1 ≠ x.2.1 + 1) (hQ : ∀ t ∈ Icc 1 m.length, Q t = false) :
    ∀ t ∈ Icc 1 k.length, P t = false := by
  obtain ⟨hid, hc, hck, hlen, -⟩ := Piece.nextLine_spec hx
  obtain ⟨e, c, u⟩ := x
  simp only at hid hc hck hlen hfree
  intro t ht
  cases e with
  | id => exact absurd rfl hid
  | max =>
    simp only [Elementary.ends] at hlen
    rw [h.2 t ht]
    rw [mem_Icc] at ht
    refine hQ _ (mem_Icc.2 ?_)
    rw [shiftUp]
    split_ifs <;> omega
  | min =>
    simp only [Elementary.ends] at hck hlen
    have hdrop : ∀ s ∈ Icc 1 k.length, s ≠ c → s ≠ c + 1 → P s = false := fun s hs h1 h2 => by
      rw [h s hs, fillEnds, if_neg h1, if_neg h2]
      rw [mem_Icc] at hs
      refine hQ _ (mem_Icc.2 ?_)
      rw [dropEnds]
      split_ifs <;> omega
    have hcm : c ∈ Icc 1 k.length := mem_Icc.2 ⟨hc, by omega⟩
    have hPc : P c = false := by
      obtain ⟨h1, -, h3⟩ := hf c hcm
      rw [← hP c hcm]
      exact hdrop _ h1 h3 (hfree rfl)
    by_cases h1 : t = c
    · rw [h1, hPc]
    by_cases h2 : t = c + 1
    · rw [h t ht, fillEnds, if_neg h1, if_pos h2, hPc]
    · exact hdrop t ht h1 h2
  | crossPos | crossNeg =>
    simp only [Elementary.ends] at hck hlen
    rw [h t ht]
    rw [mem_Icc] at ht
    refine hQ _ (mem_Icc.2 ?_)
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- **Colours of a word without circles**: if they are constant along the strands and vanish on the
last line, they vanish on all lines. -/
theorem eq_false_of_isCircleFree : ∀ {w : List Piece} {l m : List Bool} {f : ℕ → ℕ}
    {Z : ℕ → ℕ → Bool}, lineAfter w l = some m → IsPairedLine l.length f →
      RespectsPairs l.length f (Z 0) → IsCircleFree f w →
        (∀ i x k, w[i]? = some x → (linesBelow w l)[i]? = some k →
          IsColoured x k.length (Z i) (Z (i + 1))) →
        (∀ t ∈ Icc 1 m.length, Z w.length t = false) →
          ∀ i k, (linesBelow w l)[i]? = some k → ∀ t ∈ Icc 1 k.length, Z i t = false
  | [], l, m, f, Z, h, _, _, _, _, hZ, i, k, hk => by
    obtain rfl : l = m := Option.some.inj h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = k := by
      cases i <;> simp [linesBelow] at hk
      exact ⟨rfl, hk⟩
    exact hZ
  | x :: w, l, m, f, Z, h, hf, h0, hfree, hcol, hZ, i, k, hk => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    have hx := hcol 0 x l rfl rfl
    simp only [linesBelow, hn, Option.getD_some] at hcol hk
    obtain ⟨hf', h0'⟩ := respectsPairs_of_isColoured hn hf h0 hx
    have ih := eq_false_of_isCircleFree (Z := fun i => Z (i + 1)) h hf' h0' hfree.2
      (fun i y j hy hj => hcol (i + 1) y j hy hj) hZ
    cases i with
    | zero =>
      obtain rfl : l = k := by simpa using hk
      refine eq_false_above hn hf h0 hx hfree.1 (ih 0 n ?_)
      rw [linesBelow_eq_cons]
      rfl
    | succ i => exact ih i k hk

end Published2.Links.BridgeMove
