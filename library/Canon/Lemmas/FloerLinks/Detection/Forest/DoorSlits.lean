/-
Lemmas only: the squares of the levels `0` and `1` at a piece of a door.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Pairing
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedBorder

/-!
# Slits at the doors

At a piece of the door of a square of level `0` there is one refined square of level `1` when the
door is on the curve (`FloerLinks.Detection.TonguePlan.existsUnique_slit_piece`); otherwise
the square from which the tongue comes has level `0` and no square there has level `1`
(`FloerLinks.Detection.TonguePlan.slit_piece_of_parent`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ} {k : ℕ} {x y : Vertex}

namespace TonguePlan

/-- **The door of a root** has one refined square of level `1` on each piece. -/
theorem existsUnique_slit_piece (P : TonguePlan S next sq τ)
    (h : IsSampledChain lo hi S next sq τ lev) {t : ι} (hr : P.rank t = 0)
    (hp : IsPiece k (P.doorStart t) (P.doorStop t) x y) :
    ∃! r : ι × Fin k × Fin k,
      lev r.1 = 1 ∧ edgeSign (refinedSquare k sq) (fun x => τ x.1) r x y ≠ 0 := by
  obtain ⟨t₀, t₁, l₀, l₁, -, e₁, hall⟩ := h.knot _ _ ((P.curveChain_door_iff t).2 hr)
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
  refine ⟨g t₁, ⟨by rw [hg₁, l₁], by rw [hg₂, e₁]; exact (P.curveChain_door_iff t).2 hr⟩,
    fun r hr' => ?_⟩
  have e := hg₃ r hr'.2
  have hne := hr'.2
  rw [e, hg₂] at hne
  rcases hall _ hne with e' | e' <;> rw [e'] at e
  · exact absurd hr'.1 (by rw [e, hg₁, l₀]; decide)
  · exact e

/-- **The door of a child of level `0`** is entered from level `0`, and no piece of it has a
square of level `1`. -/
theorem slit_piece_of_parent (P : TonguePlan S next sq τ)
    (h : IsSampledChain lo hi S next sq τ lev) {t p : ι} (hl : lev t = 0)
    (ho : P.Owns p (P.doorStart t) (P.doorStop t))
    (he : edgeSign sq τ p (P.doorStart t) (P.doorStop t) = -1)
    (hp : IsPiece k (P.doorStart t) (P.doorStop t) x y) :
    lev p = 0 ∧ ∀ s : ι × Fin k × Fin k, lev s.1 = 1 →
      edgeSign (refinedSquare k sq) (fun x => τ x.1) s x y = 0 := by
  obtain ⟨hc, halone⟩ := P.alone _ _ _ ho
  have ht := P.edgeSign_door t
  obtain ⟨r, r', hlev, hr, hr', hothers⟩ := h.edges _ _ t hc (by rw [ht]; decide)
  obtain ⟨hlr, hpl⟩ : lev r = 0 ∧ lev p = 0 := by
    by_cases htr : t = r
    · subst htr
      exact ⟨hl, by rw [← halone.2 r' (by rw [hr', ht, he]), ← hlev, hl]⟩
    by_cases htr' : t = r'
    · subst htr'
      exact ⟨hlev.trans hl, by rw [← halone.2 r (by omega), hlev, hl]⟩
    · have := (hothers t (by rw [ht]; decide) htr htr').1
      omega
  refine ⟨hpl, fun s hs => hp.edgeSign_eq_zero (fun q hq => ?_) hs⟩
  by_contra hne
  by_cases hqr : q = r
  · subst hqr
    omega
  by_cases hqr' : q = r'
  · subst hqr'
    omega
  · have := (hothers q hne hqr hqr').1
    omega

end TonguePlan

end FloerLinks.Detection
