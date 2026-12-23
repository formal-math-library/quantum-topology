/-
The circles of planar words and pairs of words spanned by one map.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockForms
import Canon.Lemmas.FoamCategories.Kirby.SpannedRegions

/-!
# Circles of planar words

A planar word closes a number of circles.  Caps and then cups close none, a small circle at the
top one.  Two planar words with few circles in all, compared with the degree, form a spanned pair.

## Main definitions

* `FoamCat.HasLoops`: the number of circles of a planar word.

## Main results

* `FoamCat.isSpannedPair_of_loops`: few circles.
-/

open BarNatan

namespace FoamCat

open TemperleyLiebB (Diagram)
open PlanarPiece

variable {k : Type} [CommRing k] {n : ℕ} {u v w w' : List PlanarPiece} {l l' : ℕ}

variable (k) in
/-- The planar word closes `l` circles. -/
def HasLoops (n : ℕ) (w : List PlanarPiece) (l : ℕ) : Prop :=
  ∃ (b : ℕ) (D : Diagram n b), HasSmoothing k n w D l

/-- Caps followed by cups close no circle. -/
theorem IsCapsCups.hasLoops (h : IsCapsCups n w) : HasLoops k n w 0 :=
  h.exists_hasSmoothing k

/-- A small circle at the top. -/
theorem HasLoops.circle_above (h : HasLoops k n w l) {j : ℕ} (hj : j ≤ wordAfter n w) :
    HasLoops k n (w ++ [.cup j, .cap j]) (l + 1) := by
  obtain ⟨b, D, hD⟩ := h
  rw [hD.wordAfter_eq] at hj
  exact ⟨b, _, by
    simpa [Diagram.loops_id_right] using hD.insert_circle (HasSmoothing.nil (k := k) b) hj⟩

/-- Planar words whose smoothings have disks of small degree, whatever their strands above. -/
theorem isSpannedPair_of_hasSmoothing {δ : ℤ} {b b' : ℕ} {D : Diagram n b} {D' : Diagram n b'}
    (h : HasSmoothing k n u D l) (h' : HasSmoothing k n v D' l') (e : WordMove n w u)
    (e' : WordMove n w' v)
    (hd : ∀ (hb : b' = b) (O O' : Smoothing (n + b)), O.toDiagram = D → O.loopCount = l →
      O'.toDiagram = hb ▸ D' → O'.loopCount = l' → (bareDisks O O').deg ≤ δ + 1) :
    IsSpannedPair k δ n w w' := by
  intro c hc hc'
  have hb : b = c := by rw [← h.wordAfter_eq, e.wordAfter_eq, hc]
  have hb' : b' = c := by rw [← h'.wordAfter_eq, e'.wordAfter_eq, hc']
  subst hb hb'
  exact isSpannedPair_of_smoothing (v := []) (fun p hp => by simp at hp)
    (e.trans (.of_eq (List.append_nil u).symm)) (e'.trans (.of_eq (List.append_nil v).symm)) h h'
    (hd rfl) _ hc hc'

/-- **Few circles**: planar words with at most `δ + 1` circles in all. -/
theorem isSpannedPair_of_loops {δ : ℤ} (h : HasLoops k n u l) (h' : HasLoops k n v l')
    (e : WordMove n w u) (e' : WordMove n w' v) (hl : (l : ℤ) + l' ≤ δ + 1) :
    IsSpannedPair k δ n w w' := by
  obtain ⟨b, D, hD⟩ := h
  obtain ⟨b', D', hD'⟩ := h'
  refine isSpannedPair_of_hasSmoothing hD hD' e e' fun hb O O' _ h₁ _ h₂ => ?_
  have := degree_bareDisks_le O O'
  rw [deg_bareDisks, ← degree_bareDisks]
  change Fintype.card O.Loop = l at h₁
  change Fintype.card O'.Loop = l' at h₂
  omega

end FoamCat
