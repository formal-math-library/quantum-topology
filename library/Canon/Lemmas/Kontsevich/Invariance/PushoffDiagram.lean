/-
The chord diagram of the word of the slabs of a frame of push-offs.
-/
import Canon.Lemmas.Kontsevich.Invariance.PushoffSlabs
import Canon.Lemmas.Kontsevich.Invariance.EdgeDiagram
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# The chord diagram of the word of the slabs of a frame of push-offs

A frame of horizontal push-offs of a singular curve gives, over a picture of its corner with all
signs true, a frame of slabs: one slab for each double point, around the height of the double
point, with the two edges of the picture that carry the two parameters of the double point.
Listing the slabs from the top gives a word of pairs of edges.  This file shows that the chord
diagram of this word is the chord diagram of the double points: the diagram of the chords that
join the two parameters of each double point on the circle of parameters.

## Main results

* `Kontsevich.Invariance.wordDiagram_word_pushoffSlabFrame`: the chord diagram of the word of
  the slabs is the chord diagram of the double points of the singular curve.
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Vassiliev

namespace IsPushoffFrame

variable {k : ℕ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
  {e : EuclideanSpace ℝ (Fin 3)} {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ}

/-- The points of the circle of parameters at the two parameters of the double points of a frame
of push-offs are pairwise distinct. -/
theorem toIcoMod_injective (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k)
    (β : Bool) (l' : Fin k) (β' : Bool)
    (h : ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (bif β then a l else b l)) =
      ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (bif β' then a l' else b l'))) :
    l = l' ∧ β = β' := by
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 (Prod.mk.inj h).2
  rw [zsmul_eq_mul] at hn
  have hsym : (bif β then a l else b l) - (bif β' then a l' else b l') =
      ((-n : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_neg, neg_mul, ← hn]
    ring
  cases β <;> cases β'
  · exact ⟨hF.chordParams.2.1 l l' ⟨-n, hsym⟩, rfl⟩
  · exact absurd ⟨n, hn⟩ (hF.chordParams.2.2 l' l)
  · exact absurd ⟨-n, hsym⟩ (hF.chordParams.2.2 l l')
  · exact ⟨hF.chordParams.1 l l' ⟨-n, hsym⟩, rfl⟩

end IsPushoffFrame

end Vassiliev

namespace Kontsevich

namespace Invariance

variable {k : ℕ}

variable {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)}
  {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ} {L : (Fin k → Bool) → Knot3} {M : Picture}
  {s : Fin (M.c + 1) → ℝ} {A B : Fin k → Fin M.c} {ord : Fin k → Fin k}

/-- The chord diagram of the word of the crossings of the slabs is the chord diagram
of the double points of the singular curve. -/
theorem wordDiagram_word_pushoffSlabFrame (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s)
    (hA : ∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ))
    (hB : ∀ l, ∃ m : ℤ, b l + m * (2 * Real.pi) ∈ Ioo (s (B l).castSucc) (s (B l).succ))
    (hord : Function.Bijective ord) (hanti : ∀ i j, i < j →
      max (κ (a (ord j) - δ) 2) (κ (a (ord j) + δ) 2) <
        min (κ (a (ord i) - δ) 2) (κ (a (ord i) + δ) 2)) :
    wordDiagram M.up (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).word =
      ofEndpoints fun (l : Fin k) (β : Bool) =>
        ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (bif β then a l else b l)) := by
  have hT := Real.two_pi_pos
  have hδ := hF.width_pos
  have hht : ∀ t, (L fun _ => true).height 0 t = κ t 2 := fun t =>
    congrFun (congrFun (height_pushoff hF hL fun _ => true) 0) t
  -- the level of a double point lies strictly inside its slab
  have hlev : ∀ l, κ (a l) 2 ∈ Ioo (min (κ (a l - δ) 2) (κ (a l + δ) 2))
      (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := fun l => by
    rw [← hF.image_window_Ioo l]
    exact ⟨a l, ⟨by linarith, by linarith⟩, rfl⟩
  -- the levels of the slabs decrease along the list
  have hτ : StrictAnti fun j => κ (a (ord j)) 2 := fun i j hij =>
    ((hlev (ord j)).2.trans (hanti i j hij)).trans (hlev (ord i)).1
  -- the points of the two edges of a double point at its level
  choose mA hmA using hA
  choose mB hmB using hB
  have hxA : ∀ l, a l + mA l * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ) :=
    fun l => hmA l (a l) ⟨by linarith, by linarith⟩
  have hpA : ∀ l, edgeParam (L fun _ => true) s (A l) (κ (a l) 2) =
      a l + mA l * (2 * Real.pi) := fun l => edgeParam_height_add hF hL hP (hxA l)
  have hpB : ∀ l, edgeParam (L fun _ => true) s (B l) (κ (a l) 2) =
      b l + mB l * (2 * Real.pi) := fun l => by
    rw [hF.apply_eq l]
    exact edgeParam_height_add hF hL hP (hmB l)
  have halA : ∀ l, M.Alive (A l) (κ (a l) 2) := fun l => by
    have h := hP.alive_height (hxA l)
    rwa [hht, hF.apply_add_int_mul] at h
  have halB : ∀ l, M.Alive (B l) (κ (a l) 2) := fun l => by
    have h := hP.alive_height (hmB l)
    rwa [hht, hF.apply_add_int_mul, ← hF.apply_eq l] at h
  -- the two edges of a double point are different
  have hne : ∀ l, A l ≠ B l := fun l hAB => by
    have h2 := hmB l
    rw [← hAB] at h2
    have h3 : a l + mA l * (2 * Real.pi) = b l + mB l * (2 * Real.pi) := by
      refine hP.injOn_height (A l) (hxA l) h2 ?_
      rw [hht, hht, hF.apply_add_int_mul, hF.apply_add_int_mul, hF.apply_eq l]
    refine hF.chordParams.2.2 l l ⟨mB l - mA l, ?_⟩
    rw [Int.cast_sub, sub_mul]
    linarith
  -- the points of the circle at the parameters of the double points
  set Q : Fin k → Bool → Fin 1 × ℝ := fun l β =>
    ((0 : Fin 1), toIcoMod hT 0 (bif β then a l else b l)) with hQ
  have hptA : ∀ l, edgePoint (L fun _ => true) s (A l) (κ (a l) 2) = Q l true := fun l => by
    rw [edgePoint, hpA, ← zsmul_eq_mul, toIcoMod_add_zsmul]
    rfl
  have hptB : ∀ l, edgePoint (L fun _ => true) s (B l) (κ (a l) 2) = Q l false := fun l => by
    rw [edgePoint, hpB, ← zsmul_eq_mul, toIcoMod_add_zsmul]
    rfl
  -- the word of the slabs
  set w : Fin k → Fin M.c × Fin M.c := fun j =>
    (min (A (ord j)) (B (ord j)), max (A (ord j)) (B (ord j))) with hw
  have hwlt : ∀ j, (w j).1 < (w j).2 := fun j => min_lt_max.2 (hne (ord j))
  have hwal : ∀ j, M.Alive (w j).1 (κ (a (ord j)) 2) ∧ M.Alive (w j).2 (κ (a (ord j)) 2) := by
    intro j
    rcases le_total (A (ord j)) (B (ord j)) with h | h
    · simp only [hw, min_eq_left h, max_eq_right h]
      exact ⟨halA _, halB _⟩
    · simp only [hw, min_eq_right h, max_eq_left h]
      exact ⟨halB _, halA _⟩
  -- the chord of a letter of the word joins the two parameters of its double point
  have hch : ∀ j, ∃ β, edgeChord (L fun _ => true) s (w j) (κ (a (ord j)) 2) =
      (Q (ord j) β, Q (ord j) (!β)) := by
    intro j
    rcases le_total (A (ord j)) (B (ord j)) with h | h
    · have hw1 : w j = (A (ord j), B (ord j)) := by
        simp only [hw, min_eq_left h, max_eq_right h]
      rcases edgeChord_eq_or (L fun _ => true) s (A (ord j)) (B (ord j)) (κ (a (ord j)) 2)
        with h1 | h1
      · refine ⟨true, ?_⟩
        rw [hw1, h1, hptA, hptB]
        rfl
      · refine ⟨false, ?_⟩
        rw [hw1, h1, hptA, hptB]
        rfl
    · have hw1 : w j = (B (ord j), A (ord j)) := by
        simp only [hw, min_eq_right h, max_eq_left h]
      rcases edgeChord_eq_or (L fun _ => true) s (B (ord j)) (A (ord j)) (κ (a (ord j)) 2)
        with h1 | h1
      · refine ⟨false, ?_⟩
        rw [hw1, h1, hptA, hptB]
        rfl
      · refine ⟨true, ?_⟩
        rw [hw1, h1, hptA, hptB]
        rfl
  choose f hf using hch
  have hsw : (fun j b => bif b then (edgeChord (L fun _ => true) s (w j) (κ (a (ord j)) 2)).2
      else (edgeChord (L fun _ => true) s (w j) (κ (a (ord j)) 2)).1) =
      fun j b => Q (Equiv.ofBijective ord hord j) (xor (f j) b) := by
    funext j b
    rw [hf j]
    cases b <;> simp
  show wordDiagram M.up w = ofEndpoints Q
  rw [← hP.ofEndpoints_edgeChord hτ w hwlt hwal, hsw,
    ofEndpoints_relabel Q hF.toIcoMod_injective (Equiv.ofBijective ord hord) f]

end Invariance

end Kontsevich

end
