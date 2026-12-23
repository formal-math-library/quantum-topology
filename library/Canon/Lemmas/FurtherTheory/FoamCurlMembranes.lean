/-
Membranes between the resolutions of a curl that act by maps that are not zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZip

/-!
# Membranes at a curl of any colour and sign

A membrane between two resolutions of a curl acts over `ℚ` by a map that is not zero as soon as
there are colourings of the two webs that differ by one pigment along it.  This gives the zip at a
negative curl for `gl_2` and both steps of a curl of colour `2` for `gl_4`.

* `FurtherTheory.curl_foamMap_ne_zero`: the criterion.
* `FurtherTheory.zip_negative_ne_zero`: the zip at a negative curl.
* `FurtherTheory.colour_two_thick_ne_zero`, `FurtherTheory.colour_two_middle_ne_zero`: colour `2`.
-/

namespace FurtherTheory

set_option maxSynthPendingDepth 3

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness GlFoam.IntegerWebs GlFoam.ResolutionValues

/-- The condition on a table of pigments to colour the resolution `v` of a curl of colour `k`. -/
abbrev Colours (k v : ℕ) {N : ℕ} (g : Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin N)) : Prop :=
  (∀ x, (g x).card = curlThickness k v x) ∧
    (∀ y i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if curlEnd x = curlStart y then 1 else 0) -
        if curlStart x = curlStart y then 1 else 0) = 0) ∧
    ∀ y i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if curlEnd x = curlEnd y then 1 else 0) - if curlStart x = curlEnd y then 1 else 0) = 0

variable {pos : Bool} {k : ℕ} {hk : 0 < k} {N : ℕ}

/-- A table that colours gives a colouring of the resolution. -/
theorem curl_isColouring {r : (curl pos k hk).State} {v : ℕ} (hr : (r (0 : Fin 1) : ℕ) = v)
    {g : Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin N)} (hg : Colours k v g) :
    ∃ γ, ((curl pos k hk).resolution r).IsColouring γ ∧
      (curl pos k hk).pieceColour r γ = g := by
  let D := curl pos k hk
  have hc : ∀ x, (g x).card = D.pieceThickness r x := fun x => by
    rw [curl_piece_thickness, hr]
    exact hg.1 x
  refine ⟨_, (D.isColouring_pieces_iff hc).2 fun p i => ?_, D.pieceColour_comp hc⟩
  by_cases hp : ∃ y, D.pieceTail y = p
  · obtain ⟨y, rfl⟩ := hp
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (hg.2.1 y i)
    simp only [D, (curl_piece_ends x).1, (curl_piece_ends x).2, (curl_piece_ends y).1,
      halfPoint_injective.eq_iff]
  by_cases hp' : ∃ y, D.pieceHead y = p
  · obtain ⟨y, rfl⟩ := hp'
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (hg.2.2 y i)
    simp only [D, (curl_piece_ends x).1, (curl_piece_ends x).2, (curl_piece_ends y).2,
      halfPoint_injective.eq_iff]
  simp only [not_exists] at hp hp'
  exact Finset.sum_eq_zero fun x _ => by
    have h1 := hp x
    have h2 := hp' x
    simp [D] at h1 h2
    simp [D, h1, h2]

/-- **The criterion.**  Two colourings that differ by the pigment `a` along a membrane make it act
by a map that is not zero. -/
theorem curl_foamMap_ne_zero {r r' : (curl pos k hk).State} {v v' : ℕ}
    (hr : (r (0 : Fin 1) : ℕ) = v) (hr' : (r' (0 : Fin 1) : ℕ) = v')
    {g g' : Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin N)} (hg : Colours k v g) (hg' : Colours k v' g')
    (x : Fin 6 ⊕ Fin 1 × Fin 8) (hx : curlThickness k v' x ≠ curlThickness k v x) (a : Fin N)
    (ha : ∀ x i, (if i ∈ g' x then (1 : ℤ) else 0) = (if i ∈ g x then 1 else 0) +
      if a = i then (curlThickness k v' x : ℤ) - curlThickness k v x else 0)
    {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl pos k hk).resolution r) ((curl pos k hk).resolution r') P) :
    StateSpace.foamMap N ℚ (FoamBetween.membrane hs) ≠ 0 := by
  classical
  have hd : ∀ s, HasDualFamilies N ((curl pos k hk).resolution s) :=
    (curl pos k hk).hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
      (Brick.brickMoves_hasDualFamilies N)
  obtain ⟨γ, hγ, hb⟩ := curl_isColouring hr hg
  obtain ⟨γ', hγ', hb'⟩ := curl_isColouring hr' hg'
  refine StateSpace.foamMap_ne_zero_of_colourMatrix (hd r) (hd r') _
    ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
    (DrawnDiagram.colourMatrix_membrane_ne_zero hs (x := x)
      (by rwa [curl_piece_thickness, curl_piece_thickness, hr, hr']) hγ hγ' (a := a) ?_)
  rw [hb, hb']
  intro y i
  rw [curl_piece_thickness, curl_piece_thickness, hr, hr']
  exact ha y i

/-- The pigments `A` from the upper left of a curl back to the lower right, `B` on the other loop,
and the pigments of the five inner pieces of a resolution. -/
def curlTable {N : ℕ} (A B up₁ up₂ rung₁ rung₂ : Finset (Fin N)) :
    Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin N) :=
  Sum.elim ![∅, A, A, ∅, B, B] fun x => ![B, A, up₁, up₂, rung₁, rung₂, A, B] x.2

variable {r r' : (curl pos 1 one_pos).State}

/-- For `gl_2` the zip from the smoothing of a curl to the thick resolution is not zero. -/
theorem zip_negative_ne_zero (hr : (r (0 : Fin 1) : ℕ) = 0) (hr' : (r' (0 : Fin 1) : ℕ) = 1)
    {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl pos 1 one_pos).resolution r) ((curl pos 1 one_pos).resolution r') P) :
    StateSpace.foamMap 2 ℚ (FoamBetween.membrane hs) ≠ 0 :=
  curl_foamMap_ne_zero hr hr' (g := curlTable {0} {1} {1} {0} ∅ ∅)
    (g' := curlTable {0} {1} {0, 1} ∅ {0} {0}) (by decide +kernel) (by decide +kernel)
    (.inr (0, 2)) (by decide) 0 (by decide +kernel) hs

/-- For `gl_4` the step of a curl of colour `2` from the thickest resolution is not zero. -/
theorem colour_two_thick_ne_zero {r r' : (curl pos 2 two_pos).State}
    (hr : (r (0 : Fin 1) : ℕ) = 2) (hr' : (r' (0 : Fin 1) : ℕ) = 1) {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl pos 2 two_pos).resolution r) ((curl pos 2 two_pos).resolution r') P) :
    StateSpace.foamMap 4 ℚ (FoamBetween.membrane hs) ≠ 0 :=
  curl_foamMap_ne_zero hr hr' (g := curlTable {0, 1} {2, 3} {0, 1, 2, 3} ∅ {0, 1} {0, 1})
    (g' := curlTable {0, 1} {2, 3} {1, 2, 3} {0} {1} {1}) (by decide +kernel) (by decide +kernel)
    (.inr (0, 2)) (by decide) 0 (by decide +kernel) hs

/-- For `gl_4` the step of a curl of colour `2` from the middle resolution is not zero. -/
theorem colour_two_middle_ne_zero {r r' : (curl pos 2 two_pos).State}
    (hr : (r (0 : Fin 1) : ℕ) = 1) (hr' : (r' (0 : Fin 1) : ℕ) = 0) {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl pos 2 two_pos).resolution r) ((curl pos 2 two_pos).resolution r') P) :
    StateSpace.foamMap 4 ℚ (FoamBetween.membrane hs) ≠ 0 :=
  curl_foamMap_ne_zero hr hr' (g := curlTable {0, 1} {2, 3} {1, 2, 3} {0} {1} {1})
    (g' := curlTable {0, 1} {2, 3} {2, 3} {0, 1} ∅ ∅) (by decide +kernel) (by decide +kernel)
    (.inr (0, 2)) (by decide) 1 (by decide +kernel) hs

end FurtherTheory
