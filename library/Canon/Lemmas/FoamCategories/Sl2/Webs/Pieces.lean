/-
Composites of membranes and dots as pieces in a disc.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DrawnPieces
import Canon.Lemmas.FoamCategories.Sl2.Webs.Composites
import Canon.Lemmas.FoamCategories.Sl2.Webs.DrawnMovies

/-!
# Composites as pieces in a disc

A composite of membranes and dots in a frame of bricks, with the membranes inside it, is a piece of
foam in a disc round the frame.  The piece is the same in all closed webs that are the same there.

* `FoamCat.Sl2.IsComposite.exists_copy`: the surface of a composite is the same piece everywhere.
* `FoamCat.Sl2.IsComposite.exists_piece`: **composites are pieces.**
-/

open GlFoam GlFoam.Brick GlFoam.FoamBetween FloerLinks FloerLinks.TangleMaps
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m L a : ℕ} {U : Set (ℝ × ℝ)} {R : Set (ℤ × ℤ)} {H₀ H G : ℤ × ℤ →₀ ℤ} {l : List Move}
  {d : ℤ} {T : Continuation H₀ H}

/-- The degree of a membrane inside the frame depends only on the heights in the frame. -/
theorem SameRows.thinDegree_eq (h : SameRows m L a H G) {p : ℤ × ℤ}
    (hp : 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L) : thinDegree G p = thinDegree H p := by
  have key : ∀ k : Fin 6, G (hexNeighbour p k) = H (hexNeighbour p k) + (G (0, 0) - H (0, 0)) :=
    fun k => by
      have := h.sub_eq (hexNeighbour p k).1 (hexNeighbour p k).2
        (by fin_cases k <;> simp [hexNeighbour] <;> omega)
        (by fin_cases k <;> simp [hexNeighbour] <;> omega)
        (by fin_cases k <;> simp [hexNeighbour] <;> omega)
        (by fin_cases k <;> simp [hexNeighbour] <;> omega)
      linarith
  simp only [thinDegree, key, add_sub_add_right_eq_sub]

/-- A segment of the web between two bricks of the frame is in the disc. -/
theorem IsStraight.ends_mem (hU : IsLadderDisc m L a U) (h : IsStraight m L a H) {s : Segment}
    (hs : jump H s ≠ 0) (hl : leftBrick s ∈ ladderBricks m L)
    (hr : rightBrick s ∈ ladderBricks m L) : point (start s) ∈ U ∧ point (finish s) ∈ U := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hl
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hr
  match k with
  | 0 =>
    simp only [leftBrick, rightBrick] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have := h.cases hs
    constructor <;> apply hU.point_mem <;> omega
  | 1 | 2 =>
    simp only [leftBrick, rightBrick] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    constructor <;> apply hU.point_mem <;> omega

/-- A composite of membranes and dots is the same piece in a disc, whatever the webs are outside. -/
theorem IsComposite.exists_copy (hU : IsLadderDisc m L a U) (hR : R ⊆ ladderBricks m L)
    (h₀ : IsStraight m L a H₀) (h : IsComposite R l T d)
    (hl : ∀ p c, Move.membrane p c ∈ l → 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L) :
    AgreeOutside m L H₀ H ∧ ∃ Q : LocalTerm 2, HasInnerDots Q ∧ ∀ G₀, SameRows m L a H₀ G₀ →
      ∃ (G : ℤ × ℤ →₀ ℤ) (T' : Continuation G₀ G), IsCopy m L a U H₀ H Q T' ∧
        IsComposite R l T' d := by
  have inner : ∀ {Q R : LocalTerm 2}, HasInnerDots Q → R.dots = [] → HasInnerDots (stackTerm Q R) :=
    fun hQ hR => hQ.stackTerm fun d hd => by simp [hR] at hd
  induction h with
  | nil =>
    exact ⟨fun _ _ _ => rfl, productTerm 2 U (web H₀),
      fun d hd => by simp [productTerm, LocalTerm.dots] at hd,
      fun G₀ hG => ⟨G₀, _, IsCopy.refl hU hG, .nil⟩⟩
  | @membrane l H H' T d S p c h hpR hc hH' hS ih =>
    obtain ⟨ha, Q, hQ, hcopy⟩ := ih fun q e hq => hl q e (List.mem_append_left _ hq)
    have hp := hl p c (by simp)
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
    obtain ⟨r, k, hk, e⟩ : ∃ (r : Step m) (k : ℕ), k + 1 < L ∧
        p = (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) :=
      ⟨(1, ⟨(p.1 - 1).toNat, by omega⟩), (p.2 - 1).toNat, by omega,
        Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    obtain ⟨ha', P, hP, step⟩ := hS.exists_step hU r hk fun q d hd => by
      rw [← e]
      rcases Finsupp.single_eq_single_iff _ _ _ _ |>.1 (add_left_cancel (hH'.symm.trans hd)) with
        ⟨rfl, -⟩ | ⟨h, -⟩
      exacts [rfl, absurd h hc₀]
    refine ⟨fun i j hij => (ha' i j hij).trans (ha i j hij), _, inner hQ hP, fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    obtain ⟨G', S', hS', hcopy'⟩ := step hQ hT'
    refine ⟨G', _, hcopy', ?_⟩
    rw [← hT'.same.thinDegree_eq hp]
    refine hD.membrane hpR hc (add_right_cancel (b := H₀) ?_) hS'
    rw [hcopy'.heights, hH', ← add_assoc, ← hT'.heights, add_right_comm]
  | @dot l H T d h e hel her ih =>
    obtain ⟨ha, Q, hQ, hcopy⟩ := ih fun q c hq => hl q c (List.mem_append_left _ hq)
    have hs : (web H).tail e ∈ U ∧ (web H).head e ∈ U := tail_head_mem.2
      ((h₀.congr ha).ends_mem hU (jump_segmentOf_ne H e) (hR hel) (hR her))
    refine ⟨ha, stackTerm Q (dotTerm 2 U (web H) e), hQ.stackTerm
      (hasInnerDots_dotTerm hU.strictConvex hs.1 hs.2), fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    obtain ⟨e', he', hcopy'⟩ := hT'.dot hU hQ (e := e) (by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hR hel
      obtain ⟨h₅, h₆, h₇, h₈⟩ := hR her
      have hleft := hT'.same.sub_eq _ _ h₁ h₂ h₃ h₄
      have hright := hT'.same.sub_eq _ _ h₅ h₆ h₇ h₈
      simp only [jump]
      linarith) hs
    refine ⟨G, _, hcopy', ?_⟩
    rw [← he']
    exact hD.dot e' (he' ▸ hel) (he' ▸ her)

/-- **Composites are pieces.**  In a disc round a frame a composite of membranes and dots is one and
the same piece in all closed webs that are the same in the frame. -/
theorem IsComposite.exists_piece (hU : IsLadderDisc m L a U) (hR : R ⊆ ladderBricks m L)
    (h₀ : IsStraight m L a H₀) (h : IsComposite R l T d)
    (hl : ∀ p c, Move.membrane p c ∈ l → 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L) :
    ∃ Q : LocalTerm 2, ∀ G₀ G : ℤ × ℤ →₀ ℤ, SameRows m L a H₀ G₀ → G + H₀ = G₀ + H →
      ∃ (T' : Continuation G₀ G) (D : FoamBetween (web G₀) (web G)), IsComposite R l T' d ∧
        Q.IsRealizedBy U D ∧ ∀ A : FoamBetween PlaneWeb.empty (web G₀),
          colourVector 2 (T' _ A) = colourVector 2 (A.stack D) := by
  obtain ⟨-, Q, -, hcopy⟩ := h.exists_copy hU hR h₀ hl
  refine ⟨Q, fun G₀ G hG e => ?_⟩
  obtain ⟨G', T', hT', hD⟩ := hcopy G₀ hG
  obtain rfl : G' = G := add_right_cancel (hT'.heights.trans e.symm)
  obtain ⟨D, hQ, hA⟩ := hT'.exists_foam
  exact ⟨T', D, hD, hQ, hA⟩

end FoamCat.Sl2
