/-
Euler characteristics of the walls of a straight foam over closed curves.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# Euler characteristics in straight foams

The walls of a straight foam over segments that form closed curves are annuli.

* `GlFoam.fanEnds`: the ends of a set of segments.
* `GlFoam.IsSubdivision.eulerChar_straight_bichrome`: the bichrome surfaces.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}

open Classical in
/-- The ends of a set of segments, as the ends of their fans. -/
noncomputable def fanEnds (Δ : PlaneWeb) (rev : Bool) (S : Finset (Fin Δ.numEdges)) :
    Finset (ℝ × ℝ) :=
  S.image (fanStart Δ rev) ∪ S.image (fanFinish Δ rev)

/-- A point is an end of a set of segments. -/
theorem mem_fanEnds {Δ : PlaneWeb} {S : Finset (Fin Δ.numEdges)} {p : ℝ × ℝ} :
    p ∈ fanEnds Δ rev S ↔ ∃ e ∈ S, fanStart Δ rev e = p ∨ fanFinish Δ rev e = p := by
  simp only [fanEnds, Finset.mem_union, Finset.mem_image]
  exact ⟨fun h => h.elim (fun ⟨e, he, h⟩ => ⟨e, he, Or.inl h⟩) fun ⟨e, he, h⟩ => ⟨e, he, Or.inr h⟩,
    fun ⟨e, he, h⟩ => h.imp (fun h => ⟨e, he, h⟩) fun h => ⟨e, he, h⟩⟩

open Classical in
/-- The bichrome segments of a colouring have as many ends as there are of them. -/
theorem card_fanEnds_bichrome {Δ : PlaneWeb} {γ : Fin Δ.numEdges → Finset (Fin N)}
    (hγ : Δ.IsColouring γ) (i j : Fin N) :
    (fanEnds Δ rev (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e))).card =
      (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)).card := by
  have h := Δ.eulerOf_bichrome hγ i j
  rw [PlaneWeb.eulerOf] at h
  cases rev
  · rw [fanEnds, Finset.union_comm]
    show (Finset.image Δ.tail _ ∪ Finset.image Δ.head _).card = _
    omega
  · show (Finset.image Δ.tail _ ∪ Finset.image Δ.head _).card = _
    omega

/-- The ends of a segment are the ends of its fan. -/
theorem end_iff_fan {Δ : PlaneWeb} {e : Fin Δ.numEdges} {p : ℝ × ℝ} :
    (fanStart Δ rev e = p ∨ fanFinish Δ rev e = p) ↔ (Δ.tail e = p ∨ Δ.head e = p) := by
  cases rev
  exacts [or_comm, Iff.rfl]

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

open Classical in
/-- The walls over segments with as many ends as there are of them, whose pieces have as many ends
as there are of those, have Euler characteristic zero. -/
theorem eulerChar_straight_walls (S : Finset (Fin Γ.numEdges))
    (hS : (fanEnds Γ rev S).card = S.card)
    (hS' : (fanEnds Γ' rev (Finset.univ.filter fun f => parent f ∈ S)).card =
      (Finset.univ.filter fun f => parent f ∈ S).card) :
    eulerChar (subdivisionVertex Γ Γ' parent rev) (Finset.univ.filter fun t =>
      fanSegment Γ Γ' parent (cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm t)) ∈ S) = 0 := by
  set S' := Finset.univ.filter fun f => parent f ∈ S with hS'def
  set cells := Finset.univ.filter fun u : SubdivisionCell Γ Γ' =>
    fanSegment Γ Γ' parent (cellFan Γ Γ' parent u) ∈ S with hcells
  set V := subdivisionVertex Γ Γ' parent rev with hV
  set A := cells.map (subdivisionCell Γ Γ').toEmbedding with hA
  rw [show (Finset.univ.filter fun t =>
      fanSegment Γ Γ' parent (cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm t)) ∈ S) = A by
    ext t
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    simp [A, cells]]
  set T := rimTail Γ Γ' rev
  set H := rimHead Γ Γ' rev
  set O : SubdivisionCell Γ Γ' → (ℝ × ℝ) × ℝ :=
    fun u => fanApex Γ Γ' rev (cellFan Γ Γ' parent u) with hO
  have hsucc : ∀ u ∈ cells, ∃ v ∈ cells, cellFan Γ Γ' parent v = cellFan Γ Γ' parent u ∧
      T v = H u := fun u hu => by
    obtain ⟨v, hv, hc⟩ := h.exists_rim_succ (rev := rev) u
    refine ⟨v, ?_, hv, hc⟩
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [hv]
  have hpts : (A ×ˢ Finset.univ).image (fun s => tail V s) =
      (cells.image (cellFan Γ Γ' parent)).image (fanApex Γ Γ' rev) ∪ cells.image T := by
    ext v
    simp only [A, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Prod.exists, exists_exists_and_eq_and]
    constructor
    · rintro ⟨t, k, ⟨u, hu, rfl⟩, rfl⟩
      simp only [tail, V, subdivisionVertex_cell]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact Or.inr ⟨u, hu, rfl⟩
      · obtain ⟨w, hw, -, hc⟩ := hsucc u hu
        exact Or.inr ⟨w, hw, hc⟩
      · exact Or.inl ⟨u, hu, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨_, 2, ⟨u, hu, rfl⟩, by simp [tail, V, subdivisionVertex_cell]⟩
      · exact ⟨_, 0, ⟨u, hu, rfl⟩, by simp [tail, V, subdivisionVertex_cell, T]⟩
  have hedges : (A ×ˢ Finset.univ).image (fun s => edge V s) =
      cells.image (fun u => s(T u, H u)) ∪ cells.image (fun u => s(T u, O u)) := by
    ext v
    simp only [A, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Prod.exists]
    constructor
    · rintro ⟨t, k, ⟨u, hu, rfl⟩, rfl⟩
      simp only [edge, tail, head, V, subdivisionVertex_cell]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact Or.inl ⟨u, hu, rfl⟩
      · obtain ⟨w, hw, hf, hc⟩ := hsucc u hu
        refine Or.inr ⟨w, hw, ?_⟩
        rw [hc, hO]
        simp only [hf]
        rfl
      · exact Or.inr ⟨u, hu, by rw [Sym2.eq_swap]; rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨_, 0, ⟨u, hu, rfl⟩, by simp [edge, tail, head, V, subdivisionVertex_cell, T, H]⟩
      · exact ⟨_, 2, ⟨u, hu, rfl⟩, by
          simp [edge, tail, head, V, subdivisionVertex_cell, T, O, Sym2.eq_swap]⟩
  have hspokes : (cells.image fun u => s(T u, O u)).card = cells.card := by
    refine Finset.card_image_of_injective _ fun u v e => ?_
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, -⟩
    · exact h.rim_inj (fanApex_injective e₂) (Or.inl e₁)
    · exact absurd e₁.symm (fanApex_ne_rim _ u).1
  have hlev := (subdivisionLevel_ne (rev := rev)).1
  have hfirst : ∀ e ∈ S, ∀ p, (fanStart Γ rev e = p ∨ fanFinish Γ rev e = p) →
      p ∈ fanEnds Γ' rev S' := fun e he p hp => by
    obtain ⟨f, hf, hfp⟩ := h.exists_piece_at (end_iff_fan.1 hp)
    exact mem_fanEnds.2 ⟨f, by simp [S', hf, he], end_iff_fan.2 hfp⟩
  -- the fans
  have hfans : (cells.image (cellFan Γ Γ' parent)).card = S.card + (S'.card + S.card) := by
    rw [show cells.image (cellFan Γ Γ' parent) = S.disjSum (S'.disjSum S) by
      ext u
      simp only [Finset.mem_image, cells, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> simpa [cellFan, fanSegment, S'] using hc
      · rcases u with e | e | e <;> intro hu
        · exact ⟨.inl (e, 0), by simpa [cellFan, fanSegment] using hu, rfl⟩
        · exact ⟨.inr (.inl (e, 0)), by simpa [cellFan, fanSegment, S'] using hu, rfl⟩
        · exact ⟨.inr (.inr (.inl (e, 0))), by simpa [cellFan, fanSegment] using hu, rfl⟩,
      Finset.card_disjSum, Finset.card_disjSum]
  -- the corners
  set P := fanEnds Γ rev S with hP
  set P' := fanEnds Γ' rev S' with hP'
  let corner : (ℝ × ℝ) ⊕ (ℝ × ℝ) ⊕ (ℝ × ℝ) ⊕ (ℝ × ℝ) → (ℝ × ℝ) × ℝ
    | .inl p => (p, subdivisionLevel rev 0)
    | .inr (.inl p) => (p, subdivisionLevel rev 1)
    | .inr (.inr (.inl p)) => (p, subdivisionLevel rev 2)
    | .inr (.inr (.inr p)) => (p, subdivisionLevel rev 3)
  have hcorners : (cells.image T).card = P.card + (P.card + (P'.card + P'.card)) := by
    have hinj : Function.Injective corner := by
      rintro (p | p | p | p) (q | q | q | q) e <;> simp [corner, hlev.eq_iff] at e ⊢ <;> exact e
    rw [show cells.image T = (P.disjSum (P.disjSum (P'.disjSum P'))).image corner by
      ext x
      simp only [Finset.mem_image, cells, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rcases c with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
        · replace hc : a ∈ S := hc
          fin_cases j
          exacts [⟨.inl (fanStart Γ rev a), by simpa [P, mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, rfl⟩,
            ⟨.inl (fanFinish Γ rev a), by simpa [P, mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩,
            ⟨.inr (.inl (fanFinish Γ rev a)), by simpa [P, mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩,
              rfl⟩,
            ⟨.inr (.inl (fanStart Γ rev a)), by simpa [P, mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩,
              rfl⟩]
        · replace hc : a ∈ S' := by simpa [S', cellFan, fanSegment] using hc
          fin_cases j
          exacts [⟨.inr (.inr (.inr (fanFinish Γ' rev a))), by
              simpa [P', mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩,
            ⟨.inr (.inr (.inr (fanStart Γ' rev a))), by
              simpa [P', mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, rfl⟩,
            ⟨.inr (.inr (.inl (fanStart Γ' rev a))), by
              simpa [P', mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, rfl⟩,
            ⟨.inr (.inr (.inl (fanFinish Γ' rev a))), by
              simpa [P', mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩]
        · replace hc : a ∈ S := hc
          fin_cases j
          exacts [⟨.inr (.inl (fanStart Γ rev a)), by
              simpa [P, mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, rfl⟩,
            ⟨.inr (.inl (fanFinish Γ rev a)), by
              simpa [P, mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩,
            ⟨.inr (.inr (.inl (fanStart Γ rev a))), by
              simpa [P'] using hfirst a hc _ (Or.inl rfl), rfl⟩]
        · replace hc : a ∈ S' := by simpa [S', cellFan, fanSegment] using hc
          exact ⟨.inr (.inr (.inl (fanFinish Γ' rev a))), by
            simpa [P', mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        rcases c with p | p | p | p <;>
          simp [P, P', mem_fanEnds, S'] at hc <;> obtain ⟨a, ha, rfl | rfl⟩ := hc
        exacts [⟨.inl (a, 0), ha, rfl⟩, ⟨.inl (a, 1), ha, rfl⟩, ⟨.inl (a, 3), ha, rfl⟩,
          ⟨.inl (a, 2), ha, rfl⟩, ⟨.inr (.inl (a, 2)), ha, rfl⟩, ⟨.inr (.inl (a, 3)), ha, rfl⟩,
          ⟨.inr (.inl (a, 1)), ha, rfl⟩, ⟨.inr (.inl (a, 0)), ha, rfl⟩],
      Finset.card_image_of_injective _ hinj, Finset.card_disjSum, Finset.card_disjSum,
      Finset.card_disjSum]
  -- the sides of the rims
  let side : (Fin Γ.numEdges ⊕ Fin Γ.numEdges ⊕ Fin Γ'.numEdges ⊕ Fin Γ'.numEdges) ⊕
      ((ℝ × ℝ) ⊕ (ℝ × ℝ) ⊕ (ℝ × ℝ)) → Sym2 ((ℝ × ℝ) × ℝ)
    | .inl (.inl e) => s(T (.inl (e, 0)), H (.inl (e, 0)))
    | .inl (.inr (.inl e)) => s(T (.inr (.inr (.inl (e, 0)))), H (.inr (.inr (.inl (e, 0)))))
    | .inl (.inr (.inr (.inl f))) => s(T (.inr (.inr (.inr f))), H (.inr (.inr (.inr f))))
    | .inl (.inr (.inr (.inr f))) => s(T (.inr (.inl (f, 0))), H (.inr (.inl (f, 0))))
    | .inr (.inl p) => s((p, subdivisionLevel rev 0), (p, subdivisionLevel rev 1))
    | .inr (.inr (.inl p)) => s((p, subdivisionLevel rev 1), (p, subdivisionLevel rev 2))
    | .inr (.inr (.inr p)) => s((p, subdivisionLevel rev 2), (p, subdivisionLevel rev 3))
  have hsides : (cells.image fun u => s(T u, H u)).card =
      (S.card + (S.card + (S'.card + S'.card))) + (P.card + (P.card + P'.card)) := by
    have hinj : Function.Injective side := by
      rintro ((e | e | e | e) | (p | p | p)) ((e' | e' | e' | e') | (q | q | q)) he <;>
        simp [side, T, H, rimTail, rimHead, hlev.eq_iff, fan_ends_eq_iff] at he ⊢ <;> exact he
    rw [show (cells.image fun u => s(T u, H u)) = ((S.disjSum (S.disjSum (S'.disjSum S'))).disjSum
        (P.disjSum (P.disjSum P'))).image side by
      ext x
      simp only [Finset.mem_image, cells, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rcases c with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
        · replace hc : a ∈ S := hc
          fin_cases j
          · exact ⟨.inl (.inl a), by simpa using hc, rfl⟩
          · exact ⟨.inr (.inl (fanFinish Γ rev a)), by
              simpa [P, mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩
          · exact ⟨.inl (.inr (.inl a)), by simpa using hc, by
              simp [side, T, H, rimTail, rimHead, Sym2.eq_swap]⟩
          · exact ⟨.inr (.inl (fanStart Γ rev a)), by
              simpa [P, mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, Sym2.eq_swap⟩
        · replace hc : a ∈ S' := by simpa [S', cellFan, fanSegment] using hc
          fin_cases j
          · exact ⟨.inl (.inr (.inr (.inr a))), by simpa using hc, rfl⟩
          · exact ⟨.inr (.inr (.inr (fanStart Γ' rev a))), by
              simpa [P', mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, Sym2.eq_swap⟩
          · exact ⟨.inl (.inr (.inr (.inl a))), by simpa using hc, by
              simp [side, T, H, rimTail, rimHead, Sym2.eq_swap]⟩
          · exact ⟨.inr (.inr (.inr (fanFinish Γ' rev a))), by
              simpa [P', mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩
        · replace hc : a ∈ S := hc
          fin_cases j
          · exact ⟨.inl (.inr (.inl a)), by simpa using hc, rfl⟩
          · exact ⟨.inr (.inr (.inl (fanFinish Γ rev a))), by
              simpa [P, mem_fanEnds] using ⟨a, hc, Or.inr rfl⟩, rfl⟩
          · exact ⟨.inr (.inr (.inl (fanStart Γ rev a))), by
              simpa [P, mem_fanEnds] using ⟨a, hc, Or.inl rfl⟩, Sym2.eq_swap⟩
        · replace hc : a ∈ S' := by simpa [S', cellFan, fanSegment] using hc
          exact ⟨.inl (.inr (.inr (.inl a))), by simpa using hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        rcases c with (e | e | e | e) | (p | p | p) <;>
          simp [P, P', mem_fanEnds, S'] at hc
        · exact ⟨.inl (e, 0), hc, rfl⟩
        · exact ⟨.inr (.inr (.inl (e, 0))), hc, rfl⟩
        · exact ⟨.inr (.inr (.inr e)), hc, rfl⟩
        · exact ⟨.inr (.inl (e, 0)), hc, rfl⟩
        all_goals obtain ⟨a, ha, rfl | rfl⟩ := hc
        exacts [⟨.inl (a, 3), ha, Sym2.eq_swap⟩, ⟨.inl (a, 1), ha, rfl⟩,
          ⟨.inr (.inr (.inl (a, 2))), ha, Sym2.eq_swap⟩, ⟨.inr (.inr (.inl (a, 1))), ha, rfl⟩,
          ⟨.inr (.inl (a, 1)), ha, Sym2.eq_swap⟩, ⟨.inr (.inl (a, 3)), ha, rfl⟩],
      Finset.card_image_of_injective _ hinj, Finset.card_disjSum, Finset.card_disjSum,
      Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum]
  have hd₁ : Disjoint ((cells.image (cellFan Γ Γ' parent)).image (fanApex Γ Γ' rev))
      (cells.image T) := by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨u, -, rfl⟩ ⟨c, -, e⟩
    exact (fanApex_ne_rim u c).1 e.symm
  have hd₂ : Disjoint (cells.image fun u => s(T u, H u)) (cells.image fun u => s(T u, O u)) := by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨u, -, rfl⟩ ⟨c, -, e⟩
    rcases Sym2.eq_iff.1 e with ⟨-, e'⟩ | ⟨-, e'⟩
    exacts [(fanApex_ne_rim _ u).2 e', (fanApex_ne_rim _ u).1 e']
  unfold eulerChar
  rw [hpts, hedges, Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂,
    hspokes, hcorners, hsides, Finset.card_image_of_injective _ fanApex_injective, hfans, hS, hS',
    Finset.card_map]
  push_cast
  ring

open Classical in
/-- The bichrome surfaces of a straight foam have Euler characteristic zero. -/
theorem eulerChar_straight_bichrome (c : Colouring N (h.straightFoam rev))
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring (γ ∘ parent))
    (hc : ∀ u, c.pigments (subdivisionCell Γ Γ' u) =
      γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u))) (i j : Fin N) :
    eulerChar (h.straightFoam rev).vertex (c.bichrome i j) = 0 := by
  set S := Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e) with hS
  have key : ∀ π : Fin (subdivisionSize Γ Γ') → Finset (Fin N),
      (∀ u, π (subdivisionCell Γ Γ' u) = γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u))) →
      (Finset.univ.filter fun t => ¬ (i ∈ π t ↔ j ∈ π t)) = Finset.univ.filter fun t =>
        fanSegment Γ Γ' parent (cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm t)) ∈ S := by
    intro π hπ
    refine Finset.ext fun t => ?_
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    simp [S, hπ]
  have e : c.bichrome i j = Finset.univ.filter fun t : Fin (subdivisionSize Γ Γ') =>
      fanSegment Γ Γ' parent (cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm t)) ∈ S :=
    key c.pigments hc
  rw [e]
  refine h.eulerChar_straight_walls S (card_fanEnds_bichrome hγ i j) ?_
  have := card_fanEnds_bichrome (rev := rev) hγ' i j
  simpa [S] using this

end IsSubdivision

end GlFoam
