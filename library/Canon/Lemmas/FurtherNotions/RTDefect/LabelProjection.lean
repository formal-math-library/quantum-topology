/-
Pieces of walls around a point.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.SphereTables
import Canon.Lemmas.FurtherNotions.RTDefect.PieceProjection
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique

/-!
# Pieces of walls around a point

Around a point the walls consist of pieces between punctures.  A piece keeps the direction of its
wall, and the algebra of the wall is a Δ-separable Frobenius algebra.

## Main results

* `FurtherNotions.RTDefect.isInward_of_isPiece`: a piece runs from one of its ends to the other one.
* `FurtherNotions.RTDefect.wallFrobenius`: the Frobenius algebra of a wall.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect StratifiedComplex
open FurtherTheory.RTDefect MonObj ComonObj

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- An edge points to one of its two ends. -/
theorem isInward_iff_not {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {a b : ℕ} (h : a ≠ b) :
    IsInward S a b ↔ ¬ IsInward S b a := by
  have h' := shuffleSign_singleton_swap h
  rw [IsInward, IsInward, Finset.pair_comm b a]
  generalize S.orient {a, b} = o at *
  generalize shuffleSign {a} {b} = p at *
  generalize shuffleSign {b} {a} = q at *
  revert o p q
  decide

section Pieces

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M : Set ℕ} {l : List ℕ}

/-- A piece of wall may be run through in both directions. -/
theorem isArc_reverse (h : IsArc S M l) : IsArc S M l.reverse :=
  isArc_iff.2 ⟨List.nodup_reverse.2 h.1, isPiece_reverse (isArc_iff.1 h).2⟩

/-- There is no mark inside a piece of wall. -/
theorem notMem_of_isPiece {a w : ℕ} (h : IsPiece S M (a :: l)) (hw : w ∈ l.dropLast) : w ∉ M := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [List.length_dropLast] at hi
  have h' := h.2.2 (i + 1) (by simp; omega)
  rw [List.getElem_dropLast]
  simpa [(Nat.add_lt_of_lt_sub hi).ne] using h'

end Pieces

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Orientation

variable {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}

/-- A path in the walls that never turns back and meets no points of lines runs from one end to the
other one. -/
theorem isInward_of_isChain (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) :
    ∀ (l : List ℕ) {a b q u : ℕ}, (∀ u w, ¬ [u, w, u] <:+: a :: b :: l) →
      (a :: b :: l).IsChain (IsWallEdge S) →
      (∀ v ∈ (b :: l).dropLast, ∀ x, S.label {v} ≠ some ⟨1, x⟩) → [u, q] <:+ a :: b :: l →
      (IsInward S a b ↔ ¬ IsInward S q u)
  | [], a, b, q, u, _, hl, _, hq => by
    obtain ⟨rfl, rfl⟩ : u = a ∧ q = b := by simpa using hq.eq_of_length rfl
    exact isInward_iff_not (List.isChain_pair.1 hl).1
  | c :: l, a, b, q, u, hn, hl, hm, hq => by
    have hF := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere S hS
    have hac : a ≠ c := fun h => hn a b ⟨[], l, by simp [h]⟩
    rw [List.isChain_cons_cons] at hl
    have hba : IsWallEdge S b a := ⟨hl.1.1.symm, Finset.pair_comm a b ▸ hl.1.2⟩
    have hbc := (List.isChain_cons_cons.1 hl.2).1
    obtain ⟨w, hw⟩ : ∃ w, S.label {b} = some ⟨2, w⟩ := by
      obtain ⟨-, w, hw⟩ := hba
      obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (S.isSome_of_subset (s := {b, a}) (t := {b})
        (by rw [hw]; rfl) (by simp) (by simp))
      rcases hF hw (by simp) hx with h | h
      · exact ⟨w, hx.trans (congrArg some h)⟩
      · match i, x, h with
        | 0, x, _ => exact x.elim
        | 1, x, _ => exact (hm b (by simp) x hx).elim
    obtain ⟨x, y, hxy, h₁, h₂⟩ := exists_wallEdges hS hw
    rw [isInward_iff_not hl.1.1, (h₂ a hba).2, ← isInward_of_isChain hS l
      (fun u w h => hn u w (h.trans (List.suffix_cons a _).isInfix)) hl.2
      (fun v hv => hm v (List.mem_cons_of_mem b hv)) (q := q) (u := u) ?_, (h₂ c hbc).2]
    · rcases (h₁ a).1 hba with rfl | rfl <;> rcases (h₁ c).1 hbc with rfl | rfl
      exacts [(hac rfl).elim, by simp [hxy.symm], by simp [hxy.symm], (hac rfl).elim]
    · exact (List.suffix_cons_iff.1 hq).resolve_left fun h => by simp at h

/-- A piece of a wall runs from the puncture at one of its ends to that at the other one. -/
theorem isInward_of_isPiece (d : EquatorialSphere P E) {l : List ℕ} {p u q t : ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [p, u] <+: l)
    (hq : [q, t] <+: l.reverse) : IsInward d.sphere p u ↔ ¬ IsInward d.sphere q t := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  obtain ⟨l, rfl⟩ := hp
  exact isInward_of_isChain (isModelledAt_of_isDefectSphere hT hT') l hl.2.1 hl.1
    (fun v hv x hx => notMem_of_isPiece hl hv ⟨_, d.mem_marks v x hx⟩)
    (by simpa using List.reverse_suffix.2 hq)

end Orientation

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj

section Walls

variable {I : Finset ι} (w : WallAmong P I)

variable (E) in
/-- The Frobenius algebra of a wall in the product of the regions. -/
abbrev wallFrobenius : FrobeniusObj (w.mon E).X :=
  FrobeniusObj.map (wallFunctor P E I w.2.1 w.2.2) w.1.surface.obj

attribute [local instance] wallFrobenius

/-- It is Δ-separable. -/
theorem comul_mul_wall : Δ[(w.mon E).X] ≫ μ[(w.mon E).X] = 𝟙 (w.mon E).X := by
  have h := ((isDeltaSeparableSymmetric_iff_pairing (P _ _).isTwist _).1
    w.1.surface.isDeltaSeparableSymmetric).1
  let F := wallFunctor P E I w.2.1 w.2.2
  change Δ[F.obj w.1.surface.obj] ≫ μ[F.obj w.1.surface.obj] = 𝟙 _
  simp only [Functor.obj.Δ_def, Functor.obj.μ_def, Category.assoc, Functor.Monoidal.δ_μ_assoc,
    ← F.map_comp, h, F.map_id]

end Walls

end FurtherNotions.RTDefect

end
