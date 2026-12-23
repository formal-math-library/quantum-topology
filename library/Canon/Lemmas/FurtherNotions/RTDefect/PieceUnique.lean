/-
Pieces of walls are determined by their edges.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.LabelProjection

/-!
# Pieces of walls and their edges

Walls do not branch away from the punctures, so a piece of a wall is determined by one of its edges.

## Main results

* `FurtherNotions.RTDefect.eq_of_isPiece`: pieces with a common edge.
* `FurtherNotions.RTDefect.eq_or_eq_of_isPiece`: pieces with a common point between punctures.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Unique

variable {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
  (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {M : Set ℕ}
  (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M)
include hS

/-- A vertex of a wall is a point of the wall or of a line. -/
theorem label_of_isWallEdge {a b : ℕ} (h : IsWallEdge S a b) :
    (∃ w, S.label {a} = some ⟨2, w⟩) ∨ ∃ x, S.label {a} = some ⟨1, x⟩ := by
  obtain ⟨-, w, hw⟩ := h
  obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (S.isSome_of_subset (s := {a, b}) (t := {a})
    (by rw [hw]; rfl) (by simp) (by simp))
  rcases frontier_of_isModelledAt (higherData P E).exists_isDefectSphere S hS hw (by simp) hx
    with h | h
  · exact .inl ⟨w, hx.trans (congrArg some h)⟩
  · match i, x, h with
    | 0, x, _ => exact x.elim
    | 1, x, _ => exact .inr ⟨x, hx⟩

include hM

/-- A path in the walls that never turns back goes on in one way from its first edge to the next
mark. -/
theorem eq_of_paths : ∀ {t t' : List ℕ} {a b : ℕ},
    (a :: b :: t).IsChain (IsWallEdge S) → (a :: b :: t').IsChain (IsWallEdge S) →
    (∀ u w, ¬ [u, w, u] <:+: a :: b :: t) → (∀ u w, ¬ [u, w, u] <:+: a :: b :: t') →
    (∀ i (h : i < (b :: t).length), (b :: t)[i] ∈ M ↔ i + 1 = (b :: t).length) →
    (∀ i (h : i < (b :: t').length), (b :: t')[i] ∈ M ↔ i + 1 = (b :: t').length) → t = t'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, _, h, h' => by
    simpa using (h 0 (by simp)).symm.trans (h' 0 (by simp))
  | _ :: _, [], _, _, _, _, _, _, h, h' => by
    simpa using (h 0 (by simp)).symm.trans (h' 0 (by simp))
  | c :: t, c' :: t', a, b, hc, hc', hn, hn', h, h' => by
    have hb : b ∉ M := fun hb => by simpa using (h 0 (by simp)).1 hb
    rw [List.isChain_cons_cons] at hc hc'
    have h₁ := (List.isChain_cons_cons.1 hc.2).1
    have h₂ := (List.isChain_cons_cons.1 hc'.2).1
    obtain ⟨w, hw⟩ := (label_of_isWallEdge hS h₁).resolve_right fun ⟨x, hx⟩ => hb (hM b x hx)
    obtain ⟨x, y, -, h₃, -⟩ := exists_wallEdges hS hw
    have ha := (h₃ a).1 ⟨hc.1.1.symm, pair_comm a b ▸ hc.1.2⟩
    have hac : a ≠ c := fun e => hn a b ⟨[], t, by simp [e]⟩
    have hac' : a ≠ c' := fun e => hn' a b ⟨[], t', by simp [e]⟩
    obtain rfl : c = c' := by
      have := (h₃ c).1 h₁
      have := (h₃ c').1 h₂
      omega
    have hs {t : List ℕ} (hn : ∀ u w, ¬ [u, w, u] <:+: a :: b :: t) (u w : ℕ) :
        ¬ [u, w, u] <:+: b :: t := fun h => hn u w (h.trans (List.suffix_cons a _).isInfix)
    refine congrArg _ (eq_of_paths hc.2 hc'.2 (hs hn) (hs hn') (fun i hi => ?_) fun i hi => ?_)
    · exact (h (i + 1) (Nat.succ_lt_succ hi)).trans (by simp)
    · exact (h' (i + 1) (Nat.succ_lt_succ hi)).trans (by simp)

/-- A piece of wall is determined by one of its edges, with its direction. -/
theorem eq_of_isPiece {l l' : List ℕ} {a b : ℕ} (hl : IsPiece S M l) (hl' : IsPiece S M l')
    (h : [a, b] <:+: l) (h' : [a, b] <:+: l') : l = l' := by
  have key {a b : ℕ} {s t s' t' : List ℕ} (hl : IsPiece S M (s ++ [a, b] ++ t))
      (hl' : IsPiece S M (s' ++ [a, b] ++ t')) : t = t' := by
    have aux {s t : List ℕ} (hl : IsPiece S M (s ++ [a, b] ++ t)) :
        (a :: b :: t).IsChain (IsWallEdge S) ∧ (∀ u w, ¬ [u, w, u] <:+: a :: b :: t) ∧
          ∀ i (h : i < (b :: t).length), (b :: t)[i] ∈ M ↔ i + 1 = (b :: t).length := by
      have hs : (a :: b :: t) <:+ s ++ [a, b] ++ t := ⟨s, by simp⟩
      refine ⟨hl.1.suffix hs, fun u w h => hl.2.1 u w (h.trans hs.isInfix), fun i hi => ?_⟩
      have h := hl.2.2 (s.length + (i + 1)) (by simp at hi ⊢; omega)
      have e : (s ++ [a, b] ++ t)[s.length + (i + 1)]'(by simp at hi ⊢; omega) = (b :: t)[i] := by
        simp
      rw [e] at h
      rw [h]
      simp
      omega
    obtain ⟨h₁, h₂, h₃⟩ := aux hl
    obtain ⟨h₁', h₂', h₃'⟩ := aux hl'
    exact eq_of_paths hS hM h₁ h₁' h₂ h₂' h₃ h₃'
  obtain ⟨s, t, rfl⟩ := h
  obtain ⟨s', t', rfl⟩ := h'
  have hs : s.reverse = s'.reverse := by
    have h := isPiece_reverse hl
    have h' := isPiece_reverse hl'
    exact key (a := b) (b := a) (s := t.reverse) (s' := t'.reverse) (by simpa using h)
      (by simpa using h')
  rw [key hl hl', List.reverse_injective hs]

/-- An arc of wall is determined by one of its edges, with its direction. -/
theorem eq_of_isArc {l l' : List ℕ} {a b : ℕ} (hl : IsArc S M l) (hl' : IsArc S M l')
    (h : [a, b] <:+: l) (h' : [a, b] <:+: l') : l = l' :=
  eq_of_isPiece hS hM (isArc_iff.1 hl).2 (isArc_iff.1 hl').2 h h'

/-- Two pieces of wall that meet between marks are the same. -/
theorem eq_or_eq_of_isPiece {l l' : List ℕ} {w : ℕ} (hl : IsPiece S M l) (hl' : IsPiece S M l')
    (h : w ∈ l) (h' : w ∈ l') (hw : w ∉ M) : l = l' ∨ l.reverse = l' := by
  have key {l : List ℕ} (hl : IsPiece S M l) (h : w ∈ l) :
      ∃ x y, x ≠ y ∧ [x, w] <:+: l ∧ [w, y] <:+: l ∧ IsWallEdge S w x ∧ IsWallEdge S w y := by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem h
    have h₀ := hl.2.2 s.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hw,
      false_iff, not_or] at h₀
    rcases s.eq_nil_or_concat' with rfl | ⟨s, x, rfl⟩
    · exact (h₀.1 rfl).elim
    rcases t with _ | ⟨y, t⟩
    · exact (h₀.2 (by simp)).elim
    have h₁ : [x, w] <:+: s ++ [x] ++ w :: y :: t := ⟨s, y :: t, by simp⟩
    have h₂ : [w, y] <:+: s ++ [x] ++ w :: y :: t := ⟨s ++ [x], t, by simp⟩
    have h₃ := List.isChain_pair.1 (hl.1.infix h₁)
    exact ⟨x, y, fun e => hl.2.1 x w ⟨s, t, by simp [e]⟩, h₁, h₂,
      ⟨h₃.1.symm, pair_comm x w ▸ h₃.2⟩, List.isChain_pair.1 (hl.1.infix h₂)⟩
  obtain ⟨x, y, hxy, h₁, h₂, hx, hy⟩ := key hl h
  obtain ⟨x', y', hxy', h₁', h₂', hx', hy'⟩ := key hl' h'
  obtain ⟨_, hw'⟩ := (label_of_isWallEdge hS hx).resolve_right fun ⟨x, hx⟩ => hw (hM w x hx)
  obtain ⟨a, b, -, h₃, -⟩ := exists_wallEdges hS hw'
  have hx₁ : x' = x ∨ x' = y := by
    have h := (h₃ x).1 hx
    have h' := (h₃ y).1 hy
    have h'' := (h₃ x').1 hx'
    omega
  rcases hx₁ with rfl | rfl
  · exact .inl (eq_of_isPiece hS hM hl hl' h₁ h₁')
  · exact .inr (eq_of_isPiece hS hM (isPiece_reverse hl) hl' (List.reverse_infix.2 h₂) h₁')

end Unique

end FurtherNotions.RTDefect

end
