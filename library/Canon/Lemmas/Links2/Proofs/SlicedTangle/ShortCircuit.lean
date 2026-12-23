import Canon.Lemmas.Links2.Proofs.Diagram.TuraevMoves
import Canon.Lemmas.Links2.Proofs.SlicedTangle.BraidWord
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Words

/-!
# Short-circuit closures in slices and in layers

The short-circuit closure of a pure braid word is a long knot: little arcs join neighbouring strands
below and above the braid. The slices of `Canon.SlicedTangle.shortCircuitWord` and the layers of
`Published2.LayeredTangle.shortCircuit` meet these arcs in opposite orders. So the two diagrams
differ by changes of heights, and are regularly isotopic.

## Main results

* `Published2.Links.SlicedTangle.regularIsotopic_shortCircuit`
-/

namespace Published2.Links

open Diagram.Layered (Piece Layer Move IsPath)
open Diagram.Layered.Layer (whisker)

universe u v w

namespace LayeredIsotopy

variable {Λ : Type u} {N : Type v} {τ : Λ → Λ} {d c : N → List Λ} {s t : List Λ}
  {M : List (Layer Λ N)}

/-- A piece on the left of a diagram moves from below it to above it. -/
theorem generated_interchange (g : Piece Λ N) (m : List Λ) (h : IsPath τ d c s M t) :
    Generated τ d c (Move τ d c) (g.dom τ d ++ m ++ s) (g.cod τ c ++ m ++ t)
      (([], g, m ++ s) :: M.map (whisker (g.cod τ c ++ m) []))
      (M.map (whisker (g.dom τ d ++ m) []) ++ [([], g, m ++ t)]) := by
  induction M generalizing s with
  | nil =>
    obtain rfl : s = t := h
    exact .refl (by simp [IsPath, Layer.dom, Layer.cod])
  | cons l M ih =>
    obtain ⟨p, f, q⟩ := l
    obtain ⟨rfl, h⟩ := h
    have hM := isPath_whisker (g.cod τ c ++ m) [] h
    have h₁ := (ih h).inside (p := []) (q := []) (w := g.dom τ d ++ m ++ (p ++ f.dom τ d ++ q))
      (w' := g.cod τ c ++ m ++ t) (B := [(g.dom τ d ++ m ++ p, f, q)]) (C := [])
      (by simp [IsPath, Layer.dom, Layer.cod]) (by simp [IsPath])
    have e : (whisker [] [] : Layer Λ N → Layer Λ N) = id := funext fun l => by simp [whisker]
    simp only [e, List.map_id, List.append_nil] at h₁
    refine .trans (.of_replaces ⟨[], M.map (whisker (g.cod τ c ++ m) []), _, _, [], q,
      .inl ⟨g, f, m ++ p, rfl, rfl⟩, ?_, rfl⟩ ?_ ?_) ?_
    · simp [whisker, Layer.dom]
    · simpa [IsPath, whisker, Layer.dom, Layer.cod] using hM
    · simpa [IsPath, whisker, Layer.dom, Layer.cod] using hM
    · simpa [whisker, Layer.dom, Layer.cod] using h₁

end LayeredIsotopy

namespace SlicedTangle

open Canon (TangleEnd BraidWord)
open Canon.SlicedTangle (NoCoupon Slice downEnd upEnd shortCircuitLine shortCircuitBottom
  shortCircuitTop shortCircuitWord braidSlices braidEnds braidEnds_of_pure isPath_braidSlices
  length_shortCircuitLine getElem?_shortCircuitLine)
open Diagram.Layered.Piece (cup cap)
open LayeredIsotopy

variable {Λ : Type w} {τ : Λ → Λ} {φ : TangleEnd Unit ≃ Λ}
  (e : (Σ s t, NoCoupon Unit s t) ≃ PEmpty.{1})

/-- Straight strands on the left, in slices and in layers. -/
theorem map_layerEquiv_whisker (l : List (TangleEnd Unit)) (W : List (Slice Unit (NoCoupon Unit))) :
    (W.map (Slice.whisker · l [])).map (layerEquiv φ e) =
      (W.map (layerEquiv φ e)).map (whisker (l.map φ) []) := by
  simp [Function.comp_def, layerEquiv_whisker]

/-- The line of a short-circuit closure: the labels alternate. -/
theorem map_shortCircuitLine (hτ : ∀ a, φ a.flip = τ (φ a)) (k : ℕ) :
    (shortCircuitLine k).map φ =
      φ downEnd :: (List.replicate k [τ (φ downEnd), φ downEnd]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shortCircuitLine, List.map_cons, List.map_cons, ih, List.replicate_succ, List.flatten_cons,
      ← hτ]
    rfl

/-- The minima of the two closures. -/
theorem generated_shortCircuitBottom (hτ : ∀ a, φ a.flip = τ (φ a)) (k : ℕ) :
    Generated τ PEmpty.elim PEmpty.elim (Move τ PEmpty.elim PEmpty.elim) [φ downEnd]
      ((shortCircuitLine k).map φ) ((shortCircuitBottom k).map (layerEquiv φ e))
      ((List.range k).map fun j => ([], cup (φ downEnd),
        φ downEnd :: (List.replicate j [τ (φ downEnd), φ downEnd]).flatten)) := by
  induction k with
  | zero => exact .refl rfl
  | succ k ih =>
    have hx : φ upEnd = τ (φ downEnd) := (hτ downEnd).symm ▸ rfl
    have h₁ := ih.inside (p := [φ downEnd, φ upEnd]) (q := []) (w := [φ downEnd])
      (w' := (shortCircuitLine (k + 1)).map φ) (B := [([], cup (φ downEnd), [φ downEnd])]) (C := [])
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, hx])
      (by simp [IsPath, shortCircuitLine])
    have h₂ := generated_interchange (cup (φ downEnd)) [] ih.2.1
    have ew : (whisker [] [] : Layer Λ PEmpty.{1} → _) = id := funext fun l => by simp [whisker]
    rw [shortCircuitBottom, List.map_cons, map_layerEquiv_whisker, List.range_succ, List.map_append,
      show layerEquiv φ e ⟨[], .cup downEnd, [downEnd]⟩ =
        ([], cup (φ downEnd), [φ downEnd]) from rfl]
    refine .trans (by simpa using h₁) ?_
    simpa [Piece.dom, Piece.cod, cup, ew, map_shortCircuitLine hτ, shortCircuitLine, hx] using h₂

/-- The maxima of the two closures. -/
theorem generated_shortCircuitTop (hτ : ∀ a, φ a.flip = τ (φ a)) (k : ℕ) :
    Generated τ PEmpty.elim PEmpty.elim (Move τ PEmpty.elim PEmpty.elim)
      ((shortCircuitLine k).map φ) [φ downEnd] ((shortCircuitTop k).map (layerEquiv φ e))
      ((List.range k).reverse.map fun j => ([φ downEnd], cap (φ downEnd),
        (List.replicate j [τ (φ downEnd), φ downEnd]).flatten)) := by
  set x := φ downEnd
  have hx : φ upEnd = τ x := (hτ downEnd).symm ▸ rfl
  have ew : (whisker [] [] : Layer Λ PEmpty.{1} → _) = id := funext fun l => by simp [whisker]
  suffices h : IsPath τ PEmpty.elim PEmpty.elim (List.replicate k [τ x, x]).flatten
      ((List.range k).reverse.map fun j => ([], cap x, (List.replicate j [τ x, x]).flatten)) [] ∧
        Generated τ PEmpty.elim PEmpty.elim (Move τ PEmpty.elim PEmpty.elim)
          ((shortCircuitLine k).map φ) [x] ((shortCircuitTop k).map (layerEquiv φ e))
          (((List.range k).reverse.map fun j =>
            ([], cap x, (List.replicate j [τ x, x]).flatten)).map (whisker [x] [])) by
    simpa [whisker, Function.comp_def] using h.2
  induction k with
  | zero => exact ⟨rfl, .refl rfl⟩
  | succ k ih =>
    obtain ⟨hp, ih⟩ := ih
    refine ⟨?_, ?_⟩
    · simpa [IsPath, List.replicate_succ, List.range_succ, Layer.dom, Layer.cod, Piece.dom,
        Piece.cod, cap] using hp
    have h₁ := ih.inside (p := [x, τ x]) (q := []) (w := (shortCircuitLine (k + 1)).map φ)
      (w' := [x]) (B := []) (C := [([x], cap x, [])])
      (by simp [IsPath, shortCircuitLine, x, hx])
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap])
    have h₂ := (generated_interchange (cap x) [] hp).symm.inside (p := [x]) (q := [])
      (w := (shortCircuitLine (k + 1)).map φ) (w' := [x]) (B := []) (C := [])
      (by simp [IsPath, map_shortCircuitLine hτ, x, Piece.dom, cap, List.replicate_succ])
      (by simp [IsPath, Piece.cod, cap])
    have h₃ : (shortCircuitTop (k + 1)).map (layerEquiv φ e) =
        ((shortCircuitTop k).map (layerEquiv φ e)).map (whisker [x, τ x] []) ++
          [([x], cap x, [])] := by
      rw [shortCircuitTop, List.map_append, map_layerEquiv_whisker, ← hx]
      rfl
    rw [h₃, List.range_succ]
    refine .trans (by simpa using h₁) ?_
    simpa [Piece.dom, Piece.cod, cap, ew, whisker, Function.comp_def] using h₂

/-- The labels of the strands of the braid in the closure. -/
theorem map_shortCircuitLine_eq_ofFn (hτ : ∀ a, φ a.flip = τ (φ a)) (k : ℕ) :
    (shortCircuitLine k).map φ =
      List.ofFn fun i : Fin (2 * k + 1) => if Even i.1 then φ downEnd else τ (φ downEnd) := by
  refine List.ext_getElem? fun q => ?_
  by_cases hq : q < 2 * k + 1
  · rw [List.getElem?_map, getElem?_shortCircuitLine k q hq, List.getElem?_ofFn, dif_pos hq]
    rcases q.even_or_odd with h | h
    · simp [h, Nat.not_odd_iff_even.2 h]
    · simp [h, Nat.not_even_iff_odd.2 h, ← hτ, TangleEnd.flip]
  · simp [hq]

/-- **Short-circuit closures agree.** For a pure braid word the slices of the short-circuit closure
are regularly isotopic to the official diagram: only the heights of the little arcs differ. -/
theorem regularIsotopic_shortCircuit (hτ : ∀ a, φ a.flip = τ (φ a)) {k : ℕ}
    {w : BraidWord (2 * k + 1)}
    (hw : Canon.BraidGroup.ofWord w ∈ Canon.BraidGroup.pureBraidGroup (2 * k + 1)) :
    ∃ (h : IsPath τ PEmpty.elim PEmpty.elim [φ downEnd] ((shortCircuitWord w).map (layerEquiv φ e))
          [φ downEnd])
      (h' : IsPath τ PEmpty.elim PEmpty.elim [φ downEnd]
        (LayeredTangle.shortCircuit τ (φ downEnd) w) [φ downEnd]),
      Diagram.Layered.RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  have hb : braidEnds (shortCircuitLine k) w = shortCircuitLine k :=
    braidEnds_of_pure (length_shortCircuitLine k) hw
  have hB : IsPath τ PEmpty.elim PEmpty.elim ((shortCircuitLine k).map φ)
      ((braidSlices (shortCircuitLine k) w).map (layerEquiv φ e)) ((shortCircuitLine k).map φ) :=
    (isPath_map_layerEquiv hτ (fun p => (e p).elim) fun p => (e p).elim).2
      (by simpa only [hb] using isPath_braidSlices (shortCircuitLine k) w)
  have h₁ := (generated_shortCircuitBottom e hτ k).inside (p := []) (q := []) (B := [])
    (w := [φ downEnd]) (w' := [φ downEnd])
    (C := (braidSlices (shortCircuitLine k) w).map (layerEquiv φ e) ++
      (shortCircuitTop k).map (layerEquiv φ e)) rfl
    (isPath_append.2 ⟨_, by simpa using hB, (generated_shortCircuitTop e hτ k).1⟩)
  have h₂ := (generated_shortCircuitTop e hτ k).inside (p := []) (q := []) (C := [])
    (w := [φ downEnd]) (w' := [φ downEnd])
    (B := ((List.range k).map fun j => ([], cup (φ downEnd),
        φ downEnd :: (List.replicate j [τ (φ downEnd), φ downEnd]).flatten)) ++
      (braidSlices (shortCircuitLine k) w).map (layerEquiv φ e))
    (isPath_append.2 ⟨_, (generated_shortCircuitBottom e hτ k).2.1, by simpa using hB⟩) rfl
  have ew : (whisker [] [] : Layer Λ PEmpty.{1} → _) = id := funext fun l => by simp [whisker]
  have h₃ := map_braidSlices e ((congrArg _ hb).trans (map_shortCircuitLine_eq_ofFn hτ k))
  simp only [ew, List.map_id, List.nil_append, List.append_nil, h₃, List.append_assoc] at h₁ h₂
  rw [shortCircuitWord, LayeredTangle.shortCircuit, List.map_append, List.map_append, h₃,
    List.append_assoc]
  exact h₁.trans h₂

end SlicedTangle

end Published2.Links
