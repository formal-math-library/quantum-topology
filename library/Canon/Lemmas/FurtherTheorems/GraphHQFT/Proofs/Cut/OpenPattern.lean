/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.PairedPattern

/-!
# Patterns with free edges

Ordered triangles are glued along some of their edges, and the others are listed.  Several such
patterns that meet in free edges only make a pattern with paired free edges.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsOpenPattern`: patterns with free edges.

## Main results

* `FurtherTheorems.GraphHQFT.IsOpenPattern.isPairedPattern`: several patterns with common free edges.
-/

open Function Set
open Relation (EqvGen)

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {Y : Type} [TopologicalSpace Y]

/-- **A pattern with free edges**: ordered triangles that are glued along some of their edges,
keeping the orders and respecting the signs, while nothing else is identified.  The other edges are
listed. -/
structure IsOpenPattern {T E : Type} (tri : T → C(stdSimplex ℝ (Fin 3), Y)) (positive : T → Bool)
    (mate : T × Fin 3 → Option (T × Fin 3)) (free : E → T × Fin 3) : Prop where
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  mate_ne : ∀ a, mate a ≠ some a
  mate_eq_none : ∀ a, mate a = none ↔ a ∈ range free
  free_injective : Injective free
  tri_edge : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 2),
    tri a.1 (stdSimplex.map a.2.succAbove q) = tri b.1 (stdSimplex.map b.2.succAbove q)
  direction : ∀ a b, mate a = some b →
    (positive a.1 == decide (a.2 = 1)) = !(positive b.1 == decide (b.2 = 1))
  glued : ∀ z z', tri z.1 z.2 = tri z'.1 z'.2 → EqvGen (GlueStep mate) z z'

namespace IsOpenPattern

variable {J : Type} {T E : J → Type} {tri : ∀ j, T j → C(stdSimplex ℝ (Fin 3), Y)}
  {positive : ∀ j, T j → Bool} {mate : ∀ j, T j × Fin 3 → Option (T j × Fin 3)}
  {free : ∀ j, E j → T j × Fin 3} {swap : (Σ j, E j) → Σ j, E j}

/-- An edge of one of several patterns. -/
def inPart (j : J) (a : T j × Fin 3) : (Σ j, T j) × Fin 3 :=
  (⟨j, a.1⟩, a.2)

theorem inPart_injective (j : J) : Injective (inPart (T := T) j) := fun _ _ h =>
  Prod.ext (sigma_mk_injective (congrArg Prod.fst h))
    (congrArg (Prod.snd : (Σ j, T j) × Fin 3 → Fin 3) h)

/-- **Several patterns with common free edges**: `swap` pairs the free edges of different patterns,
and these meet in such edges only. -/
theorem isPairedPattern (H : ∀ j, IsOpenPattern (tri j) (positive j) (mate j) (free j))
    (swap_swap : ∀ x, swap (swap x) = x) (swap_ne : ∀ x, (swap x).1 ≠ x.1)
    (tri_free : ∀ x (q : stdSimplex ℝ (Fin 2)),
      tri x.1 (free x.1 x.2).1 (stdSimplex.map (free x.1 x.2).2.succAbove q) =
        tri (swap x).1 (free _ (swap x).2).1 (stdSimplex.map (free _ (swap x).2).2.succAbove q))
    (direction_free : ∀ x, (positive x.1 (free x.1 x.2).1 == decide ((free x.1 x.2).2 = 1)) =
      !(positive _ (free _ (swap x).2).1 == decide ((free _ (swap x).2).2 = 1)))
    (meet : ∀ j j' t q t' q', j ≠ j' → tri j t q = tri j' t' q' → ∃ x x' u,
      swap ⟨j, x⟩ = ⟨j', x'⟩ ∧
        tri j (free j x).1 (stdSimplex.map (free j x).2.succAbove u) = tri j t q)
    (surjective : ∀ p, ∃ j t q, tri j t q = p) :
    IsPairedPattern (fun i : Σ j, T j => tri i.1 i.2) (fun i => positive i.1 i.2)
      (fun a => (mate a.1.1 (a.1.2, a.2)).map (inPart a.1.1)) (fun x => inPart x.1 (free x.1 x.2))
      swap := by
  have key : ∀ {a b : (Σ j, T j) × Fin 3}, (mate a.1.1 (a.1.2, a.2)).map (inPart a.1.1) = some b →
      ∃ j a' b', mate j a' = some b' ∧ a = inPart j a' ∧ b = inPart j b' := fun {a b} h => by
    obtain ⟨b', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, _, b', h', rfl, rfl⟩
  -- the gluing of one of the patterns
  have glue : ∀ {j} {z z' : T j × stdSimplex ℝ (Fin 3)}, tri j z.1 z.2 = tri j z'.1 z'.2 →
      EqvGen (fun z z' => GlueStep (fun a => (mate a.1.1 (a.1.2, a.2)).map (inPart a.1.1)) z z' ∨
        PairStep (fun x => inPart x.1 (free x.1 x.2)) swap z z')
        ((⟨j, z.1⟩ : Σ j, T j), z.2) (⟨j, z'.1⟩, z'.2) := fun {j z z'} h => by
    replace h := (H j).glued z z' h
    induction h with
    | rel z z' h =>
      obtain ⟨m, m', q, h, h₁, h₂⟩ := h
      exact .rel _ _ (.inl ⟨m, m', q, congrArg (Option.map (inPart j)) h, h₁, h₂⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  refine ⟨fun a b h => ?_, fun a h => ?_, ?_, ?_, swap_swap,
    fun x h => swap_ne x (congrArg Sigma.fst h), fun a b h q => ?_, tri_free, fun a b h => ?_,
    direction_free, ?_, fun p => ?_⟩
  · obtain ⟨j, a, b, h', rfl, rfl⟩ := key h
    exact congrArg (Option.map (inPart j)) ((H j).mate_symm _ _ h')
  · obtain ⟨j, a', b', h', rfl, h⟩ := key h
    exact (H j).mate_ne a' (inPart_injective j h ▸ h')
  · rintro ⟨⟨j, t⟩, l⟩
    refine Option.map_eq_none_iff.trans (((H j).mate_eq_none (t, l)).trans
      ⟨fun ⟨x, h⟩ => ⟨⟨j, x⟩, congrArg (inPart j) h⟩, ?_⟩)
    rintro ⟨⟨j', x⟩, h⟩
    obtain rfl : j' = j := congrArg (fun a : (Σ j, T j) × Fin 3 => a.1.1) h
    exact ⟨x, inPart_injective j' h⟩
  · rintro ⟨j, x⟩ ⟨j', x'⟩ h
    obtain rfl : j = j' := congrArg (fun a : (Σ j, T j) × Fin 3 => a.1.1) h
    exact congrArg (Sigma.mk j) ((H j).free_injective (inPart_injective j h))
  · obtain ⟨j, a, b, h', rfl, rfl⟩ := key h
    exact (H j).tri_edge _ _ h' q
  · obtain ⟨j, a, b, h', rfl, rfl⟩ := key h
    exact (H j).direction _ _ h'
  · rintro ⟨⟨j, t⟩, q⟩ ⟨⟨j', t'⟩, q'⟩ h
    by_cases hj : j = j'
    · subst hj
      exact glue (z := (t, q)) (z' := (t', q')) h
    · obtain ⟨x, x', u, hx, hu⟩ := meet j j' t q t' q' hj h
      have h₁ := tri_free ⟨j, x⟩ u
      have h₂ : PairStep (fun x => inPart x.1 (free x.1 x.2)) swap
          ((⟨j, (free j x).1⟩ : Σ j, T j), stdSimplex.map (free j x).2.succAbove u)
          (⟨j', (free j' x').1⟩, stdSimplex.map (free j' x').2.succAbove u) :=
        ⟨⟨j, x⟩, u, rfl, by rw [hx]; rfl⟩
      rw [hx] at h₁
      exact (glue (z := (t, q)) (z' := (_, _)) hu.symm).trans _ _ _ <| .trans _ _ _
        (.rel _ _ (.inr h₂)) (glue (z := (_, _)) (z' := (t', q')) (h₁.symm.trans (hu.trans h)))
  · obtain ⟨j, t, q, h⟩ := surjective p
    exact ⟨⟨j, t⟩, q, h⟩

end IsOpenPattern

end FurtherTheorems.GraphHQFT

end
