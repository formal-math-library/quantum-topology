/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSystem
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern

/-!
# Patterns whose free edges are paired

Ordered triangles are glued along some of their edges.  The other edges are listed and paired, and
the edges of a pair are glued as well.  Together this is a closed pattern.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsPairedPattern`: such patterns.

## Main results

* `FurtherTheorems.GraphHQFT.IsPairedPattern.exists_isClosedPattern`: they are closed patterns.
-/

open Function Set FieldTheoryResults.DeltaSurface
open Relation (EqvGen)

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {Y I E : Type} [TopologicalSpace Y]

/-- A point of a free edge and the same point on the edge paired with it. -/
def PairStep (free : E → I × Fin 3) (swap : E → E) (z z' : I × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ x q, z = ((free x).1, stdSimplex.map (free x).2.succAbove q) ∧
    z' = ((free (swap x)).1, stdSimplex.map (free (swap x)).2.succAbove q)

/-- **A pattern with paired free edges**: ordered triangles that cover the space and are glued along
their edges by `mate` or by the pairing `swap` of the other edges, keeping the orders and respecting
the signs; nothing else is identified. -/
structure IsPairedPattern (tri : I → C(stdSimplex ℝ (Fin 3), Y)) (positive : I → Bool)
    (mate : I × Fin 3 → Option (I × Fin 3)) (free : E → I × Fin 3) (swap : E → E) : Prop where
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  mate_ne : ∀ a, mate a ≠ some a
  mate_eq_none : ∀ a, mate a = none ↔ a ∈ range free
  free_injective : Injective free
  swap_swap : ∀ x, swap (swap x) = x
  swap_ne : ∀ x, swap x ≠ x
  tri_edge : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 2),
    tri a.1 (stdSimplex.map a.2.succAbove q) = tri b.1 (stdSimplex.map b.2.succAbove q)
  tri_free : ∀ x (q : stdSimplex ℝ (Fin 2)),
    tri (free x).1 (stdSimplex.map (free x).2.succAbove q) =
      tri (free (swap x)).1 (stdSimplex.map (free (swap x)).2.succAbove q)
  direction : ∀ a b, mate a = some b →
    (positive a.1 == decide (a.2 = 1)) = !(positive b.1 == decide (b.2 = 1))
  direction_free : ∀ x, (positive (free x).1 == decide ((free x).2 = 1)) =
    !(positive (free (swap x)).1 == decide ((free (swap x)).2 = 1))
  glued : ∀ z z', tri z.1 z.2 = tri z'.1 z'.2 →
    EqvGen (fun z z' => GlueStep mate z z' ∨ PairStep free swap z z') z z'
  surjective : ∀ p, ∃ i x, tri i x = p

namespace IsPairedPattern

variable {tri : I → C(stdSimplex ℝ (Fin 3), Y)} {positive : I → Bool}
  {mate : I × Fin 3 → Option (I × Fin 3)} {free : E → I × Fin 3} {swap : E → E}

open scoped Classical in
/-- **Patterns with paired free edges are closed patterns.** -/
theorem exists_isClosedPattern (H : IsPairedPattern tri positive mate free swap) {n : ℕ}
    (e : Fin n ≃ I) : ∃ positive' mate', IsClosedPattern (fun i => tri (e i)) positive' mate' := by
  let closed : I × Fin 3 → I × Fin 3 := fun a =>
    if h : ∃ x, free x = a then free (swap h.choose) else (mate a).getD a
  have closed_free : ∀ x, closed (free x) = free (swap x) := fun x => by
    have h : ∃ y, free y = free x := ⟨x, rfl⟩
    simp only [closed, dif_pos h, H.free_injective h.choose_spec]
  have closed_some : ∀ a b, mate a = some b → closed a = b := fun a b h => by
    have h' : ¬∃ x, free x = a := fun h' => by
      rw [(H.mate_eq_none a).2 h'] at h
      exact absurd h (by simp)
    simp only [closed, dif_neg h', h, Option.getD_some]
  have cases : ∀ a, (∃ x, free x = a) ∨ ∃ b, mate a = some b := fun a => by
    cases h : mate a with
    | none => exact Or.inl ((H.mate_eq_none a).1 h)
    | some b => exact Or.inr ⟨b, rfl⟩
  let mate' : Fin n × Fin 3 → Fin n × Fin 3 := fun a =>
    (e.symm (closed (e a.1, a.2)).1, (closed (e a.1, a.2)).2)
  have hmate' : ∀ a, (e (mate' a).1, (mate' a).2) = closed (e a.1, a.2) := fun a => by
    simp [mate']
  have inj : ∀ a b : Fin n × Fin 3, (e a.1, a.2) = (e b.1, b.2) → a = b := fun a b h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (Prod.snd : I × Fin 3 → Fin 3) h)
  refine ⟨fun i => positive (e i), mate', fun a => inj _ _ ?_, fun a h => ?_, fun a q => ?_,
    fun a => ?_, fun z z' h => ?_, fun p => ?_⟩
  · rw [hmate', hmate']
    rcases cases (e a.1, a.2) with ⟨x, hx⟩ | ⟨b, hb⟩
    · rw [← hx, closed_free, closed_free, H.swap_swap]
    · rw [closed_some _ _ hb, closed_some _ _ (H.mate_symm _ _ hb)]
  · have h' : closed (e a.1, a.2) = (e a.1, a.2) := (hmate' a).symm.trans (by rw [h])
    rcases cases (e a.1, a.2) with ⟨x, hx⟩ | ⟨b, hb⟩
    · rw [← hx, closed_free] at h'
      exact H.swap_ne x (H.free_injective h')
    · rw [closed_some _ _ hb] at h'
      exact H.mate_ne _ (h' ▸ hb)
  · have key : tri (e a.1) (stdSimplex.map a.2.succAbove q) = tri (closed (e a.1, a.2)).1
        (stdSimplex.map (closed (e a.1, a.2)).2.succAbove q) := by
      rcases cases (e a.1, a.2) with ⟨x, hx⟩ | ⟨b, hb⟩
      · rw [← hx, closed_free, ← H.tri_free, hx]
      · rw [closed_some _ _ hb]
        exact H.tri_edge _ _ hb q
    rw [← hmate'] at key
    exact key
  · have key : (positive (e a.1) == decide (a.2 = 1)) =
        !(positive (closed (e a.1, a.2)).1 == decide ((closed (e a.1, a.2)).2 = 1)) := by
      rcases cases (e a.1, a.2) with ⟨x, hx⟩ | ⟨b, hb⟩
      · rw [← hx, closed_free, ← H.direction_free, hx]
      · rw [closed_some _ _ hb]
        exact H.direction _ _ hb
    rw [← hmate'] at key
    exact key
  · have key : ∀ y y', EqvGen (fun z z' => GlueStep mate z z' ∨ PairStep free swap z z') y y' →
        EqvGen (EdgeStep mate') (e.symm y.1, y.2) (e.symm y'.1, y'.2) := by
      intro y y' hy
      induction hy with
      | rel y y' hyy =>
        have step : ∀ (a : I × Fin 3) (q : stdSimplex ℝ (Fin 2)), EqvGen (EdgeStep mate')
            (e.symm a.1, stdSimplex.map a.2.succAbove q)
            (e.symm (closed a).1, stdSimplex.map (closed a).2.succAbove q) := fun a q =>
          .rel _ _ ⟨a.2, q, rfl, by simp [mate']⟩
        rcases hyy with ⟨k, k', q, hm, h₁, h₂⟩ | ⟨x, q, rfl, rfl⟩
        · have := step (y.1, k) q
          rw [closed_some _ _ hm] at this
          rw [h₁, h₂]
          exact this
        · have := step (free x) q
          rwa [closed_free] at this
      | refl y => exact .refl _
      | symm y y' _ ih => exact ih.symm _ _
      | trans y y' y'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    have := key (e z.1, z.2) (e z'.1, z'.2) (H.glued _ _ h)
    simpa using this
  · obtain ⟨i, x, h⟩ := H.surjective p
    exact ⟨e.symm i, x, by simpa using h⟩

end IsPairedPattern

end FurtherTheorems.GraphHQFT

end
