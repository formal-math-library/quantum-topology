import Canon.Kontsevich.StringLink
import Canon.Lemmas.Jacobi.StrandChords

/-!
# Two chords that meet on a middle strand

The Kontsevich integral of a tangle lists the feet of its chord diagrams along the components.
On three strands, take the chord between the first two strands and the chord between the last
two: their feet on the middle strand can be met in two orders. The two chord diagrams have
different classes in the space of Jacobi diagrams on three strands; the weight system of the
cross product, with matrix entries along the strands, tells them apart. On circles the two
orders differ by a rotation of the middle component, so the inequality belongs to strands.

## Main results

* `Kontsevich.stringLinkIntegral.so3Sum_feetDiagram_middle_fst`,
  `Kontsevich.stringLinkIntegral.so3Sum_feetDiagram_middle_snd`: the state sums of the two
  diagrams, `1` and `0`.
* `Kontsevich.stringLinkIntegral.of_feetDiagram_middle_ne`: the two classes are different.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi TangleDiagram Diagram

/-- The chord to which a half-edge of a chord diagram listed by its feet belongs. -/
def feetEdge (d : ℕ) : HalfEdge (Fin 0) (Fin d × Bool) → Fin d
  | Sum.inl (v, _) => v.elim0
  | Sum.inr (j, _) => j

/-- Every chord has a half-edge. -/
theorem feetEdge_surjective (d : ℕ) : Function.Surjective (feetEdge d) :=
  fun j => ⟨Sum.inr (j, false), rfl⟩

/-- Two half-edges of a chord diagram listed by its feet lie on the same chord exactly when they
are equal or partners. -/
theorem feetEdge_eq_iff {m d : ℕ} (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) :
    ∀ x y : HalfEdge (Fin 0) (Fin d × Bool),
      feetEdge d x = feetEdge d y ↔ y = x ∨ y = (feetDiagram W hW).graph.pair x := by
  rintro (⟨v, _⟩ | ⟨j, b⟩) (⟨v', _⟩ | ⟨j', b'⟩)
  · exact v.elim0
  · exact v.elim0
  · exact v'.elim0
  · change j = j' ↔ _
    constructor
    · rintro rfl
      by_cases hb : b' = b
      · exact Or.inl (by rw [hb])
      · refine Or.inr ?_
        change Sum.inr (j, b') = Sum.inr (j, !b)
        cases b <;> cases b' <;> simp_all
    · rintro (h | h)
      · exact (congrArg Prod.fst (Sum.inr.inj h)).symm
      · have h' : (Sum.inr (j', b') : HalfEdge (Fin 0) (Fin d × Bool)) = Sum.inr (j, !b) := h
        exact (congrArg Prod.fst (Sum.inr.inj h')).symm

/-- The chord between the first two of three components and the chord between the last two,
the foot of the first chord coming first on the middle component: a chord diagram. -/
theorem isFeetCode_middle_fst :
    IsFeetCode (![[(0, false)], [(0, true), (1, false)], [(1, true)]] :
      Fin 3 → List (Fin 2 × Bool)) := by
  refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases i' <;> simp at h ⊢
  · rcases f with ⟨j, b⟩
    fin_cases j <;> cases b
    · exact ⟨(0 : Fin 3), by simp⟩
    · exact ⟨(1 : Fin 3), by simp⟩
    · exact ⟨(1 : Fin 3), by simp⟩
    · exact ⟨(2 : Fin 3), by simp⟩

/-- The chord between the first two of three components and the chord between the last two,
the foot of the second chord coming first on the middle component: a chord diagram. -/
theorem isFeetCode_middle_snd :
    IsFeetCode (![[(0, false)], [(1, false), (0, true)], [(1, true)]] :
      Fin 3 → List (Fin 2 × Bool)) := by
  refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases i' <;> simp at h ⊢
  · rcases f with ⟨j, b⟩
    fin_cases j <;> cases b
    · exact ⟨(0 : Fin 3), by simp⟩
    · exact ⟨(1 : Fin 3), by simp⟩
    · exact ⟨(1 : Fin 3), by simp⟩
    · exact ⟨(2 : Fin 3), by simp⟩

/-- The integral state sum of the two chords on three strands with the foot of the first chord
first on the middle strand, for the matrix entries `(1, 2)`, `(1, 0)`, `(2, 0)`. -/
theorem so3Sum_feetDiagram_middle_fst :
    ((feetDiagram _ isFeetCode_middle_fst).so3Sum
      fun s => so3Entry ℤ (![1, 1, 2] s) (![2, 0, 0] s)) = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ (feetEdge 2) (feetEdge_surjective 2)
    (feetEdge_eq_iff _ _)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The integral state sum of the two chords on three strands with the foot of the second chord
first on the middle strand, for the matrix entries `(1, 2)`, `(1, 0)`, `(2, 0)`. -/
theorem so3Sum_feetDiagram_middle_snd :
    ((feetDiagram _ isFeetCode_middle_snd).so3Sum
      fun s => so3Entry ℤ (![1, 1, 2] s) (![2, 0, 0] s)) = 0 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ (feetEdge 2) (feetEdge_surjective 2)
    (feetEdge_eq_iff _ _)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- On three strands, the chord between the first two strands and the chord between the last
two have different classes for the two orders of their feet along the middle strand: the weight
system of the cross product separates them. -/
theorem of_feetDiagram_middle_ne (k : Type*) [CommRing k] [Nontrivial k] :
    TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        (feetDiagram _ isFeetCode_middle_fst)
      ≠ TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        (feetDiagram _ isFeetCode_middle_snd) := by
  intro h
  have h1 := congrArg (so3Strands k ![1, 1, 2] ![2, 0, 0]) h
  rw [so3Strands_of_intCast, so3Strands_of_intCast, so3Sum_feetDiagram_middle_fst,
    so3Sum_feetDiagram_middle_snd] at h1
  norm_num at h1

end stringLinkIntegral

end Kontsevich
