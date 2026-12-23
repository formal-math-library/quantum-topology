/-
Simple connectivity of complexes of edges and triangles.
-/
import Canon.Lemmas.Links2.Proofs.FinePattern.Cocycle
import Canon.Lemmas.Links2.Proofs.FinePattern.Holonomy
import Canon.Published2.SimplicialPath

/-!
# Simple connectivity of complexes of edges and triangles

The proofs call a complex of edges and triangles simply connected when every labelling of its edges
by a group that is trivial round the triangles is a coboundary.  This says that every closed edge
path is null-homotopic.  The official notion also asks that the complex be connected.

## Main results

* `Published2.Links.FinePattern.isSimplyConnectedComplex_iff`: closed edge paths are null.
* `Published2.Links.FinePattern.isSimplyConnectedWith_iff`: the official notion.
-/

universe u v

open SimpleGraph

namespace Published2.Links.FinePattern

open _root_.FinePattern (IsClosedComplex IsSimplyConnectedComplex)
open TwoComplex (holonomy)

variable {V : Type u} [DecidableEq V] {K : Set (Finset V)} {hK : IsClosedComplex K}

/-- Two vertices are joined in the two-skeleton when they span an edge in `K`. -/
theorem adj_twoSkeleton {a b : V} :
    (twoSkeleton (complex K hK)).Adj a b ↔ a ≠ b ∧ {a, b} ∈ K := by
  refine and_congr_right fun hab => ⟨?_, fun h => ⟨_, (pair_mem_complex hab).2 h, by simp, by simp⟩⟩
  rintro ⟨s, h1 | ⟨h23, hs⟩, ha, hb⟩
  · exact absurd (Finset.card_le_one.1 h1.le a ha b hb) hab
  · exact pair_mem hK hs h23 hab ha hb

/-- The cocycles of the two-skeleton are the labellings of edges that are inverse on reversed edges
and trivial round triangles. -/
theorem isCocycle_twoSkeleton_iff {H : Type v} [Group H] (ω : V → V → H) :
    TwoComplex.IsCocycle (twoSkeleton (complex K hK)) ω ↔
      (∀ a c, a ≠ c → ({a, c} : Finset V) ∈ K → ω a c * ω c a = 1) ∧
        ∀ a c d, a ≠ c → c ≠ d → a ≠ d → ({a, c, d} : Finset V) ∈ K →
          ω a c * ω c d * ω d a = 1 := by
  have hol : ∀ {a c d : V} (h1 : (twoSkeleton (complex K hK)).Adj a c)
      (h2 : (twoSkeleton (complex K hK)).Adj c d) (h3 : (twoSkeleton (complex K hK)).Adj d a),
      holonomy ω (.cons h1 (.cons h2 (.cons h3 .nil))) = ω a c * ω c d * ω d a :=
    fun _ _ _ => (congrArg (_ * ·) (congrArg (_ * ·) (mul_one _))).trans (mul_assoc _ _ _).symm
  constructor
  · refine fun h => ⟨fun a c hac hK' => h.mul_symm a c (adj_twoSkeleton.2 ⟨hac, hK'⟩),
      fun a c d hac hcd had hmem => ?_⟩
    have hs := (triple_mem_complex (hK := hK) hac had hcd).2 hmem
    have h1 : (twoSkeleton (complex K hK)).Adj a c := ⟨hac, _, hs, by simp, by simp⟩
    have h2 : (twoSkeleton (complex K hK)).Adj c d := ⟨hcd, _, hs, by simp, by simp⟩
    have h3 : (twoSkeleton (complex K hK)).Adj d a := ⟨had.symm, _, hs, by simp, by simp⟩
    rw [← hol h1 h2 h3]
    refine h.cell a _ ⟨rfl, _, hs, fun w hw => ?_⟩
    change w ∈ [a, c, d, a] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨h2, h3⟩
    refine ⟨fun a b hab => ?_, ?_⟩
    · obtain ⟨hne, hK'⟩ := adj_twoSkeleton.1 hab
      exact h2 a b hne hK'
    · rintro a p ⟨hp, s, hs, hmem⟩
      match p, hp, hmem with
      | .cons (v := c) h1 (.cons (v := d) h2 (.cons h3' .nil)), _, hmem =>
        change ∀ w ∈ [a, c, d, a], w ∈ s at hmem
        have hsub : {a, c, d} ⊆ s := by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
        rw [hol]
        exact h3 a c d h1.1 h2.1 h3'.1.symm ((triple_mem_complex h1.1 h3'.1.symm h2.1).1
          (((complex K hK).isRelLowerSet_faces hs).2 hsub (by simp)))

/-- Let `K` be a set of edges and triangles that contains the sides of its triangles.  It is simply
connected in the sense of `FinePattern.IsSimplyConnectedComplex`, with groups of a universe that
contains that of the vertices, exactly when all closed edge paths are null-homotopic. -/
theorem isSimplyConnectedComplex_iff :
    IsSimplyConnectedComplex.{u, max u v} K ↔
      ∀ (a : V) (p : (twoSkeleton (complex K hK)).Walk a a),
        WalkHomotopic (twoSkeleton (complex K hK)).cells p .nil := by
  constructor
  · intro h
    refine TwoComplex.walkHomotopic_nil fun r => ?_
    let e : ULift.{v} (EdgePathGroup (twoSkeleton (complex K hK)) r) ≃* _ := MulEquiv.ulift
    have hω := (isCocycle_twoSkeleton_iff _).1
      (TwoComplex.isCocycle_loopLabel (K := twoSkeleton (complex K hK)) r)
    obtain ⟨f, hf⟩ := h _ (fun a b => e.symm (TwoComplex.loopLabel _ r a b))
      (fun a c hac hK' => by rw [← map_mul, hω.1 a c hac hK', map_one])
      fun a c d hac hcd had hmem => by
        rw [← map_mul, ← map_mul, hω.2 a c d hac hcd had hmem, map_one]
    refine ⟨fun a => e (f a), fun a b hab => ?_⟩
    obtain ⟨hne, hK'⟩ := adj_twoSkeleton.1 hab
    rw [← map_inv, ← map_mul, ← hf a b hne hK', MulEquiv.apply_symm_apply]
  · intro h H _ ω h2 h3
    obtain ⟨f, hf⟩ := ((isCocycle_twoSkeleton_iff (hK := hK) ω).2 ⟨h2, h3⟩).isCoboundary h
    exact ⟨f, fun a c hac hK' => hf a c (adj_twoSkeleton.2 ⟨hac, hK'⟩)⟩

/-- **Simple connectivity agrees, up to connectedness.**  A set of edges and triangles that contains
the sides of its triangles is connected and simply connected in the official sense exactly when its
graph is connected and it is simply connected in the sense of
`FinePattern.IsSimplyConnectedComplex`, with groups of a universe that contains that of the
vertices. -/
theorem isSimplyConnectedWith_iff :
    (twoSkeleton (complex K hK)).IsSimplyConnectedWith (twoSkeleton (complex K hK)).cells ↔
      (twoSkeleton (complex K hK)).Connected ∧ IsSimplyConnectedComplex.{u, max u v} K :=
  and_congr_right fun _ => isSimplyConnectedComplex_iff.symm

end Published2.Links.FinePattern
