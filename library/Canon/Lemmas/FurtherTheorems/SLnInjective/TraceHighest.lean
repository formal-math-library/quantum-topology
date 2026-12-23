/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeDirections
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceRelations
import Canon.Lemmas.FurtherTheorems.SLnInjective.HighestInjective
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersStandard
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionSpan
import Canon.Lemmas.FurtherTheorems.SLnInjective.StackValues
import Canon.Lemmas.FurtherTheorems.SLnInjective.StandardTwo
import Canon.Lemmas.Skein.TriangleCut

/-!
# The quantum trace of webs with highest states

For `n = 2` and `n = 3` a combination of `n`-webs with highest states is zero if its quantum trace
is.  Modulo webs with fewer points on the edges such webs are combinations of standard webs: over
each face these consist of arcs around the corners, for `n = 3` together with tripods.  Over a
triangle the traces of standard webs have different leading monomials.

## Main results

* `FurtherTheorems.SLnInjective.eq_zero_of_trace_two`: the case `n = 2`.
* `FurtherTheorems.SLnInjective.eq_zero_of_trace_three`: the case `n = 3`.
-/

open scoped Manifold ContDiff
open Set Function Skein Surface SLnTriangle

universe u v t

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- There are finitely many standard tangles with given ends. -/
instance finite_pieceCount (p q : Fin 3 → ℕ) : Finite (PieceCount p q) := by
  have h1 : ∀ d : PieceCount p q, ∀ i j, d.arc i j < p i + 1 := fun d i j => by
    have h := d.sum_arc_add i
    have := Finset.single_le_sum (f := fun j => d.arc i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  have h2 : ∀ d : PieceCount p q, ∀ b, d.tripod b < p 0 + q 0 + 1 := fun d b => by
    have h := d.sum_arc_add 0
    have h' := d.sum_arc_add' 0
    cases b <;> omega
  refine Finite.of_injective
    (β := (∀ i : Fin 3, Fin 3 → Fin (p i + 1)) × (Bool → Fin (p 0 + q 0 + 1)))
    (fun d => (fun i j => ⟨d.arc i j, h1 d i j⟩, fun b => ⟨d.tripod b, h2 d b⟩)) ?_
  rintro ⟨a, b, _, _, _, _⟩ ⟨a', b', _, _, _, _⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : a = a' := funext fun i => funext fun j =>
    congrArg Fin.val (congrFun (congrFun h1 i) j)
  obtain rfl : b = b' := funext fun b => congrArg Fin.val (congrFun h2 b)
  rfl

/-- In each of the words the letters `true` come first. -/
def HasSortedSides (c : Fin 3 → List Bool) : Prop :=
  ∀ k, ∃ i j, c k = List.replicate i true ++ List.replicate j false

/-- The numbers of letters in sorted words. -/
theorem HasSortedSides.eq {c : Fin 3 → List Bool} (h : HasSortedSides c) (k : Fin 3) :
    c k = List.replicate ((c k).count true) true ++ List.replicate ((c k).count false) false := by
  obtain ⟨i, j, h⟩ := h k
  rw [h]
  simp [List.count_replicate]

/-- The numbers of the arcs and tripods in a standard tangle over a face with the words `c` at its
sides, if these are sorted. -/
abbrev TripodIndex (c : Fin 3 → List Bool) : Type :=
  {_d : PieceCount (fun k => (c k).count false) fun k => (c k).count true // HasSortedSides c}

/-- The standard `3`-webs over a face. -/
def tripodTangle (c : Fin 3 → List Bool) (d : TripodIndex c) : FaceTangle 3 (portWord c) :=
  standardTangle d.2.eq d.1

/-- The numbers of the arcs in a standard tangle over a face with the words `c` at its sides, if
these are the powers of three letters that are not all the same. -/
abbrev ArcIndex (c : Fin 3 → List Bool) : Type :=
  {_m : {m : Fin 3 → ℕ // ∀ k, (c k).length = m k + m (k + 1)} //
    ∃ d : Fin 3 → Bool, (∃ i j, d i ≠ d j) ∧ ∀ k, c k = List.replicate (c k).length (d k)}

/-- There are finitely many standard tangles with given ends. -/
instance finite_arcIndex (c : Fin 3 → List Bool) : Finite (ArcIndex c) := by
  refine Finite.of_injective (β := ∀ i : Fin 3, Fin ((c i).length + 1))
    (fun m i => ⟨m.1.1 i, by have := m.1.2 i; omega⟩) fun m m' h => ?_
  exact Subtype.ext (Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

/-- The standard `2`-webs over a face. -/
def arcTangle (c : Fin 3 → List Bool) (d : ArcIndex c) : FaceTangle 2 (portWord c) :=
  standardTangleTwo (a := fun k => (c k).length) d.2.choose_spec.2 d.2.choose_spec.1 d.1

/-- The directions at the sides of the faces give slopes. -/
theorem exists_slopes {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) : ∃ (δ : F → Fin 3 → Bool) (ε : F → Fin 3 → ℝ),
    (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → δ g l = !δ f k) ∧
    (∀ f, δ f 1 = !δ f 0) ∧
    (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l) ∧
    ∀ f k, ε f k = 1 ∨ ε f k = -1 := by
  obtain ⟨δ, h1, h2⟩ := exists_edgeDirections lam
  refine ⟨δ, fun f k => bif δ f k then 1 else -1, h1, h2, fun f k g l hne he => ?_, fun f k => ?_⟩
  · dsimp only
    rw [h1 f k g l hne he]
    cases δ f k <;> simp
  · dsimp only
    cases δ f k <;> simp

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]

section Span

variable {F E : Type*} [Fintype F] {lam : IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}

/-- **The standard `3`-webs span** the webs with highest states, modulo webs with fewer points. -/
theorem mk_mem_sup_three (r : Rˣ) (hlam : lam.IsSmooth (𝓡∂ 2) o) (hκ : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε' : ∀ f k, ε f k = 1 ∨ ε f k = -1) {W : FramedWeb (𝓡∂ 2) S 3}
    (hW : W.IsTransverse lam.interiorEdgeSet) (hh : HasHighestStates W) :
    StatedSLnSkein.mk o R r W ∈
      Submodule.span R (standardValues o r lam κ ε {c | ∀ f, HasSortedSides (c f)} tripodTangle
        (sidePoints lam W)) ⊔ fewerPoints 3 o r lam (sidePoints lam W) := by
  have := lam.t2Space
  refine mk_mem_sup_of_sorted (by norm_num) hlam hκ hε hε' (fun w hw => hw)
    (fun w hw hc x f => ?_) hW hh
  have hL := isFaceFunctional_faceClass (R := R) (.inr rfl) hκ r hε hε' hc x f
  have hs : HasSortedSides (w f) := hw f
  refine Submodule.span_mono ?_ (hL.mem_span_standardTangle hs.eq (x f))
  rintro _ ⟨d, rfl⟩
  exact ⟨⟨d, hs⟩, rfl⟩

/-- **The standard `2`-webs span** the webs with highest states, modulo webs with fewer points. -/
theorem mk_mem_sup_two (r : Rˣ) (hlam : lam.IsSmooth (𝓡∂ 2) o) (hκ : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε' : ∀ f k, ε f k = 1 ∨ ε f k = -1) {δ : F → Fin 3 → Bool}
    (hδ : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → δ g l = !δ f k)
    (hδ' : ∀ f, δ f 1 = !δ f 0) {W : FramedWeb (𝓡∂ 2) S 2}
    (hW : W.IsTransverse lam.interiorEdgeSet) (hh : HasHighestStates W) :
    StatedSLnSkein.mk o R r W ∈
      Submodule.span R (standardValues o r lam κ ε
        {c | ∀ f k, c f k = List.replicate (c f k).length (δ f k)} arcTangle
          (sidePoints lam W)) ⊔ fewerPoints 2 o r lam (sidePoints lam W) := by
  have := lam.t2Space
  refine mk_mem_sup_of_directed hlam hκ hε hε' hδ (fun w hw f k => ?_) (fun w hw hc x f => ?_) hW hh
  · obtain ⟨a, h⟩ := hw f k
    rw [h, List.length_replicate]
  have hL := isFaceFunctional_faceClass (R := R) (.inl rfl) hκ r hε hε' hc x f
  have hd : ∃ d : Fin 3 → Bool, (∃ i j, d i ≠ d j) ∧
      ∀ k, w f k = List.replicate (w f k).length (d k) :=
    ⟨δ f, ⟨1, 0, by rw [hδ']; simp⟩, hw f⟩
  refine Submodule.span_mono ?_
    (hL.mem_span_standardTangleTwo hd.choose_spec.2 hd.choose_spec.1 (x f))
  rintro _ ⟨d, rfl⟩
  exact ⟨⟨d, hd⟩, rfl⟩

end Span

section Trace

variable {w : Rˣ} {F : Type v} [Fintype F] {E : Type t} {lam : IdealTriangulation S F E}

/-- **The quantum trace is injective on combinations of `3`-webs with highest states.** -/
theorem eq_zero_of_trace_three {Tr : ∀ (S : Type u) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
      (lam : IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        (StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] FockGoncharovTorus R w lam 3)}
    (hTr : IsSLnQuantumTrace 3 w Tr) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    {x : StatedSLnSkein 3 o R (w ^ 3)}
    (hx : x ∈ Submodule.span R (StatedSLnSkein.mk o R (w ^ 3) '' {W | HasHighestStates W}))
    (h0 : Tr S o F E lam hlam x = 0) : x = 0 := by
  obtain ⟨-, ε, -, -, hε, hε'⟩ := exists_slopes lam
  refine eq_zero_of_trace_of_standard (std := tripodTangle) (C := fun _ => {c | HasSortedSides c})
    (by norm_num) hTr hlam (ε := ε) (fun f k => ?_)
    (fun κ hκ W hW hh => mk_mem_sup_three _ hlam hκ hε hε' hW hh) (fun f κ hκ U hU => ?_)
    (fun φ₀ hφ f => ?_) hx h0
  · rcases hε' f k with h | h <;> rw [h] <;> norm_num
  · refine SetLike.le_def.1 (sup_le_sup (Submodule.span_mono ?_) le_rfl) (mk_mem_sup_three _
      ModelTriangle.isSmooth_triangulation hκ (fun _ k _ l hne hs => ?_) (fun _ => hε' f)
      (isTransverse_unit U) hU)
    · rintro _ ⟨c, hc, h⟩
      exact ⟨c, hc (), h⟩
    · exact (hne (Prod.ext rfl (IdealTriangulation.side_unit_injective _ hs))).elim
  · obtain ⟨s, hs, hind⟩ := exists_pieceProducts ModelTriangle.isSmooth_triangulation hφ
    let e : (Σ c : {c | HasSortedSides c}, TripodIndex c.1) → Σ c : {c : Fin 3 → List Bool |
        ∀ k, ∃ i j, c k = List.replicate i true ++ List.replicate j false},
          PieceCount (fun k => (c.1 k).count false) (fun k => (c.1 k).count true) :=
      fun p => ⟨p.1, p.2.1⟩
    have he : Injective e := by
      rintro ⟨c, d, hd⟩ ⟨c', d', hd'⟩ h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq h2
      rfl
    exact ⟨fun p => s (e p), fun p => Submodule.subset_span (hs (e p)), hind.comp e he⟩

/-- **The quantum trace is injective on combinations of `2`-webs with highest states.** -/
theorem eq_zero_of_trace_two {Tr : ∀ (S : Type u) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
      (lam : IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        (StatedSLnSkein 2 o R (w ^ 2) →ₐ[R] FockGoncharovTorus R w lam 2)}
    (hTr : IsSLnQuantumTrace 2 w Tr) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    {x : StatedSLnSkein 2 o R (w ^ 2)}
    (hx : x ∈ Submodule.span R (StatedSLnSkein.mk o R (w ^ 2) '' {W | HasHighestStates W}))
    (h0 : Tr S o F E lam hlam x = 0) : x = 0 := by
  obtain ⟨δ, ε, hδ, hδ', hε, hε'⟩ := exists_slopes lam
  refine eq_zero_of_trace_of_standard (std := arcTangle)
    (C := fun f => {c | ∀ k, c k = List.replicate (c k).length (δ f k)}) (by norm_num) hTr hlam
    (ε := ε) (fun f k => ?_) (fun κ hκ W hW hh => mk_mem_sup_two _ hlam hκ hε hε' hδ hδ' hW hh)
    (fun f κ hκ U hU => ?_) (fun φ₀ hφ f => ?_) hx h0
  · rcases hε' f k with h | h <;> rw [h] <;> norm_num
  · refine SetLike.le_def.1 (sup_le_sup (Submodule.span_mono ?_) le_rfl) (mk_mem_sup_two _
      ModelTriangle.isSmooth_triangulation hκ (fun _ k _ l hne hs => ?_) (fun _ => hε' f)
      (δ := fun _ => δ f) (fun _ k _ l hne hs => ?_) (fun _ => hδ' f) (isTransverse_unit U) hU)
    · rintro _ ⟨c, hc, h⟩
      exact ⟨c, hc (), h⟩
    all_goals exact (hne (Prod.ext rfl (IdealTriangulation.side_unit_injective _ hs))).elim
  · obtain ⟨s, hs, hind⟩ := exists_arcProducts hφ (δ f)
    let e : (Σ c : {c : Fin 3 → List Bool | ∀ k, c k = List.replicate (c k).length (δ f k)},
        ArcIndex c.1) → Σ c : {c : Fin 3 → List Bool | ∀ k, ∃ i, c k = List.replicate i (δ f k)},
          {m : Fin 3 → ℕ // ∀ k, (c.1 k).length = m k + m (k + 1)} :=
      fun p => ⟨⟨p.1.1, fun k => ⟨_, p.1.2 k⟩⟩, p.2.1⟩
    have he : Injective e := by
      rintro ⟨⟨c, hc⟩, d, hd⟩ ⟨⟨c', hc'⟩, d', hd'⟩ h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      obtain rfl := congrArg Subtype.val h1
      obtain rfl := eq_of_heq h2
      rfl
    exact ⟨fun p => s (e p), fun p => Submodule.subset_span (hs (e p)), hind.comp e he⟩

end Trace

end FurtherTheorems.SLnInjective
