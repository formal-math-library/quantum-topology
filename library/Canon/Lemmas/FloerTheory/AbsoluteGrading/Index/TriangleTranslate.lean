/-
The domains and angles of translated classes of triangles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleAngles
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary

/-!
# Translated triangles and triangles from domains

A translate of a class of triangles by a triply periodic domain has the sum of the two domains,
up to a constant, as domain, and angles continued by the whole circles of the boundary.
Conversely, a function on the regions of a pointed triple that jumps by the passages between
given angles of three corners is, up to a constant, the domain of a class of triangles with
these angles: maps to the circle turn in total zero times along the arcs.

## Main results

* `FloerTheory.AbsoluteGrading.IsTriangleDomain.translate`: the domain and angles of a translate.
* `FloerTheory.AbsoluteGrading.sum_lift_eq_zero_of_edgeEnds`: the turns along the edges of a domain.
* `FloerTheory.AbsoluteGrading.IsTriangleDomain.exists_of_edges`: the class of a domain.
-/

open scoped Manifold Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

omit [RiemannSurface S] in
/-- An edge of a domain continued by whole circles along which a second function jumps is an
edge of the sum of the two, whatever constant is added. -/
theorem hasEdgeEnds_add_turns {f P : S → ℤ} {g : Fin d → Circle → S} {C : Set S}
    {p q : SymmetricProductSpace S d} {s e : Fin d → ℝ} {j : Fin d → ℤ}
    (h : HasEdgeEnds f g C p q s e) (hg : Pairwise (Function.onFun Disjoint (range ∘ g)))
    (hP : ∀ i, HasCircleJump P (otherCircles g C i) (g i) (j i)) (k : ℤ) :
    HasEdgeEnds (fun w => f w + P w + k) g C p q s (fun i => e i + j i * (2 * π)) := by
  refine ⟨h.start, ?_, fun i θ hθ => ?_⟩
  · rw [← h.finish]
    exact congrArg _ (funext fun i => congrArg (g i) (Circle.exp_eq_exp.2 ⟨j i, rfl⟩))
  · have hoth : g i (Circle.exp θ) ∉ otherCircles g C i := by
      rintro (hm | hm)
      · exact hθ hm
      · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hg (Ne.symm hl)) (mem_range_self _) hm
    have := ((h.jump i θ hθ).add (Translates.hasJump_of_hasCircleJump (hP i) hoth)).add
      (hasJump_const (c := g i) (θ := θ) k)
    rw [add_zero, ← crossCount_add_int_mul] at this
    exact this

/-- **The turns along the edges of a domain add up to zero.** -/
theorem sum_lift_eq_zero_of_edgeEnds [CompactSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c)
    (hbc : Crosses b c) {f : S → ℤ} {O : TriangleAngles d}
    (hf : ∀ w ∈ offTriple a b c, ∀ w' ∈ connectedComponentIn (offTriple a b c) w, f w' = f w)
    (hA : HasEdgeEnds f a (circleSet b ∪ circleSet c) x v O.startA O.endA)
    (hC : HasEdgeEnds f c (circleSet a ∪ circleSet b) v y O.startC O.endC)
    (hB : HasEdgeEnds f b (circleSet a ∪ circleSet c) y x O.startB O.endB)
    (u : C(S, Circle)) {Ha Hb Hc : Fin d → ℝ → ℝ} (la : ∀ k, IsCircleLift u (a k) (Ha k))
    (lb : ∀ k, IsCircleLift u (b k) (Hb k)) (lc : ∀ k, IsCircleLift u (c k) (Hc k)) :
    ∑ k, (Ha k (O.endA k) - Ha k (O.startA k)) + ∑ k, (Hb k (O.endB k) - Hb k (O.startB k)) +
      ∑ k, (Hc k (O.endC k) - Hc k (O.startC k)) = 0 := by
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hCdef
  set s : Fin 3 → Fin d → ℝ := ![O.startA, O.startB, O.startC] with hs
  set e : Fin 3 → Fin d → ℝ := ![O.endA, O.endB, O.endC] with he
  set H : Fin 3 → Fin d → ℝ → ℝ := ![Ha, Hb, Hc] with hH
  have hCf : ∀ l, IsCurveFamily (C l) := fun l => by fin_cases l <;> assumption
  have hl : ∀ l k, IsCircleLift u (C l k) (H l k) := fun l k => by
    fin_cases l
    exacts [la k, lb k, lc k]
  have hfin : ∀ l m, l ≠ m → (circleSet (C l) ∩ circleSet (C m)).Finite := by
    have e : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' → Crosses g g' →
        (circleSet g ∩ circleSet g').Finite ∧ (circleSet g' ∩ circleSet g).Finite :=
      fun hg hg' h => ⟨finite_curves_inter hg hg' h, inter_comm _ _ ▸ finite_curves_inter hg hg' h⟩
    intro l m h
    fin_cases l <;> fin_cases m <;>
      first
        | exact absurd rfl h
        | exact (e ha hb hab).1
        | exact (e ha hb hab).2
        | exact (e ha hc hac).1
        | exact (e ha hc hac).2
        | exact (e hb hc hbc).1
        | exact (e hb hc hbc).2
  have harr : IsArrangement fun p : Fin 3 × Fin d => C p.1 p.2 := by
    refine ⟨fun p => (hCf p.1).injective p.2, fun p => (hCf p.1).contMDiff p.2,
      fun p => (hCf p.1).velocity_ne_zero p.2, ?_⟩
    rintro ⟨l, k⟩ ⟨m, j⟩ hne
    by_cases hlm : l = m
    · subst hlm
      exact finite_empty.subset
        ((hCf l).disjoint fun h => hne (Prod.ext rfl h)).inter_eq.subset
    · exact (hfin l m hlm).subset (inter_subset_inter (subset_iUnion (fun i => range (C l i)) k)
        (subset_iUnion (fun i => range (C m i)) j))
  have hset : (⋃ p : Fin 3 × Fin d, range (C p.1 p.2)) =
      circleSet a ∪ circleSet b ∪ circleSet c := by
    ext w
    simp [hCdef, Fin.exists_fin_succ, circleSet, or_assoc]
  have hcl : IsClosed (circleSet a ∪ circleSet b ∪ circleSet c) :=
    have hclosed : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (circleSet g) :=
      fun hg => isClosed_iUnion_of_finite fun i => (isCompact_range (hg.continuous i)).isClosed
    ((hclosed ha).union (hclosed hb)).union (hclosed hc)
  have h := harr.sum_curvePath_eq_zero (isPathInvariant_angleChange u) (f := f)
    (fun p hp => HS.eventually_eq_of_components hcl hf (hset ▸ hp)) isClosed_closure.isCompact
    (s := fun p => s p.1 p.2) (t := fun p => e p.1 p.2) (fun p θ hp _ _ => ?_)
  · have hone : ∀ p : Fin 3 × Fin d,
        angleChange u (curvePath (C p.1 p.2) (harr.continuous p) (s p.1 p.2) (e p.1 p.2)) =
          H p.1 p.2 (e p.1 p.2) - H p.1 p.2 (s p.1 p.2) := fun p => by
      have := (hl p.1 p.2).1
      rw [angleChange_eq u _
        (L := fun r : unitInterval => H p.1 p.2 ((1 - (r : ℝ)) * s p.1 p.2 + r * e p.1 p.2))
        (by fun_prop) fun r => (hl p.1 p.2).2 _]
      simp
    rw [Finset.sum_congr rfl fun p _ => hone p, Fintype.sum_prod_type, Fin.sum_univ_three] at h
    simpa [hs, he, hH] using h
  · have hoff : ∀ m, m ≠ p.1 → C p.1 p.2 (Circle.exp θ) ∉ circleSet (C m) := fun m hm hmem => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      exact hp (m, j) (fun e => hm (congrArg Prod.fst e)) hj
    obtain ⟨l, k⟩ := p
    fin_cases l
    · exact hA.jump k θ fun hm => hm.elim (hoff 1 (by simp)) (hoff 2 (by simp))
    · exact hB.jump k θ fun hm => hm.elim (hoff 0 (by simp)) (hoff 2 (by simp))
    · exact hC.jump k θ fun hm => hm.elim (hoff 0 (by simp)) (hoff 1 (by simp))

variable [Nonempty S]

/-- **The domain and angles of a translate**: those of the class, with the periodic domain and a
constant added and the whole circles of its boundary continued. -/
theorem IsTriangleDomain.translate (hT : IsPointedTriple a b c z)
    {ψ ψ₁ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f P : S → ℤ} {O : TriangleAngles d} {ja jb jc : Fin d → ℤ} (h : IsTriangleDomain ψ f O)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (htr : IsTranslatedBy ψ ψ₁ P) :
    ∃ k : ℤ, IsTriangleDomain ψ₁ (fun p => f p + P p + k)
      ⟨O.startA, fun i => O.endA i + ja i * (2 * π), O.startC,
        fun i => O.endC i + jc i * (2 * π), O.startB, fun i => O.endB i + jb i * (2 * π)⟩ := by
  obtain ⟨-, -, hja, hjb, hjc⟩ := hP
  obtain ⟨k, hk⟩ := htr
  obtain ⟨f₁, -, -, -, -, -, -, -, hmult, -⟩ := exists_triangle_edges hT.2.1.isCurveFamily
    hT.2.2.1.isCurveFamily hT.2.2.2.1.isCurveFamily ψ₁
  refine ⟨k, fun p h₁ h₂ h₃ n => ?_, hasEdgeEnds_add_turns h.edgeA hT.2.1.2.1 hja k,
    hasEdgeEnds_add_turns h.edgeC hT.2.2.2.1.2.1 hjc k,
    hasEdgeEnds_add_turns h.edgeB hT.2.2.1.2.1 hjb k⟩
  obtain ⟨m, hm, hm₁⟩ := hk p fun hp => hp.elim (fun hp => hp.elim h₁ h₂) h₃
  rw [(h.multiplicity p h₁ h₂ h₃ m).1 hm, hmult p h₁ h₂ h₃] at hm₁
  rw [hmult p h₁ h₂ h₃, hm₁]

/-- **The class of a domain.**  A function on the regions of a pointed triple that jumps by the
passages between angles of three corners is, up to a constant, the domain of a class of triangles
with these angles. -/
theorem IsTriangleDomain.exists_of_edges (hT : IsPointedTriple a b c z) (hd : 0 < d)
    {g : S → ℤ} {O : TriangleAngles d}
    (hg : ∀ w ∈ offTriple a b c, ∀ w' ∈ connectedComponentIn (offTriple a b c) w, g w' = g w)
    (hA : HasEdgeEnds g a (circleSet b ∪ circleSet c) x v O.startA O.endA)
    (hC : HasEdgeEnds g c (circleSet a ∪ circleSet b) v y O.startC O.endC)
    (hB : HasEdgeEnds g b (circleSet a ∪ circleSet c) y x O.startB O.endB) :
    ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (κ : ℤ), IsTriangleDomain ψ (fun p => g p + κ) O := by
  have := hT.1.compactSpace
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  obtain ⟨ψ, f, hf, hmult, hfA, hfC, hfB⟩ := exists_triangleClass_of_arcs hT.1
    (show 2 ≤ d ∨ (d = 1 ∧ d ≤ 1) by omega) ha hb hc hA.start hA.finish hC.start hC.finish
    hB.start hB.finish fun u Ha Hb Hc la lb lc => sum_lift_eq_zero_of_edgeEnds ha hb hc
      hT.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses hT.2.2.2.2.2.2.1.crosses hg hA hC hB u la lb lc
  set κ := f z - g z with hκ
  have key : ∀ {e : Fin d → Circle → S} {C : Set S} {p q : SymmetricProductSpace S d}
      {s t : Fin d → ℝ}, HasEdgeEnds f e C p q s t → HasEdgeEnds g e C p q s t →
      ∀ i, HasCircleJump (fun w => f w - g w - κ) (otherCircles e C i) (e i) 0 := by
    intro e C p q s t hfe hge i
    refine hasCircleJump_of_forall_hasJump fun θ hθ => ?_
    have h := ((hfe.jump i θ fun hm => hθ (Or.inl hm)).sub
      (hge.jump i θ fun hm => hθ (Or.inl hm))).sub (hasJump_const (c := e i) (θ := θ) κ)
    rw [sub_self, sub_zero] at h
    exact h
  have hzero := hT.eq_zero_of_boundary_zero (P := fun w => f w - g w - κ)
    ⟨fun p hp q hq => by
        show f q - g q - κ = f p - g p - κ
        rw [hg p hp q hq, hf p hp q hq],
      sub_self κ, key hfA hA, key hfB hB, key hfC hC⟩
  refine ⟨ψ, κ, fun p h₁ h₂ h₃ n => ?_, ?_, ?_, ?_⟩
  · have h0 : f p - g p - κ = 0 := hzero p fun hp => hp.elim (fun hp => hp.elim h₁ h₂) h₃
    rw [hmult p h₁ h₂ h₃, show f p = g p + κ by linarith]
  all_goals
    refine ⟨?_, ?_, fun i θ hθ => ?_⟩
  · exact hA.start
  · exact hA.finish
  · have h := (hA.jump i θ hθ).add (hasJump_const (c := a i) (θ := θ) κ)
    rwa [add_zero] at h
  · exact hC.start
  · exact hC.finish
  · have h := (hC.jump i θ hθ).add (hasJump_const (c := c i) (θ := θ) κ)
    rwa [add_zero] at h
  · exact hB.start
  · exact hB.finish
  · have h := (hB.jump i θ hθ).add (hasJump_const (c := b i) (θ := θ) κ)
    rwa [add_zero] at h

end FloerTheory.AbsoluteGrading

end
