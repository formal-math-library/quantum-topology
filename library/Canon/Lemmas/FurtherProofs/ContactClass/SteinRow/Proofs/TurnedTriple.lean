/-
Lemmas only: the triple diagram of a turned two-handle.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.TRI.MultiPeriodic

/-!
# The triple diagram of a turned two-handle

The triple diagram `(lower, upper, third)` of a turned two-handle has circles, and it is admissible:
its multi-periodic domains are triply periodic.

## Main results

* `FurtherProofs.ContactClass.isAdmissible_triple`: admissibility.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold3 HeegaardFloer FloerAnalysis
open FloerTheory.TriangleEdges (triple)

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The diagrams of a turned two-handle have circles. -/
theorem pos_of_turnedTwoHandle (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    0 < D₀.genus + 1 - 1 := by
  obtain ⟨-, -, -, ⟨-, -, L, hL, -⟩, -⟩ := σ.surfaceEquiv.2
  obtain ⟨i, -⟩ := Finset.card_pos.1 (hL.symm ▸ one_pos)
  exact i.pos

/-- A multi-periodic domain of a triple with one basepoint is triply periodic. -/
theorem isTriplyPeriodicDomain_of_isMultiPeriodicDomain {N : MultiDiagram 3} {z : N.Surface}
    (hz : range N.w = {z}) {φ : N.Surface → ℤ} (hφ : N.IsMultiPeriodicDomain φ) :
    IsTriplyPeriodicDomain (N.curve 0) (N.curve 1) (N.curve 2) z φ := by
  have hcl : ∀ i, IsClosed (⋃ m ∈ {m | m ≠ i}, ⋃ c, range (N.curve m c)) := fun i =>
    (Set.toFinite _).isClosed_biUnion fun m _ => isClosed_familySet N.isCurveFamily_curve m
  have hfin : ∀ i, ((⋃ c, range (N.curve i c)) ∩
      ⋃ m ∈ {m | m ≠ i}, ⋃ c, range (N.curve m c)).Finite := fun i => by
    rw [inter_iUnion₂]
    exact (Set.toFinite _).biUnion fun m hm => N.finite_inter (Ne.symm hm)
  choose M hM using fun i (l : Fin N.d) => FloerAnalysis.Surgery.exists_hasJump_of_isSplit
    (N.isCurveFamily_curve i) (hcl i) (hfin i) (hφ.isSplit i) l
  have hall : (⋃ c, range (N.curve 0 c)) ∪ (⋃ m ∈ {m | m ≠ (0 : Fin 3)}, ⋃ c, range (N.curve m c)) =
      circleSet (N.curve 0) ∪ circleSet (N.curve 1) ∪ circleSet (N.curve 2) := by
    refine subset_antisymm (union_subset (fun x hx => Or.inl (Or.inl hx)) fun x hx => ?_) ?_
    · obtain ⟨m, hm, hx⟩ := mem_iUnion₂.1 hx
      fin_cases m
      exacts [absurd rfl hm, Or.inl (Or.inr hx), Or.inr hx]
    · rintro x ((hx | hx) | hx)
      exacts [Or.inl hx, Or.inr (mem_iUnion₂.2 ⟨1, by decide, hx⟩),
        Or.inr (mem_iUnion₂.2 ⟨2, by decide, hx⟩)]
  have hjump : ∀ (i : Fin 3) (T : Set N.Surface), (∀ m ≠ i, circleSet (N.curve m) ⊆ T) → ∀ l,
      HasCircleJump φ (otherCircles (N.curve i) T l) (N.curve i l) (M i l) := fun i T hT l =>
    FloerTheory.AbsoluteGrading.hasCircleJump_of_forall_hasJump fun θ hθ => hM i l θ fun hm => by
      obtain ⟨m, hmi, hm⟩ := mem_iUnion₂.1 hm
      exact hθ (Or.inl (hT m hmi hm))
  refine ⟨M 0, M 1, M 2, ?_, (hφ 0).2.1 z (hz ▸ rfl), hjump 0 _ ?_, hjump 1 _ ?_, hjump 2 _ ?_⟩
  · have h := (hφ 0).1
    rw [hall, ← compl_eq_univ_sdiff] at h
    exact h
  all_goals
    intro m hm x hx
    fin_cases m <;> first | exact absurd rfl hm | exact Or.inl hx | exact Or.inr hx

/-- **The triple of a turned two-handle is admissible.** -/
theorem isAdmissible_triple (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (hd : 0 < D₀.genus + 1 - 1) : (triple σ.toTripleData hd).IsAdmissible := by
  intro φ hφ hne
  have hadm := σ.surfaceEquiv.2.2.2.2.2
  have hoff : ∀ p, p ∉ ⋃ i, ⋃ c, range ((triple σ.toTripleData hd).curve i c) ↔
      p ∈ (circleSet D₀.lower ∪ circleSet D₀.upper ∪ circleSet σ.third)ᶜ := fun p =>
    not_congr (by
      show p ∈ ⋃ i, ⋃ c, range (![D₀.lower, D₀.upper, σ.third] i c) ↔ _
      simp [Fin.exists_fin_succ, circleSet, or_assoc])
  have key : ∀ ψ, (triple σ.toTripleData hd).IsMultiPeriodicDomain ψ →
      (∃ p ∉ ⋃ i, ⋃ c, range ((triple σ.toTripleData hd).curve i c), ψ p ≠ 0) →
      ∃ p ∉ ⋃ i, ⋃ c, range ((triple σ.toTripleData hd).curve i c), ψ p < 0 := by
    rintro ψ hψ ⟨p, hp, hne⟩
    by_contra! hc
    exact hne (hadm ψ (isTriplyPeriodicDomain_of_isMultiPeriodicDomain range_const hψ)
      (fun q hq => hc q ((hoff q).2 hq)) p ((hoff p).1 hp))
  refine ⟨?_, key φ hφ hne⟩
  obtain ⟨p, hp, hn⟩ := key (-φ) hφ.neg (hne.imp fun p hp => ⟨hp.1, neg_ne_zero.2 hp.2⟩)
  exact ⟨p, hp, neg_lt_zero.1 hn⟩

end FurtherProofs.ContactClass

end
