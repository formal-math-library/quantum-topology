/-
A diagram with the code of a diagonal piece has shielded generators.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.CodeDomain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.DiagonalCells
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded

/-!
# Shielded generators of a realised diagonal piece

An analytic bordered diagram with the code of a diagram capped by the diagonal piece has one point
of each generator on the arcs, and the generators with this point at a turning crossing of the
piece are shielded.

## Main results

* `FloerTheory.BorderedUniqueness.isShielded_of_code`: they are shielded.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W} {m g : ℕ}
  {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {P₀ : Finset (Fin m × ZMod 4)}
  {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {a : Fin (g + 1) → Circle → L.Surface} {b : Fin (g + 1 + 1) → Circle → L.Surface}
  {l : Fin 2 → Circle → L.Surface} {pt : Fin (m + 8) → L.Surface}
  {c : Fin (m + 8) → OpenPartialHomeomorph (univ : Set L.Surface) ℂ} {w : L.Surface}

/-- A generator of a diagram with one pair of arcs has one point on them. -/
theorem existsUnique_mem_arcs (x : L.Generator) :
    ∃! p, p ∈ x.1 ∧ p ∈ ⋃ i, range (L.arc i) := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied x)
  have hocc : ∀ j, (x.1 ∩ range (L.arc j)).Nonempty ↔ j = i := fun j => by
    simpa [AnalyticBorderedDiagram.occupied] using Finset.ext_iff.1 hi j
  obtain ⟨p, hp⟩ := (hocc i).2 rfl
  refine ⟨p, ⟨hp.1, mem_iUnion.2 ⟨i, hp.2⟩⟩, fun p' ⟨hx, ha⟩ => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 ha
  obtain rfl := (hocc j).1 ⟨p', hx, hj⟩
  exact x.2.2.2.2 j ⟨hx, hj⟩ hp

/-- **Shielded generators.**  The code is read by charts of which that at the extra point turns
the end chart, and the base region contains the directions of the basepoint. -/
theorem isShielded_of_code
    (h : IsBorderedCodeAt univ a b l (oldPoint p₀) (DiagonalPiece.edge p₀ edge₀)
      (DiagonalPiece.low up₀) (DiagonalPiece.up low₀) (marked p₀ P₀) pt c w)
    (hA : (⋃ i, range (a i)) ∪ ⋃ s, range (l s) = L.alphaSet)
    (hl : ⋃ s, range (l s) = ⋃ i, range (L.arc i)) (hB : ⋃ j, range (b j) = L.betaSet)
    {u : ℂ} (hu : u ≠ 0) (hend : ∀ᶠ z in 𝓝 (0 : ℂ),
      ((c (oldPoint p₀)).symm z : L.Surface) = L.endChart.symm (u * z))
    (hbase : L.baseRay ⊆ region univ (L.alphaSet ∪ L.betaSet) w) {A : Type*}
    {eL : A → L.Generator}
    (heL : ∀ x, x ∈ range eL ↔ ∃ q, IsDiagonal q ∧ pt (newPoint q) ∈ x.1) :
    IsShielded L eL := by
  classical
  intro x a' n hn
  obtain ⟨q, hq, hqy⟩ := (heL _).1 ⟨a', rfl⟩
  have hne : ∀ q', newPoint q' ≠ oldPoint p₀ := fun q' => (oldPoint_ne_newPoint _ _).symm
  have harc : ∀ q', pt (newPoint q') ∈ ⋃ i, range (L.arc i) := fun q' => by
    obtain ⟨⟨v, hv⟩, -⟩ := h.2.1 _ (hne q')
    simp only [DiagonalPiece.low, newPoint, Equiv.symm_apply_apply, Sum.elim_inr] at hv
    exact hl ▸ mem_iUnion.2 ⟨loopOfSide q'.1.2, v, hv⟩
  have huniq : ∀ (z : L.Generator) {q₁ q₂ : Path},
      pt (newPoint q₁) ∈ z.1 → pt (newPoint q₂) ∈ z.1 → q₁ = q₂ := fun z q₁ q₂ h₁ h₂ =>
    newPoint_injective (h.1.1
      ((existsUnique_mem_arcs z).unique ⟨h₁, harc q₁⟩ ⟨h₂, harc q₂⟩))
  obtain ⟨N, hface, h0, hP, hjump, hzero⟩ :=
    CodeDomain.exists_cornerFunction h hu hend hA hB hn hbase
  have hind : ∀ (z : L.Generator) q', z.1.indicator (1 : L.Surface → ℤ) (pt (newPoint q')) =
      if pt (newPoint q') ∈ z.1 then 1 else 0 := fun z q' => Set.indicator_apply _ _ _
  by_cases hx : ∃ π, pt (newPoint π) ∈ x.1
  · obtain ⟨π, hπ⟩ := hx
    obtain ⟨rfl, hp⟩ := eq_and_eq_zero_of_diagonal hface hP (π := π) (q := q) h0 (fun q' => by
      rw [hjump _ (hne q'), hind, hind]
      congr 1
      · exact if_congr ⟨fun h' => huniq x h' hπ, fun e => e ▸ hπ⟩ rfl rfl
      · exact if_congr ⟨fun h' => huniq (eL a') h' hqy, fun e => e ▸ hqy⟩ rfl rfl) hq
    exact ⟨(heL x).2 ⟨π, hq, hπ⟩, hzero hp⟩
  · -- a source without a crossing in the piece would make a negative jump
    exfalso
    have := hjump _ (hne q)
    rw [hind, hind, if_neg fun h' => hx ⟨q, h'⟩, if_pos hqy,
      hP _ ((mem_marked_new q 1).2 (Or.inl (diagonal_outer q hq).1)),
      hP _ ((mem_marked_new q 3).2 (Or.inl (diagonal_outer q hq).2))] at this
    linarith [h0 (newPoint q, 0), h0 (newPoint q, 2)]

end FloerTheory.BorderedUniqueness

end
