/-
The end of the assembly: unit cycles near the puncture of a nice diagram give equivalences.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.LeftLoops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Shrunk
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.CappedRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.End
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.NearPuncture
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Proofs.Code

/-!
# The end of the chain of unit cycles

A left piece of a code has a generator of each idempotent as soon as the code has one, so at a
small chart of a nice diagram the capped pieces are regular at the complex structure.  A unit
cycle there gives a morphism whose part without chords is an equivalence.

## Main results

* `FloerTheory.BorderedUniqueness.IsLeftPiece.exists_occupied`: the idempotents of a left piece.
* `FloerTheory.BorderedUniqueness.hasChordFreeEquivalence_end`: the end.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.LoopExchange BorderedFloer.CurveClassification FloerTheory.DiagonalPiece
  FloerTheory.BorderedUniqueness.Mirror FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Cap
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- A structure without generators maps onto any other. -/
theorem hasChordFreeEquivalence_of_isEmpty {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] [IsEmpty G] (N : TypeD G) (X : TypeD G') : HasChordFreeEquivalence N X :=
  ⟨Empty, inferInstance, inferInstance, Empty.elim, 0, fun y => y.elim,
    fun _ ⟨x, _⟩ => isEmptyElim x, fun y => y.elim, fun x => isEmptyElim x,
    Matrix.ext fun x => isEmptyElim x, fun x => isEmptyElim x, Matrix.ext fun x => isEmptyElim x,
    0, 0, 0, fun y => y.elim, fun x => isEmptyElim x, fun y => y.elim,
    Matrix.ext fun y => y.elim, Matrix.ext fun x => isEmptyElim x, Matrix.ext fun y => y.elim⟩

/-- **The left piece completes the generators of a capped piece**: of each idempotent it has a
generator, as soon as the code has one. -/
theorem IsLeftPiece.exists_occupied {L : AnalyticBorderedDiagram torusCircle.reverse}
    {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
    {eL : BorderedGenerators p₀ low up → L.Generator} (hL : IsLeftPiece L N hi edge P eL)
    (x : BorderedGenerators p₀ low up) (i : Fin 2) : ∃ ξ : L.Generator, L.occupied ξ = {i}ᶜ := by
  obtain ⟨α, β, pt, c, w, h, -, -, -⟩ := hL.read
  obtain ⟨φ, -, hocc⟩ := exists_generatorEquiv (α := α) (β := β) (π := Fin.revPerm) h
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  obtain ⟨q, hq, hqi⟩ : ∃ q : CurvePairing.Path, q.start = N.idem x ∧ (q.stop = 0 ↔ i = 0) := by
    generalize N.idem x = a
    revert a i
    decide
  refine ⟨φ (cappedGenerators hi ⟨(x, q), hq.symm⟩), ?_⟩
  have hone : (1 : Fin (2 * 1)) ∈ L.occupied (φ (cappedGenerators hi ⟨(x, q), hq.symm⟩)) ↔
      i = 0 := by
    rw [← hqi, ← generatorIdem_cappedGenerators hi ⟨(x, q), hq.symm⟩]
    refine (hocc _ 0).trans ?_
    simp only [generatorIdem]
    split_ifs with h0 <;> simp [h0]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied
    (φ (cappedGenerators hi ⟨(x, q), hq.symm⟩)))
  rw [ha, Finset.mem_singleton] at hone
  rw [ha]
  exact (by decide : ∀ a i : Fin (2 * 1), (1 = a ↔ i = 0) → ({a} : Finset (Fin (2 * 1))) = {i}ᶜ)
    a i hone

theorem hasChordFreeEquivalence_end {L : AnalyticBorderedDiagram torusCircle.reverse}
    {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
    (h₀ : IsLoopCode p₀ edge low P) (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P)
    {eL : BorderedGenerators p₀ low up → L.Generator} (hL : IsLeftPiece L N hi edge P eL)
    {K' : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → K'.Surface} {m' : ℕ}
    {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
    {low' : Fin m' → Fin K'.alphaCount ⊕ Fin 2} {up' : Fin m' → Fin (K'.alphaCount + 1)}
    {P' : Finset (Fin m' × ZMod 4)} (h : IsReadCode K' γ p₀' edge' low' up' P')
    {X : TypeD (BorderedGenerators p₀' low' up')} (hXi : ∀ x, X.idem x = generatorIdem low' x.1)
    (hX : X.δ = typeDMatrix p₀' edge' low' up' P')
    (hc : Glue.HoldsNearPuncture (fun H => HasUnitCycle L H eL (unitMatrix N.idem N.δ)) K') :
    HasChordFreeEquivalence N X := by
  rcases isEmpty_or_nonempty (BorderedGenerators p₀ low up) with hN | ⟨⟨x⟩⟩
  · exact hasChordFreeEquivalence_of_isEmpty N X
  obtain ⟨r, hr, hc⟩ := hc.exists_radius
  have hmin : 0 < min r 1 := lt_min hr one_pos
  have hs : min r 1 / 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨half_pos hmin, ((half_lt_self hmin).trans_le (min_le_right _ _)).le⟩
  have hcyc : HasUnitCycle L (shrinkTo K' hs) eL (unitMatrix N.idem N.δ) := by
    intro _ _ _
    exact hc _ hs ((half_lt_self hmin).trans_le (min_le_left _ _))
  have hK := h.shrinkTo hs
  obtain ⟨pt₂, c₂, w₂, hH⟩ := hK.code
  obtain ⟨α, β, pt₁, c₁, w₁, hL₁, -, -, heL⟩ := hL.read
  have hd : 0 < L.genus + (shrinkTo K' hs).genus := by
    simp only [AnalyticBorderedDiagram.genus]
    omega
  obtain ⟨n, e, a, b, edge'', circ, P'', σ, hcode, hread, hl, hr, -, hbs, hadm⟩ :=
    exists_gluedCode (α₁ := α) (β₁ := β) (fun _ => rfl) (fun _ => rfl) hL.isLoopPairAt hL₁
      (DiagonalPiece.isLoopCode (isLoopCode_exchange h₀) (up_exchangeEdge hup)) hL.nice
      hL.admissible
      (α₂ := Equiv.refl _) (β₂ := finCongr (add_comm _ _)) (fun _ => rfl) (fun _ => rfl)
      (isLoopPairAt_iff.2 hK.loops) hH hK.loopCode hK.nice
      (fun n hn _ hpos => isAdmissible_of_isNiceBordered _ hK.nice n hn hpos) hd
  exact hasChordFreeEquivalence_of_hasUnitCycleWith (α₁ := α) (β₁ := β) hi h₀ hup hδ hL₁
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) heL hXi hK.loopCode hX hH
    (α₂ := Equiv.refl _) (β₂ := finCongr (add_comm _ _)) (fun _ => rfl) (fun _ => rfl)
    (fun s => (hK.loops s).2.1) hcode hread hl hr hbs hadm hcyc (mem_univ _)
    fun i => isFreeRegular_cappedBased hL.nice hK.nice i fun _ _ => hL.exists_occupied x i

end FloerTheory.BorderedUniqueness

end
