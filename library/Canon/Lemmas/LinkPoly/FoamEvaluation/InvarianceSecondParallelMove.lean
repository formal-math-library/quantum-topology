/-
The invariance under a parallel second move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelSmoothing
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube
import Canon.Lemmas.LinkPoly.FoamEvaluation.SmoothFamily

/-!
# Invariance under the parallel second move

With the two crossings of a bigon local, the family of local complexes contracts to the choice that
smooths both, and that part is the family of the diagram without the bigon: both have the same
parts of the differential, and the powers of `q` agree as the crossings have opposite signs.

* `GlFoam.StateFamily.only_ofMatrix`: one local state of a family given by components.
* `GlFoam.DrawnDiagram.SmoothMatch.IsSplit.equivalent_only`: the family of the smoothed diagram.
* `GlFoam.DrawnDiagram.SecondParallelMatch.gradedHomotopyEquivalent`: the equivalence.
* `GlFoam.gradedHomotopyEquivalent_of_secondParallel`: the move read on codes.
-/

open Diagram

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- One local state of a family given by components is given by the components at that state. -/
theorem StateFamily.only_ofMatrix {k R : Type} [CommRing k] [CommRing R] {O Λ : Type} [Fintype Λ]
    [DecidableEq Λ] {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)]
    [∀ o l, Module k (M o l)] {deg : Λ → ℤ} {part : ∀ o l, ℤ → Submodule k (M o l)} {s : O → ℤ}
    {T : ∀ x y : O × Λ, M x.1 x.2 →ₗ[R] M y.1 y.2} (b : Λ) (hT : ∀ o, T (o, b) (o, b) = 0) :
    (StateFamily.ofMatrix deg part s T).only b =
      StateFamily.ofMatrix (fun _ : Unit => deg b) (fun o _ => part o b) s
        (fun x y => T (x.1, b) (y.1, b)) := by
  simp only [StateFamily.only, StateFamily.ofMatrix, StateFamily.mk.injEq, true_and]
  refine ⟨funext fun o => funext fun o' => LinearMap.ext fun v => funext fun u => ?_,
    funext fun o => LinearMap.ext fun v => funext fun u => ?_⟩
  · simp
  · simp [hT]

/-- One local state is equivalent to a family given by components on one local state, by
isomorphisms that carry the one to the other. -/
theorem StateFamily.equivalent_only_ofMatrix {k R : Type} [CommRing k] [CommRing R]
    {O Λ Λ' : Type} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ] [DecidableEq Λ'] [Subsingleton Λ']
    {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)]
    [∀ o l, Module k (M o l)] {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)]
    [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)] {deg : Λ → ℤ}
    {part : ∀ o l, ℤ → Submodule k (M o l)} {deg' : Λ' → ℤ}
    {part' : ∀ o l, ℤ → Submodule k (M' o l)} {s : O → ℤ}
    {T : ∀ x y : O × Λ, M x.1 x.2 →ₗ[R] M y.1 y.2}
    {T' : ∀ x y : O × Λ', M' x.1 x.2 →ₗ[R] M' y.1 y.2} (b : Λ) (u : Λ')
    (hT : ∀ o, T (o, b) (o, b) = 0) (φ : ∀ o, M' o u ≃ₗ[R] M o b)
    (hdeg : deg b = deg' u)
    (hpart : ∀ o j x, φ o x ∈ part o b j ↔ x ∈ part' o u j)
    (hcomm : ∀ o o' x, T (o, b) (o', b) (φ o x) = φ o' (T' (o, u) (o', u) x)) :
    StateFamily.Equivalent (StateFamily.ofMatrix deg' part' s T')
      ((StateFamily.ofMatrix deg part s T).only b) := by
  rw [StateFamily.only_ofMatrix b hT]
  exact StateFamily.equivalent_ofMatrix
    (⟨fun _ => u, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩ : Unit ≃ Λ')
    (fun o _ => φ o) (fun _ => hdeg.symm) (fun o _ j x => hpart o j x)
    fun o o' _ _ x => hcomm o o' x

namespace DrawnDiagram

/-- If all the local crossings are smoothed, the smoothed diagram has the family of that one local
choice. -/
theorem SmoothMatch.IsSplit.equivalent_only {D E : DrawnDiagram} {S : Set (Fin E.numCrossings)}
    {m : SmoothMatch D E S} {p q : ℕ} {eD : Fin p ⊕ Fin 0 ≃ Fin D.numCrossings}
    {e : Fin p ⊕ Fin q ≃ Fin E.numCrossings} {j : Fin 0 → Fin q} (h : m.IsSplit eD e j)
    (hD : ∀ x, D.colour x = 1) (hE : ∀ x, E.colour x = 1) (N : ℕ)
    (hshift : E.smoothedShift S N = 0) :
    StateFamily.Equivalent (localFamily hD eD N ℤ)
      ((localFamily hE e N ℤ).only (Function.extend j (Fin.elim0 : Fin 0 → Fin 2) 0)) := by
  classical
  obtain ⟨φ, hpart, -, hcomm⟩ := m.exists_familyIso h hD hE N
  have hdeg := h.deg_extend hD hE N ℤ Fin.elim0
  unfold localFamily at hdeg ⊢
  refine StateFamily.equivalent_only_ofMatrix
    (M := fun o l => StateSpace N ℤ (E.resolution (splitState hE e (o, l))))
    (M' := fun o l => StateSpace N ℤ (D.resolution (splitState hD eD (o, l))))
    _ Fin.elim0 (fun o => ?_) (fun o => φ o Fin.elim0) hdeg
    (fun o i x => ?_) (fun o o' x => hcomm o o' Fin.elim0 Fin.elim0 x)
  · exact splitTransition_eq_zero hE e fun c hc => (splitState_step hE e hc).2 rfl
  · rw [h.stateShift_eq hD hE, hshift, add_zero]
    exact hpart o Fin.elim0 _ x

/-- **Invariance under the parallel second move.**  Two uncoloured diagrams that differ by a
parallel bigon have complexes that are homotopy equivalent keeping the degrees. -/
theorem SecondParallelMatch.gradedHomotopyEquivalent {D D' : DrawnDiagram}
    (m : SecondParallelMatch D D') (hD : ∀ x, D.colour x = 1) (hD' : ∀ x, D'.colour x = 1)
    (N : ℕ) : GradedHomotopyEquivalent N ℤ D D' := by
  classical
  have hne : m.first ≠ m.last := m.bigon.ne
  have hout : ∀ c, m.crossing c ≠ m.first ∧ m.crossing c ≠ m.last := fun c =>
    (m.exists_crossing_iff _).1 ⟨c, rfl⟩
  let g : Fin D'.numCrossings ⊕ Fin 2 → Fin D.numCrossings :=
    Sum.elim m.crossing ![m.first, m.last]
  have hg : Function.Bijective g := by
    refine ⟨?_, fun d => ?_⟩
    · rintro (c | i) (c' | i') h
      · exact congrArg Sum.inl (m.crossing_injective h)
      · fin_cases i'
        exacts [absurd h (hout c).1, absurd h (hout c).2]
      · fin_cases i
        exacts [absurd h.symm (hout c').1, absurd h.symm (hout c').2]
      · fin_cases i <;> fin_cases i' <;> first
          | rfl
          | exact absurd h hne
          | exact absurd h.symm hne
    · by_cases h₁ : d = m.first
      · exact ⟨.inr 0, h₁.symm⟩
      by_cases h₂ : d = m.last
      · exact ⟨.inr 1, h₂.symm⟩
      obtain ⟨c, hc⟩ := (m.exists_crossing_iff d).2 ⟨h₁, h₂⟩
      exact ⟨.inl c, hc⟩
  let e := Equiv.ofBijective g hg
  let eD : Fin D'.numCrossings ⊕ Fin 0 ≃ Fin D'.numCrossings := Equiv.sumEmpty _ _
  have hs : m.smoothMatch.IsSplit eD e (Fin.elim0 : Fin 0 → Fin 2) :=
    ⟨fun _ => rfl, fun b => Fin.elim0 b, fun b => Fin.elim0 b⟩
  obtain ⟨heq, -⟩ := m.bigon.equivalent_only hD N e rfl rfl
  have hshift : D.smoothedShift {m.first, m.last} N = 0 := by
    by_cases hp : D.IsPositive m.first
    · exact smoothedShift_pair hD hp (fun h => m.bigon.positive_iff.1 h hp) N
    · rw [Set.pair_comm]
      exact smoothedShift_pair hD (m.bigon.positive_iff.2 hp) hp N
  have hzero : (fun _ : Fin 2 => (0 : Fin 2)) =
      Function.extend (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) 0 :=
    funext fun a => (Function.extend_apply' (f := (Fin.elim0 : Fin 0 → Fin 2)) Fin.elim0 0 a
      fun ⟨b, _⟩ => Fin.elim0 b).symm
  rw [hzero] at heq
  exact gradedHomotopyEquivalent_of_localFamily hD e hD' eD
    (fun c => (m.positive_iff c).symm)
    (heq.trans (hs.equivalent_only hD' hD N hshift).symm)

end DrawnDiagram

/-- Diagrams whose codes differ by a parallel second move are homotopy equivalent keeping the
degrees. -/
theorem gradedHomotopyEquivalent_of_secondParallel (N : ℕ) {D D' : DrawnDiagram} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} {firstPositive : Bool}
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
    (hP' : D'.IsCodedBy P' o')
    (hm : PD.IsOrientedMove (.inr (.inl (true, firstPositive))) ⟨P, o⟩ ⟨P', o'⟩)
    (hl : PD.LoopsAmong ⟨P', o'⟩ ⟨P, o⟩) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  rcases DrawnDiagram.exists_secondParallelMatch_of_move hP hP' (.inl ⟨hm, hl⟩) with ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩
  · exact m.gradedHomotopyEquivalent hD hD' N
  · exact (m.gradedHomotopyEquivalent hD' hD N).symm

end GlFoam
