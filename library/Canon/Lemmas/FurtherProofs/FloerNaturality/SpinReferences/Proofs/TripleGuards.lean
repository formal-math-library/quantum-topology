/-
Guards for three families of circles of which two are related.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.AddedTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.PeriodicSplitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.MultiLifts

/-!
# Guards for a triple

Of three families of circles let two be related by isotopies and handleslides.  A lift of a
combination of all cut functions is then a sum of periodic domains of two pairs, and a condition on
such sums guards the triple.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.exists_add_of_mem_cutLifts`: the splitting.
* `FurtherProofs.FloerNaturality.AreFamilies.isGuarded_of_related`: the guard.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Manifold3 FloerAnalysis.Isotopy
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {c : Fin 3 → CircleFamily E} {m : Fin E.k} {i j l : Fin 3}
  {F : Fin 3 → CutFamily E.Surface (Fin E.d)} (hk : E.k = 1) (h : AreFamilies E c) (hjl : j ≠ l)
  (hr : AreEquivalentFamilies (E.w m) (c j) (c l))
include hk h hjl hr

/-- **Related families that form an admissible diagram** have a generator. -/
theorem AreFamilies.nonempty_generator (hadm : ∀ P : E.Surface → ℤ,
    IsPeriodicDomain univ (circleSet (c j)) (circleSet (c l)) {E.w m} P →
      (∀ x ∉ ⋃ a, circleSet (c a), 0 ≤ P x) → ∀ x ∉ ⋃ a, circleSet (c a), P x = 0) :
    Nonempty (h.multi.Generator j l) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨Δ⟩ := h.multi.nonempty_multiAnalyticData
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  have hP := isAdmissible_pair (D := h.multi) hjl fun P hP => hadm P
    (range_w_eq_singleton hk E.w m ▸ hP)
  obtain ⟨θ, hθ⟩ := (isSide_pair (D := h.multi) (m := m) hr hjl hP).exists_isTopGenerator hk hjl
    (by simp) (by simp) hQ
  exact (nonempty_torsionGenerators hθ).to_subtype.map Subtype.val

variable (hij : i ≠ j) (hil : i ≠ l) (hF : ∀ a i, (F a).curve i = range (c a i))
include hij hil hF

/-- **Lifts split** along two related families. -/
theorem AreFamilies.exists_add_of_mem_cutLifts (y : h.multi.Generator j l)
    {q : (Fin 3 → Fin E.d → ℤ) × C(E.Surface, ℝ)} (hq : q ∈ cutLifts F (E.w m)) :
    ∃ P P' : E.Surface → ℤ,
      IsPeriodicDomain univ (circleSet (c i)) (circleSet (c j)) {E.w m} P ∧
      IsPeriodicDomain univ (circleSet (c j)) (circleSet (c l)) {E.w m} P' ∧
      (∀ x ∉ ⋃ a, circleSet (c a), cutValue F x q = P x + P' x) ∧
      ∃ u L, IsPeriodicLift (F i) (F j) {E.w m} (q.1 i) u L ∧
        ∀ x ∉ (F i).union ∪ (F j).union, liftValue (F i) (F j) (q.1 i) u L x = P x := by
  have hFu : ∀ a, (F a).union = circleSet (c a) := fun a => iUnion_congr (hF a)
  obtain ⟨φ, hφ, hv⟩ := h.exists_isMultiPeriodicDomain hk hFu hq
  obtain ⟨P, P', hP, hP', hadd⟩ := exists_add_of_isMultiPeriodicDomain (D := h.multi) hk hij hjl hil
    (by omega) (windingSpan_eq_of_areEquivalentFamilies hr) y hφ
  obtain ⟨v, u, L, hL, hLP⟩ := h.exists_isPeriodicLift (m := m) hk hFu hij hP
  obtain ⟨v', u', L', hL', hLP'⟩ := h.exists_isPeriodicLift (m := m) hk hFu hjl hP'
  have hsum : ∀ x ∉ ⋃ a, circleSet (c a), cutValue F x q = P x + P' x := fun x hx => by
    rw [hv, hadd x hx]
    push_cast
    rfl
  -- the coefficients
  have h0 := h.eq_zero_of_cutValue (F := F) (q := q - ((Pi.single i v + Pi.single j u, L) +
    (Pi.single j v' + Pi.single l u', L'))) hF fun x hx => by
      have hx' : ∀ a, x ∉ (F a).union := fun a ha => hx (mem_iUnion.2 ⟨a, hFu a ▸ ha⟩)
      rw [map_sub, map_add, (mem_cutLifts_of_isPeriodicLift hL).2,
        (mem_cutLifts_of_isPeriodicLift hL').2, hsum x hx, hLP x fun hm => hm.elim (hx' i) (hx' j),
        hLP' x fun hm => hm.elim (hx' j) (hx' l), sub_self]
  have hvi : q.1 i = v := by
    have := congrFun h0 i
    simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hil] at this
    exact sub_eq_zero.1 this
  have hw : range h.multi.w = {E.w m} := range_w_eq_singleton hk E.w m
  exact ⟨P, P', hw ▸ hP, hw ▸ hP', hsum, u, L, hvi ▸ hL, hvi ▸ hLP⟩

/-- **The guard of a triple** with two related families: a condition on sums of periodic domains. -/
theorem AreFamilies.isGuarded_of_related {p : (Fin 3 → Fin E.d → ℤ) →+ ℝ}
    {ψ : (Fin E.d → ℤ) →+ ℝ} (hψ : ∀ q ∈ cutLifts F (E.w m), p q.1 = ψ (q.1 i)) {R : Prop}
    (hadm : ∀ (P P' : E.Surface → ℤ) (v u : Fin E.d → ℤ) (L : C(E.Surface, ℝ)) (k : ℤ),
      IsPeriodicDomain univ (circleSet (c i)) (circleSet (c j)) {E.w m} P →
      IsPeriodicDomain univ (circleSet (c j)) (circleSet (c l)) {E.w m} P' →
      IsPeriodicLift (F i) (F j) {E.w m} v u L →
      (∀ x ∉ (F i).union ∪ (F j).union, liftValue (F i) (F j) v u L x = P x) →
      2 * (k : ℝ) = ψ v → (R ∨ k = 0) → (∀ x ∉ ⋃ a, circleSet (c a), P x + P' x ≤ k) →
      ((∀ x ∉ ⋃ a, circleSet (c a), P x + P' x = 0) → k = 0) →
        ∀ x ∉ ⋃ a, circleSet (c a), P x + P' x = 0) :
    IsGuarded F (E.w m) p R univ (⋃ a, (F a).union)ᶜ := by
  have hU : ⋃ a, (F a).union = ⋃ a, circleSet (c a) := iUnion_congr fun a => iUnion_congr (hF a)
  obtain ⟨y⟩ := h.nonempty_generator hk hjl hr fun P hP hpos x hx => by
    have := hadm 0 (-P) 0 0 0 0 SpinAdmissible.isPeriodicDomain_zero hP.neg
      ⟨fun _ => by simp, fun _ _ => by simp [liftValue]⟩ (fun _ _ => by simp [liftValue]) (by simp)
      (.inr rfl) (fun x hx => by simpa using hpos x hx) (fun _ => rfl) x hx
    simpa using this
  intro q hq _ k hk' hP hle
  obtain ⟨P, P', hP₁, hP₂, hsum, u, L, hL, hLP⟩ :=
    h.exists_add_of_mem_cutLifts hk hjl hr hij hil hF y (neg_mem hq)
  have hz : (∀ x ∉ ⋃ a, circleSet (c a), P x + P' x = 0) → (-q).1 = 0 := fun h0 =>
    h.eq_zero_of_cutValue hF fun x hx => by
      rw [hsum x hx]
      exact_mod_cast h0 x hx
  have hkψ : 2 * ((-k : ℤ) : ℝ) = ψ ((-q).1 i) := by
    rw [← hψ _ (neg_mem hq), show (-q).1 = -q.1 from rfl, map_neg, ← hk']
    push_cast
    ring
  refine neg_eq_zero.1 (hz (hadm P P' _ u L (-k) hP₁ hP₂ hL hLP hkψ (hP.imp_right fun h => by
    rw [h, neg_zero]) (fun x hx => ?_) fun h0 => ?_))
  · have h1 := hle x (by rwa [hU])
    have h2 := hsum x hx
    rw [map_neg] at h2
    have : ((P x + P' x : ℤ) : ℝ) ≤ ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · rw [hz h0] at hkψ
    simp at hkψ
    simp [hkψ]

end FurtherProofs.FloerNaturality
