/-
Composites of maps between the Lee homologies of a sequence of planar diagrams joined by a
sequence of canonical classes.
-/
import Canon.Lemmas.Combinatorics.Histories
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Lee.CanonicalGrading
import Canon.Lemmas.Lee.Pattern

/-!
# Maps of Lee homology along a sequence of diagrams

Let `P 0, …, P N` be oriented planar diagrams, and let `Φ k : Kh′(P k) → Kh′(P (k + 1))` be
linear maps such that

* `Φ k` shifts the filtration by `δ k`;
* the entries of `Φ k` in the canonical bases have an exact pattern
  (`KhovanovB.IsExactPattern`) for a relation `ρ k` between the components of `P k` and of
  `P (k + 1)`;
* the graph whose vertices are the components of all the diagrams, with an edge for every two
  related components of consecutive diagrams, is connected;
* some sequence of canonical classes, one for each diagram, is joined by nonzero entries of the
  maps.

If `P 0` and `P N` are knot diagrams, then `s_min (P 0) + ∑ δ k ≤ s_min (P N)`
(`KhovanovB.sMin_add_le_of_exactPatterns`);
when only `P 0` is a knot diagram, the last canonical class of the history still lies that high
in the filtration (`KhovanovB.leeCanonical_mem_leeFiltration_of_exactPatterns`).
This is the algebraic half of the bound of
Rasmussen's invariant by the Euler characteristic of a connected surface between two knots, and
of its invariance under concordance: the diagrams are the frames of a movie of the surface, the
maps are those of the Reidemeister moves, births, deaths and saddles between the frames, and
the canonical classes are those of the orientations of the frames.
-/

namespace KhovanovB

open Diagram FilteredComplex

variable {N : ℕ} {P : Fin (N + 1) → PD}

/-- The composite of the maps `Φ k` from the level `k` to the last level. -/
noncomputable def stepsMap
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ))
    (k : Fin (N + 1)) : LeeHomology (P k) →ₗ[ℚ] LeeHomology (P (Fin.last N)) :=
  Fin.reverseInduction (motive := fun k => LeeHomology (P k) →ₗ[ℚ] LeeHomology (P (Fin.last N)))
    LinearMap.id (fun k Ψ => Ψ ∘ₗ Φ k) k

/-- The composite of no steps is the identity. -/
theorem stepsMap_last
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ)) :
    stepsMap Φ (Fin.last N) = LinearMap.id :=
  Fin.reverseInduction_last

/-- The composite of the steps from the level `k` is the step at `k` followed by the composite
from the level `k + 1`. -/
theorem stepsMap_castSucc
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ)) (k : Fin N) :
    stepsMap Φ k.castSucc = stepsMap Φ k.succ ∘ₗ Φ k :=
  Fin.reverseInduction_castSucc k

/-- The composite of maps that shift the filtration shifts it by the sum of the shifts. -/
theorem stepsMap_mem_leeFiltration (o : ∀ k, (P k).Orientation)
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ)) (δ : Fin N → ℤ)
    (hδ : ∀ (k : Fin N) (n : ℤ) (v : LeeHomology (P k.castSucc)),
      v ∈ leeFiltration (P k.castSucc) (o k.castSucc) n →
        Φ k v ∈ leeFiltration (P k.succ) (o k.succ) (n + δ k))
    (k : Fin (N + 1)) (n : ℤ) (v : LeeHomology (P k)) (hv : v ∈ leeFiltration (P k) (o k) n) :
    stepsMap Φ k v ∈ leeFiltration (P (Fin.last N)) (o (Fin.last N))
      (n + ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.castSucc), δ j) := by
  induction k using Fin.reverseInduction generalizing n with
  | last =>
    have he : Finset.univ.filter (fun j : Fin N => Fin.last N ≤ j.castSucc) = ∅ :=
      Finset.filter_false_of_mem fun j _ => not_le.2 (Fin.castSucc_lt_last j)
    rw [stepsMap_last, he, Finset.sum_empty, add_zero]
    exact hv
  | cast k ih =>
    have he : Finset.univ.filter (fun j : Fin N => k.castSucc ≤ j.castSucc) =
        insert k (Finset.univ.filter (fun j : Fin N => k.succ ≤ j.castSucc)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    have hk : k ∉ Finset.univ.filter (fun j : Fin N => k.succ ≤ j.castSucc) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc,
        Fin.val_succ]
      omega
    rw [stepsMap_castSucc, he, Finset.sum_insert hk, ← add_assoc]
    exact ih _ _ (hδ k n v hv)

/-- **A canonical class along a sequence of steps with a history.**  Let `P 0, …, P N` be
oriented planar diagrams, the first with one component, and let
`Φ k : Kh′(P k) → Kh′(P (k + 1))` be linear maps that shift the filtration by `δ k`, with exact
patterns for relations `ρ k` of the components such that every family of functions of the
components that agrees on related components is constant.  If the entry of `Φ k` at the
canonical classes of `x k` and `x (k + 1)` is nonzero for every `k`, the canonical class of
`x N` lies in the term `s_min (P 0) + ∑ δ k` of the filtration of `Kh′(P N)`, provided that
`P N` has a component. -/
theorem leeCanonical_mem_leeFiltration_of_exactPatterns (hP : ∀ k, (P k).IsPlanar) (o : ∀ k, (P k).Orientation)
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ)) (δ : Fin N → ℤ)
    (hδ : ∀ (k : Fin N) (n : ℤ) (v : LeeHomology (P k.castSucc)),
      v ∈ leeFiltration (P k.castSucc) (o k.castSucc) n →
        Φ k v ∈ leeFiltration (P k.succ) (o k.succ) (n + δ k))
    (ρ : ∀ k : Fin N, (P k.castSucc).Component → (P k.succ).Component → Prop)
    (hM : ∀ k : Fin N, IsExactPattern (hP k.castSucc) (hP k.succ) (Φ k) (ρ k))
    (hconn : ∀ f : ∀ k, (P k).Component → ZMod 2,
      (∀ (k : Fin N) C C', ρ k C C' → f k.castSucc C = f k.succ C') →
      ∀ k C k' C', f k C = f k' C')
    (x : ∀ k, {x : EnhancedState (P k) // x.IsAlternating})
    (hx : ∀ k : Fin N, leeCoordEquiv (hP k.succ)
      (Φ k (leeCanonical (hP k.castSucc) (x k.castSucc))) (x k.succ) ≠ 0)
    (h0 : (P 0).numComponentsB = 1) [Nonempty (P (Fin.last N)).Component] :
    leeCanonical (hP (Fin.last N)) (x (Fin.last N)) ∈
      leeFiltration (P (Fin.last N)) (o (Fin.last N)) (sMin (P 0) (o 0) + ∑ k, δ k) := by
  -- every diagram has a component
  have hc0 : Fintype.card (P 0).Component = 1 := (P 0).card_component.trans h0
  have : Nonempty (P 0).Component := Fintype.card_pos_iff.1 (by omega)
  have hC : ∀ k, Nonempty (P k).Component := Histories.nonempty_of_connected ρ hconn
  -- the image of the first class of the history is a nonzero multiple of the last one
  obtain ⟨w, hw, hwe⟩ := Histories.exists_smul_eq_of_isHistoryFrom (K := ℚ)
    (A := fun k => {x : EnhancedState (P k) // x.IsAlternating})
    (R := fun k x y => leeCoordEquiv (hP k.succ) (Φ k (leeCanonical (hP k.castSucc) x)) y ≠ 0)
    (fun k x => stepsMap Φ k (leeCanonical (hP k) x))
    (fun k x y => leeCoordEquiv (hP k.succ) (Φ k (leeCanonical (hP k.castSucc) x)) y)
    (fun k x => by
      rw [stepsMap_castSucc, LinearMap.comp_apply]
      conv_lhs => rw [eq_sum_leeCanonical (hP k.succ) (Φ k (leeCanonical (hP k.castSucc) x))]
      rw [map_sum]
      exact Finset.sum_congr rfl fun y _ => map_smul _ _ _)
    (fun _ _ _ => Iff.rfl)
    (fun k₀ h₁ h₂ hh₁ hh₂ e j hj => Histories.eq_of_isHistoryFrom
      (C := fun k => (P k).Component)
      (fun k => altDiff (P k).isNumbering_edgeComponent)
      (fun k => altDiff_add (P k).isNumbering_edgeComponent)
      (fun k _ _ => eq_of_altDiff_eq_zero (P k).isNumbering_edgeComponent)
      ρ _ (fun k x y x' y' h => (hM k).2 x y x' y' h) hconn hh₁ hh₂ e hj)
    (k₀ := 0) (h := x) (fun k _ => hx k)
  rw [stepsMap_last, LinearMap.id_apply] at hwe
  -- the filtration
  have h1 := stepsMap_mem_leeFiltration o Φ δ hδ 0 (sMin (P 0) (o 0)) _
    (hasGrading_leeCanonical (o 0) (hP 0) h0 (x 0)).1
  have he : Finset.univ.filter (fun j : Fin N => (0 : Fin (N + 1)) ≤ j.castSucc) =
      Finset.univ := Finset.filter_true_of_mem fun j _ => Fin.zero_le _
  rw [he, hwe] at h1
  have h3 := Submodule.smul_mem _ w⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hw, one_smul] at h3

/-- **The least grading along a sequence of steps with a history.**  Let `P 0, …, P N` be
oriented planar diagrams, the first and the last with one component, and let
`Φ k : Kh′(P k) → Kh′(P (k + 1))` be linear maps that shift the filtration by `δ k`.  Suppose
that the entries of `Φ k` in the canonical bases have an exact pattern for a relation `ρ k`
between the components of `P k` and of `P (k + 1)`, that every family of functions of the
components that agrees on related components is constant, and that there are alternating
enhanced states `x k` of the diagrams such that the entry of `Φ k` at the canonical classes of
`x k` and `x (k + 1)` is nonzero for every `k`.  Then
`s_min (P 0) + ∑ δ k ≤ s_min (P N)`. -/
theorem sMin_add_le_of_exactPatterns (hP : ∀ k, (P k).IsPlanar) (o : ∀ k, (P k).Orientation)
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ)) (δ : Fin N → ℤ)
    (hδ : ∀ (k : Fin N) (n : ℤ) (v : LeeHomology (P k.castSucc)),
      v ∈ leeFiltration (P k.castSucc) (o k.castSucc) n →
        Φ k v ∈ leeFiltration (P k.succ) (o k.succ) (n + δ k))
    (ρ : ∀ k : Fin N, (P k.castSucc).Component → (P k.succ).Component → Prop)
    (hM : ∀ k : Fin N, IsExactPattern (hP k.castSucc) (hP k.succ) (Φ k) (ρ k))
    (hconn : ∀ f : ∀ k, (P k).Component → ZMod 2,
      (∀ (k : Fin N) C C', ρ k C C' → f k.castSucc C = f k.succ C') →
      ∀ k C k' C', f k C = f k' C')
    (x : ∀ k, {x : EnhancedState (P k) // x.IsAlternating})
    (hx : ∀ k : Fin N, leeCoordEquiv (hP k.succ)
      (Φ k (leeCanonical (hP k.castSucc) (x k.castSucc))) (x k.succ) ≠ 0)
    (h0 : (P 0).numComponentsB = 1) (hN : (P (Fin.last N)).numComponentsB = 1) :
    sMin (P 0) (o 0) + ∑ k, δ k ≤ sMin (P (Fin.last N)) (o (Fin.last N)) := by
  have : Nonempty (P (Fin.last N)).Component :=
    Fintype.card_pos_iff.1 (by rw [(P (Fin.last N)).card_component, hN]; exact one_pos)
  have h2 := leeCanonical_mem_leeFiltration_of_exactPatterns hP o Φ δ hδ ρ hM hconn x hx h0
  have h4 := hasGrading_leeCanonical (o (Fin.last N)) (hP (Fin.last N)) hN (x (Fin.last N))
  by_contra hlt
  exact h4.2 (leeFiltration_antitone (o (Fin.last N)) (by omega) h2)

end KhovanovB
