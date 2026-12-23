/-
The numbers of solutions on disjoint unions of bordisms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Seen

/-!
# Disjoint unions of bordisms

The values of the numbers of solutions on homogeneous cycles and cocycles do not depend on the order
of the ends, on their numbering and on the bordism in its class, up to factors which are not zero.
If a bordism has two open parts which cover it and are disjoint, then its values are products.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.exists_evaluation_eq`: isomorphic bordisms.
* `FurtherProofs.Orbifold.Bordism.IsCount.exists_evaluation_reindex`: other numberings.
* `FurtherProofs.Orbifold.Bordism.exists_isPart_isPart`: **disjoint unions**.
-/

open scoped Manifold ContDiff Quaternion
open Function Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open InstantonKnot (evaluation evaluation_degree evaluation_mul_evaluation evaluation_reindex)

section Values

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X X' : Bordism N N'} {r s : ι → ℕ} {r' s' : κ → ℕ} {c c' : Entries N N'}

/-- Isomorphic bordisms have the same values on cycles, up to factors. -/
theorem IsIsomorphism.exists_evaluation_eq {j U} (h : X.IsIsomorphism X' j U)
    (hc : IsCount X r r' c) (hc' : IsCount X' s s' c') :
    ∃ z : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, z p q ≠ 0) ∧
      ∀ {p q} {a : ∀ i, (N i).Generator → ℂ} {φ : ∀ k, (N' k).Generator → ℂ},
        (∀ i, (N i).IsCycle (p i) (a i)) → (∀ k, (N' k).IsCocycle (q k) (φ k)) →
          evaluation c'.complex a φ = z p q * evaluation c.complex a φ := by
  obtain ⟨σ, hσ⟩ := hc.exists_order hc'.1 hc'.2.1
  obtain ⟨e, he⟩ := (h.isHomotopic hσ hc').exists_evaluation_eq
  refine ⟨fun p q => (e : ℤ) * (σ p q : ℤ), fun p q => by simp, fun ha hφ => ?_⟩
  rw [he _ _ (fun i => (ha i).vecMul_eq_zero) fun k => (hφ k).vecMul_eq_zero, mul_assoc]
  exact congrArg _ ((congrArg (fun c => evaluation c _ _) (funext fun x => funext fun y =>
    Int.cast_mul _ _)).trans (evaluation_degree (fun p q => ((σ p q : ℤ) : ℂ)) c.complex
      (fun i => (ha i).isInDegree) fun k => (hφ k).isInDegree))

/-- The ends may be numbered in another way. -/
theorem IsCount.exists_evaluation_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι']
    [DecidableEq κ'] {e : ι' ≃ ι} {e' : κ' ≃ κ} {s : ι' → ℕ} {s' : κ' → ℕ}
    {d : Entries (fun i => N (e i)) fun k => N' (e' k)} (hc : IsCount X r r' c)
    (hd : IsCount (X.reindex e e') s s' d) :
    ∃ z : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, z p q ≠ 0) ∧
      ∀ {p q} {a : ∀ i, (N i).Generator → ℂ} {φ : ∀ k, (N' k).Generator → ℂ},
        (∀ i, (N i).IsCycle (p i) (a i)) → (∀ k, (N' k).IsCocycle (q k) (φ k)) →
          evaluation c.complex a φ =
            z p q * evaluation d.complex (fun i => a (e i)) fun k => φ (e' k) := by
  have h0 : IsCount (X.reindex e e') ((s ∘ e.symm) ∘ e) ((s' ∘ e'.symm) ∘ e') d := by
    rw [comp_assoc, comp_assoc, Equiv.symm_comp_self, Equiv.symm_comp_self, comp_id, comp_id]
    exact hd
  obtain ⟨z, hz, h2⟩ := X.isIsomorphism_refl.exists_evaluation_eq h0.of_reindex hc
  exact ⟨z, hz, fun {p q a φ} ha hφ => (h2 ha hφ).trans (congrArg _
    (evaluation_reindex (S := fun i => (N i).Generator) (S' := fun k => (N' k).Generator) e e'
      d.complex a φ))⟩

end Values

section Union

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁]
  [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] {N : ι₁ ⊕ ι₂ → FloerSlice}
  {N' : κ₁ ⊕ κ₂ → FloerSlice}

/-- **Disjoint unions.**  Two open parts of a bordism which cover it and are disjoint are bordisms.
Up to factors, the values of the numbers of solutions are the products of those for the parts. -/
theorem exists_isPart_isPart (Q : Bordism N N') {U V : Set Q.Space} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hUV : U ∪ V = univ) (hU' : U.Nonempty) (hV' : V.Nonempty)
    (h₁ : ∀ i, (Q.incoming (.inl i)).target ⊆ U) (h₂ : ∀ i, (Q.incoming (.inr i)).target ⊆ V)
    (h₁' : ∀ k, (Q.outgoing (.inl k)).target ⊆ U) (h₂' : ∀ k, (Q.outgoing (.inr k)).target ⊆ V) :
    ∃ (L : Bordism (fun i => N (.inl i)) fun k => N' (.inl k))
      (R : Bordism (fun i => N (.inr i)) fun k => N' (.inr k)) (a : _) (b : _) (S : _) (S' : _),
      L.IsPart Q.bundle U (fun i => Q.incoming (.inl i)) (fun k => Q.outgoing (.inl k))
        (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a S ∧
      R.IsPart Q.bundle V (fun i => Q.incoming (.inr i)) (fun k => Q.outgoing (.inr k))
        (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) b S' ∧
      ∀ {r r' c} {s s' l} {t t' m}, IsCount Q r r' c → IsCount L s s' l → IsCount R t t' m →
        ∃ z : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℂ, (∀ p q, z p q ≠ 0) ∧
          ∀ {p q} {a : ∀ i, (N i).Generator → ℂ} {φ : ∀ k, (N' k).Generator → ℂ},
            (∀ i, (N i).IsCycle (p i) (a i)) → (∀ k, (N' k).IsCocycle (q k) (φ k)) →
              evaluation c.complex a φ = z p q *
                (evaluation l.complex (fun i => a (.inl i)) (fun k => φ (.inl k)) *
                  evaluation m.complex (fun i => a (.inr i)) fun k => φ (.inr k)) := by
  obtain ⟨N₁, N₂, rfl⟩ : ∃ N₁ N₂, N = Sum.elim N₁ N₂ := ⟨_, _, (Sum.elim_comp_inl_inr N).symm⟩
  obtain ⟨N₁', N₂', rfl⟩ : ∃ N₁' N₂', N' = Sum.elim N₁' N₂' :=
    ⟨_, _, (Sum.elim_comp_inl_inr N').symm⟩
  have hQ : IsMarkedCut (K := noSlice) Q.bundle Q.incoming Q.outgoing (fun _ _ => .refl ℝ ℍ[ℝ])
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun k => k.elim) (fun k => k.elim) U V := {
    hasIndexStep := Q.hasIndexStep
    source_incoming := Q.source_incoming
    source_outgoing := Q.source_outgoing
    isMark_incoming := fun i => ⟨(Q.agreesAlong_incoming i).isPositive, fun _ _ _ => rfl,
      (Q.agreesAlong_incoming i).isCovered⟩
    isMark_outgoing := fun k => ⟨(Q.agreesAlong_outgoing k).isPositive, fun _ _ _ => rfl,
      (Q.agreesAlong_outgoing k).isCovered⟩
    isClosed_incoming := Q.isClosed_incoming
    isClosed_outgoing := Q.isClosed_outgoing
    disjoint := Q.disjoint
    isCompact := Q.isCompact
    exists_mem_target := Q.exists_mem_target
    isCut := ⟨hU, hV, hd, by simp [hUV], fun k => k.elim, fun k => k.elim, fun k => k.elim,
      fun k => k.elim, fun k => k.elim, fun k => k.elim⟩
    nonempty_left := hU'
    nonempty_right := hV'
    isMark := fun k => k.elim
    disjoint_neck := by
      rintro (j | j) (j' | j') hne
      · exact j.elim
      · exact j.elim
      · exact j'.elim
      · exact Q.disjoint (Sum.inr_injective.ne_iff.1 hne)
    incoming_inl := h₁
    incoming_inr := h₂
    outgoing_inl := h₁'
    outgoing_inr := h₂' }
  obtain ⟨X, L, R, _, _, _, _, a, a₁, a₂, S, S₁, S₂, hX, h3, h4, h5⟩ := hQ.exists_isComposite
  have h0 := MetricBundle.AgreesAlong.refl Q.bundle.toMetricBundle
  obtain ⟨S', hS⟩ := h3.isIsomorphism (X' := Q) ⟨rfl, rfl, h0.isPositive, fun _ _ _ => rfl,
    h0.isCovered, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have : Nonempty L.Space := ⟨a₁.symm hU'.some⟩
  have : Nonempty R.Space := ⟨a₂.symm hV'.some⟩
  refine ⟨L.reindex (Equiv.sumEmpty ι₁ Empty).symm (Equiv.sumEmpty κ₁ Empty).symm,
    R.reindex (Equiv.sumEmpty ι₂ Empty).symm (Equiv.sumEmpty κ₂ Empty).symm, a₁, a₂, S₁, S₂,
    h4.reindex _ _, h5.reindex _ _, fun {r r' c s s' l t t' m} hc hl hm => ?_⟩
  have hl' : IsCount L (Sum.elim s isEmptyElim) (Sum.elim s' isEmptyElim) fun x y =>
      l (fun i => x (.inl i)) fun k => y (.inl k) := IsCount.of_reindex
    (e := (Equiv.sumEmpty ι₁ Empty).symm) (e' := (Equiv.sumEmpty κ₁ Empty).symm) hl
  have hm' : IsCount R (Sum.elim t isEmptyElim) (Sum.elim t' isEmptyElim) fun x y =>
      m (fun i => x (.inl i)) fun k => y (.inl k) := IsCount.of_reindex
    (e := (Equiv.sumEmpty ι₂ Empty).symm) (e' := (Equiv.sumEmpty κ₂ Empty).symm) hm
  obtain ⟨n, σ, hn, -, h6⟩ := hX.exists_isCount hc.1 hc.2.1 (fun _ j => j.elim) (fun _ j => j.elim)
    (fun j => j.elim) hl' hm'
  obtain ⟨z, hz, h7⟩ := hS.exists_evaluation_eq h6 hc
  refine ⟨fun p q => z p q * (n * (σ p q : ℤ)), fun p q => by simp [hz, hn],
    fun {p q α φ} hα hφ => ?_⟩
  have h8 := evaluation_mul_evaluation (Q := fun i => (Sum.elim N₁ N₂ i).Generator)
    (R := fun k => (Sum.elim N₁' N₂' k).Generator) l.complex m.complex α φ
  have h9 := evaluation_degree (fun p q => (n * (σ p q : ℤ) : ℂ))
    (fun (x : ∀ i, (Sum.elim N₁ N₂ i).Generator) (y : ∀ k, (Sum.elim N₁' N₂' k).Generator) =>
      l.complex (fun i => x (.inl i)) (fun k => y (.inl k)) *
        m.complex (fun i => x (.inr i)) fun k => y (.inr k))
    (fun i => (hα i).isInDegree) fun k => (hφ k).isInDegree
  rw [h7 hα hφ, mul_assoc, ← h8, ← h9]
  refine congrArg (fun c => z p q * evaluation c α φ) (funext fun x => funext fun y => ?_)
  rw [Entries.complex, Fintype.sum_unique]
  simp only [Int.cast_mul, Int.cast_natCast]
  rfl

end Union

end FurtherProofs.Orbifold.Bordism
