/-
Compactness: clusters have subsequences that converge to buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FirstDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TrivialCluster

/-!
# Compactness

A cluster with at most one small end of negative action has a subsequence that converges to a
building: the first disc leaves clusters without such an end, or whose large ends have smaller
actions, and there are finitely many actions.

## Main results

* `KnotContact.Compactness.IsCluster.exists_isBuilding`: compactness for positive actions.
* `KnotContact.Compactness.IsCluster.exists_isBuilding_of_isSided`: compactness with one small end
  of negative action between disjoint edges.
-/

open Set Filter Topology MeasureTheory Metric Bornology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι}

/-- Compactness for clusters with one small end of negative action, if it is known without one. -/
private theorem exists_isBuilding_aux (h : IsSetting 𝒯 L R V) {P : Prop}
    (hP : P → ∀ {κ : Type} [Finite κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι}
      {p r : ℕ → κ → ℝ} {e : κ → ι}, IsCluster 𝒯 L R V T u x ρ c p r e → IsSided V u x ρ p r e →
        (∀ i, 0 ≤ V.action (e i)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBuilding 𝒯 L R V
          (fun n => T (φ n)) (fun n => u (φ n)) (fun n => x (φ n)) (fun n => ρ (φ n)) c
          (fun n => p (φ n)) (fun n => r (φ n)) e) [Finite κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (hs : IsSided V u x ρ p r e)
    (hneg : ∀ i, V.action (e i) < 0 → P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n))
      (fun n => x (φ n)) (fun n => ρ (φ n)) c (fun n => p (φ n)) (fun n => r (φ n)) e := by
  have := h.finite
  have hwf : WellFounded (V.action ⁻¹'o (· < ·)) := Finite.wellFounded_of_trans_of_irrefl _
  induction c using hwf.induction generalizing κ T u x ρ p r e with
  | _ c ih =>
  by_cases hi : ∃ i, (∀ j, V.action (e j) < 0 → j = i) ∧ V.action (e i) = V.action c
  · obtain ⟨i, h1, h2⟩ := hi
    exact ⟨id, strictMono_id, hc.isBuilding_of_action_eq h h1 h2⟩
  push Not at hi
  obtain ⟨φ, hφ, y, σ, s, t, T', hT', Z, e', w, f, hl, hf, hclu⟩ := hc.exists_isDiscLimit h hs hi
  let B (a : ℝ) (ψ : ℕ → ℕ) : Prop := IsBuilding 𝒯 L R V (κ := {i // f i = a})
    (fun n => (T (φ (ψ n))).scale (s (ψ n))⁻¹)
    (fun n z => scaleFibre (s (ψ n)) (u (φ (ψ n)) (y (ψ n) + σ (ψ n) * z))) (fun _ => a)
    (fun n => t (ψ n)) (e' a) (fun n i => (p (φ (ψ n)) i - y (ψ n)) / σ (ψ n))
    (fun n i => r (φ (ψ n)) i / σ (ψ n)) (fun i => e i)
  have hB : ∀ a ∈ Z, ∀ ψ, StrictMono ψ → ∃ ψ', StrictMono ψ' ∧ B a (ψ ∘ ψ') := fun a ha ψ hψ => by
    obtain ⟨-, hac, ha', hs'⟩ := hclu a ha
    by_cases hall : ∀ j, V.action (e j) < 0 → f j = a
    · exact ih (e' a) (hac hall) (ha'.comp hψ) (hs'.comp hψ) fun i => hneg i
    · push Not at hall
      obtain ⟨j, hj, hja⟩ := hall
      exact hP (hneg j hj) (ha'.comp hψ) (hs'.comp hψ) fun i => not_lt.1 fun hi' =>
        hja (hs.subsingleton hj hi' ▸ i.2)
  have key : ∀ W ⊆ Z, ∃ ψ, StrictMono ψ ∧ ∀ a ∈ W, B a ψ := fun W => by
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨id, strictMono_id, by simp⟩
    | insert a W _ hW =>
      intro hWZ
      obtain ⟨ha, hWZ⟩ := Finset.insert_subset_iff.1 hWZ
      obtain ⟨ψ, hψ, hb⟩ := hW hWZ
      obtain ⟨ψ', hψ', hb'⟩ := hB a ha ψ hψ
      exact ⟨ψ ∘ ψ', hψ.comp hψ', fun b hbW => (Finset.mem_insert.1 hbW).elim
        (fun h1 => h1 ▸ hb') fun h1 => (hb b h1).comp hψ'⟩
  obtain ⟨ψ, hψ, hb⟩ := key Z subset_rfl
  refine ⟨φ ∘ ψ, hφ.comp hψ, .disc (hc.comp (hφ.comp hψ)) hT' (hl.comp hψ) f hf (fun a ha => ?_) hb⟩
  by_cases h0 : ∃ i, f i = a ∧ V.action (e i) < 0
  · exact .inr h0
  · exact .inl ((hclu a ha).1 fun j hj hja => h0 ⟨j, hja, hj⟩)

/-- **Compactness with one small end of negative action.**  If the edges right and left of it lie in
disjoint parts of the boundary, a subsequence converges to a building. -/
theorem IsCluster.exists_isBuilding_of_isSided (h : IsSetting 𝒯 L R V) [Finite κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (hs : IsSided V u x ρ p r e) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n))
      (fun n => x (φ n)) (fun n => ρ (φ n)) c (fun n => p (φ n)) (fun n => r (φ n)) e :=
  exists_isBuilding_aux h (P := True) (fun _ _ _ _ _ _ _ _ _ _ _ hc hs hpos =>
    exists_isBuilding_aux h (P := False) False.elim hc hs fun i hi => (hpos i).not_gt hi) hc hs
      fun _ _ => trivial

/-- **Compactness.**  A cluster with positive actions has a subsequence that converges to a
building. -/
theorem IsCluster.exists_isBuilding (h : IsSetting 𝒯 L R V) [Finite κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (_ : 0 < V.action c)
    (hpos : ∀ i, 0 < V.action (e i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n))
      (fun n => x (φ n)) (fun n => ρ (φ n)) c (fun n => p (φ n)) (fun n => r (φ n)) e :=
  hc.exists_isBuilding_of_isSided h
    ⟨fun i hi => ((hpos i).not_gt hi).elim, fun i hi => ((hpos i).not_gt hi).elim⟩

end KnotContact.Compactness
