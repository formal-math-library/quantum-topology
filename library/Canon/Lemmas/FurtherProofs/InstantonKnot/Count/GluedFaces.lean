/-
Families of metrics and perturbations on finitely many sets of parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathEnds

/-!
# Gluing finitely many families

Let families of metrics and perturbations belong to finitely many open sets of parameters, and let
any two of them agree at connections where their sets meet.  On smaller closed sets they are parts
of one family.

## Main result

* `FurtherProofs.InstantonKnot.Family.exists_isIn_of_coincidesAt`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **Families on finitely many sets** of parameters are parts of one family, if they agree at
connections where two of these sets meet. -/
theorem Family.exists_isIn_of_coincidesAt {P₀ : Family F Λ} (h₀ : P₀.IsIn W Q 𝒟)
    (h𝒟 : Q.IsPathClosed 𝒟)
    (h𝒟' : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {β : Type*} [Finite β] {P : β → Family F Λ} (hP : ∀ w, (P w).IsIn W Q 𝒟) {U C : β → Set Λ}
    (hU : ∀ w, IsOpen (U w)) (hC : ∀ w, IsClosed (C w)) (hCU : ∀ w, C w ⊆ U w)
    (h : ∀ w w', ∀ l ∈ U w, l ∈ U w' → (P w).CoincidesAt l (P w') l) :
    ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧ ∀ w, ∀ l ∈ C w, R.CoincidesAt l (P w) l := by
  classical
  have := Fintype.ofFinite β
  suffices hs : ∀ (s : Finset β) (C : β → Set Λ), (∀ w, IsClosed (C w)) → (∀ w, C w ⊆ U w) →
      ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧ ∀ w ∈ s, ∀ l ∈ C w, R.CoincidesAt l (P w) l by
    obtain ⟨R, hR, h1⟩ := hs .univ C hC hCU
    exact ⟨R, hR, fun w => h1 w (Finset.mem_univ w)⟩
  clear! C
  refine fun s => Finset.induction_on s (fun C _ _ => ⟨P₀, h₀, by simp⟩) fun v s _ hs C hC hCU => ?_
  -- the family for the other sets, somewhat larger
  choose O hO hCO hOU using fun w => normal_exists_closure_subset (hC w) (hU w) (hCU w)
  obtain ⟨R, hR, hRP⟩ := hs (fun w => closure (O w)) (fun w => isClosed_closure) hOU
  obtain ⟨ψ, hψ, hψ01, hψU, hψ1⟩ := exists_cutoff (hC v) (hU v) (hCU v)
  -- where the sets meet it becomes the new one
  have hA : IsClosed (⋃ w ∈ s, C w) := isClosed_biUnion_finset fun w _ => hC w
  obtain ⟨χ, hχ, hχ01, hχU, hχ1⟩ := exists_cutoff (O := ⋃ w ∈ s, O w ∩ U v)
    (hA.inter (isClosed_tsupport ψ)) (isOpen_biUnion fun w _ => (hO w).inter (hU v)) fun l hl => by
      obtain ⟨w, hw, hl'⟩ := mem_iUnion₂.1 hl.1
      exact mem_iUnion₂.2 ⟨w, hw, hCO w hl', hψU hl.2⟩
  obtain ⟨S, hS, hSR⟩ := hR.exists_replaced (hP v) h𝒟' hχ hχ01 fun l => by
    by_cases hl : l ∈ tsupport χ
    · obtain ⟨w, hw, hl'⟩ := mem_iUnion₂.1 (hχU hl)
      refine .inr ((((hO w).inter (hU v)).eventually_mem hl').mono fun m hm => ?_)
      exact (hRP w hw m (subset_closure hm.1)).trans (h w v m (hOU w (subset_closure hm.1)) hm.2)
    · exact .inl (notMem_tsupport_iff_eventuallyEq.1 hl)
  -- the sets where the two families are glued
  have hψ' {l : Λ} (hl : l ∈ C v ∪ ⋃ w ∈ s, C w) :
      ψ =ᶠ[𝓝 l] 0 ∨ ψ =ᶠ[𝓝 l] 1 ∨ ∀ᶠ m in 𝓝 l, S.AgreesAt m (P v) m := by
    by_cases h1 : l ∈ tsupport ψ
    · refine .inr (hl.imp (hψ1 l) fun hl => (hχ1 l ⟨hl, h1⟩).mono fun m hm => (hSR m).2.2 hm)
    · exact .inl (notMem_tsupport_iff_eventuallyEq.1 h1)
  obtain ⟨φ, hφ, hφ01, hφU, hφ1⟩ := exists_cutoff (K := C v ∪ ⋃ w ∈ s, C w)
    (O := {l | ψ =ᶠ[𝓝 l] 0 ∨ ψ =ᶠ[𝓝 l] 1 ∨ ∀ᶠ m in 𝓝 l, S.AgreesAt m (P v) m}) ((hC v).union hA)
    (isOpen_setOfPred_eventually_nhds.union (isOpen_setOfPred_eventually_nhds.union
      isOpen_setOfPred_eventually_nhds)) fun l => hψ'
  obtain ⟨S', hS', h1⟩ := exists_glued hψ hψ01 hφ hS (hP v) h𝒟 hφ01 fun l hl => hφU hl
  refine ⟨S', hS', fun w hw l hl => ?_⟩
  have h2 (hl : l ∈ C v ∪ ⋃ w ∈ s, C w) : φ l = 1 := (hφ1 l hl).eq_of_nhds
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact ((h1 l (h2 (.inl hl))).2 (.inl (hψ1 l hl).eq_of_nhds)).coincidesAt
  · have hl' := mem_biUnion (show w ∈ (s : Set β) from hw) hl
    refine ((h1 l (h2 (.inr hl'))).1 ?_).coincidesAt.trans ((hSR l).1.trans (hRP w hw l
      (subset_closure (hCO w hl))))
    by_cases h3 : l ∈ tsupport ψ
    · exact .inr ((hSR l).2.2 (hχ1 l ⟨hl', h3⟩).eq_of_nhds)
    · exact .inl (image_eq_zero_of_notMem_tsupport h3)

end FurtherProofs.InstantonKnot
