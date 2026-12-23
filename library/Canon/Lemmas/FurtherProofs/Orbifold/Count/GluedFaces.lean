/-
Families of metrics and perturbations over an orbifold on finitely many sets of parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds

/-!
# Gluing finitely many families over orbifolds

Let families of metrics and perturbations belong to finitely many open sets of parameters, and let
any two of them agree at connections where their sets meet.  On smaller closed sets they are parts
of one family.

## Main results

* `FurtherProofs.Orbifold.Family.exists_glued_of_eq_one`: two families are parts of one where a
  function of the parameters is one.
* `FurtherProofs.Orbifold.Family.exists_isIn_of_coincidesAt`: finitely many families.
-/

open scoped ContDiff Topology
open Set
open Real (smoothTransition)
open FurtherProofs.InstantonKnot (exists_cutoff)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Two families are parts of one** where the function `φ` is one.  Where `φ` is not zero they
agree, or one of them has all weight; elsewhere the perturbations are switched off and the metrics
move to the given one. -/
theorem exists_glued_of_eq_one {P P' : Family F Λ} (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟)
    (h𝒟 : Q.IsPathClosed 𝒟) {ψ φ : Λ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hP : ∀ l, φ l = 0 ∨ ψ l = 0 ∨ ψ l = 1 ∨ P.AgreesAt l P' l) : ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
      (∀ r, P.IsCylindricalAfter W r → P'.IsCylindricalAfter W r → R.IsCylindricalAfter W r) ∧
      ∀ l, φ l = 1 → (ψ l = 0 ∨ P.AgreesAt l P' l → R.AgreesAt l P l) ∧
        (ψ l = 1 ∨ P.AgreesAt l P' l → R.AgreesAt l P' l) := by
  have hT (a : ℝ) : ContDiff ℝ ∞ fun l => smoothTransition (3 * φ l - a) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul hφ).sub contDiff_const)
  have key {P : Family F Λ} (h : P.IsIn W Q 𝒟) := h.exists_shrunk h𝒟 (hT 1)
    (fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩) (hT 2)
    (fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩) fun l =>
      (le_total (2 / 3) (φ l)).imp (fun h => smoothTransition.one_of_one_le (by linarith))
        fun h => smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨S, hS, -, hSr, hS0⟩ := key h
  obtain ⟨S', hS', -, hSr', hS0'⟩ := key h'
  have h1 {l} (hl : φ l = 0 ∨ P.AgreesAt l P' l) : S.AgreesAt l S' l := by
    refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), funext₂ fun A x => ?_⟩
    · rw [(hS0 l).1, (hS0' l).1]
      rcases hl with hl | hl
      · simp [hl, smoothTransition.zero_of_nonpos]
      · rw [hl.1]
    · rw [(hS0 l).2, (hS0' l).2]
      rcases hl with hl | hl
      · simp [hl, smoothTransition.zero_of_nonpos]
      · rw [hl.2]
  obtain ⟨R, hR, -, hr, hR'⟩ := exists_glued hS hS' hψ fun l => by
    rcases hP l with hl | hl | hl | hl
    exacts [.inr (.inr (h1 (.inl hl))), .inl hl, .inr (.inl hl), .inr (.inr (h1 (.inr hl)))]
  refine ⟨R, hR, fun r h2 h3 => hr r (hSr r h2) (hSr' r h3), fun l hl => ?_⟩
  have h2 {a : ℝ} (ha : a ≤ 2) : smoothTransition (3 * φ l - a) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun h3 => ((hR' l).1 (h3.imp_right fun h3 => h1 (.inr h3))).trans ?_,
    fun h3 => ((hR' l).2 (h3.imp_right fun h3 => h1 (.inr h3))).trans ?_⟩
  · exact ⟨MetricFrame.Stretch.ext (funext fun x => by simp [(hS0 l).1, h2 one_le_two]),
      funext₂ fun A x => by simp [(hS0 l).2, h2 le_rfl]⟩
  · exact ⟨MetricFrame.Stretch.ext (funext fun x => by simp [(hS0' l).1, h2 one_le_two]),
      funext₂ fun A x => by simp [(hS0' l).2, h2 le_rfl]⟩

/-- **Families on finitely many sets** of parameters are parts of one family, if they agree at
connections where two of these sets meet. -/
theorem exists_isIn_of_coincidesAt [FiniteDimensional ℝ Λ] {P₀ : Family F Λ} (h₀ : P₀.IsIn W Q 𝒟)
    (h𝒟 : Q.IsPathClosed 𝒟)
    (h𝒟' : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {β : Type*} [Finite β] {P : β → Family F Λ} (hP : ∀ w, (P w).IsIn W Q 𝒟) {U C : β → Set Λ}
    (hU : ∀ w, IsOpen (U w)) (hC : ∀ w, IsClosed (C w)) (hCU : ∀ w, C w ⊆ U w)
    (h : ∀ w w', ∀ l ∈ U w, l ∈ U w' → (P w).CoincidesAt l (P w') l) :
    ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
      (∀ r, P₀.IsCylindricalAfter W r → (∀ w, (P w).IsCylindricalAfter W r) →
        R.IsCylindricalAfter W r) ∧ ∀ w, ∀ l ∈ C w, R.CoincidesAt l (P w) l := by
  classical
  have := Fintype.ofFinite β
  suffices hs : ∀ (s : Finset β) (C : β → Set Λ), (∀ w, IsClosed (C w)) → (∀ w, C w ⊆ U w) →
      ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
        (∀ r, P₀.IsCylindricalAfter W r → (∀ w, (P w).IsCylindricalAfter W r) →
          R.IsCylindricalAfter W r) ∧ ∀ w ∈ s, ∀ l ∈ C w, R.CoincidesAt l (P w) l by
    obtain ⟨R, hR, hr, h1⟩ := hs .univ C hC hCU
    exact ⟨R, hR, hr, fun w => h1 w (Finset.mem_univ w)⟩
  clear! C
  refine fun s => Finset.induction_on s (fun C _ _ => ⟨P₀, h₀, fun _ h _ => h, by simp⟩)
    fun v s _ hs C hC hCU => ?_
  -- the family for the other sets, somewhat larger
  choose O hO hCO hOU using fun w => normal_exists_closure_subset (hC w) (hU w) (hCU w)
  obtain ⟨R, hR, hRr, hRP⟩ := hs (fun w => closure (O w)) (fun w => isClosed_closure) hOU
  obtain ⟨ψ, hψ, -, hψU, hψ1⟩ := exists_cutoff (hC v) (hU v) (hCU v)
  -- where the sets meet it becomes the new one
  have hA : IsClosed (⋃ w ∈ s, C w) := isClosed_biUnion_finset fun w _ => hC w
  obtain ⟨χ, hχ, -, hχU, hχ1⟩ := exists_cutoff (O := ⋃ w ∈ s, O w ∩ U v)
    (hA.inter (isClosed_tsupport ψ)) (isOpen_biUnion fun w _ => (hO w).inter (hU v)) fun l hl => by
      obtain ⟨w, hw, hl'⟩ := mem_iUnion₂.1 hl.1
      exact mem_iUnion₂.2 ⟨w, hw, hCO w hl', hψU hl.2⟩
  obtain ⟨S, hS, hSr, hSR⟩ := hR.exists_replaced (hP v) h𝒟' hχ fun l => by
    by_cases hl : l ∈ tsupport χ
    · obtain ⟨w, hw, hl'⟩ := mem_iUnion₂.1 (hχU hl)
      exact .inr ((hRP w hw l (subset_closure hl'.1)).trans
        (h w v l (hOU w (subset_closure hl'.1)) hl'.2))
    · exact .inl (image_eq_zero_of_notMem_tsupport hl)
  -- the sets where the two families are glued
  have hψ' {l : Λ} (hl : l ∈ C v ∪ ⋃ w ∈ s, C w) :
      ψ =ᶠ[𝓝 l] 0 ∨ ψ =ᶠ[𝓝 l] 1 ∨ ∀ᶠ m in 𝓝 l, S.AgreesAt m (P v) m := by
    by_cases h1 : l ∈ tsupport ψ
    · refine .inr (hl.imp (hψ1 l) fun hl => (hχ1 l ⟨hl, h1⟩).mono fun m hm => (hSR m).2.2 hm)
    · exact .inl (notMem_tsupport_iff_eventuallyEq.1 h1)
  obtain ⟨φ, hφ, -, hφU, hφ1⟩ := exists_cutoff (K := C v ∪ ⋃ w ∈ s, C w)
    (O := {l | ψ =ᶠ[𝓝 l] 0 ∨ ψ =ᶠ[𝓝 l] 1 ∨ ∀ᶠ m in 𝓝 l, S.AgreesAt m (P v) m}) ((hC v).union hA)
    (isOpen_setOfPred_eventually_nhds.union (isOpen_setOfPred_eventually_nhds.union
      isOpen_setOfPred_eventually_nhds)) fun l => hψ'
  obtain ⟨S', hS', hSr', h1⟩ := exists_glued_of_eq_one hS (hP v) h𝒟 hψ hφ fun l => by
    by_cases hl : l ∈ tsupport φ
    · exact .inr ((hφU hl).imp (·.eq_of_nhds) fun h => h.imp (·.eq_of_nhds) (·.self_of_nhds))
    · exact .inl (image_eq_zero_of_notMem_tsupport hl)
  refine ⟨S', hS', fun r h2 h3 => hSr' r (hSr r (hRr r h2 h3) (h3 v)) (h3 v), fun w hw l hl => ?_⟩
  have h2 (hl : l ∈ C v ∪ ⋃ w ∈ s, C w) : φ l = 1 := (hφ1 l hl).eq_of_nhds
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact ((h1 l (h2 (.inl hl))).2 (.inl (hψ1 l hl).eq_of_nhds)).coincidesAt
  · have hl' := mem_biUnion (show w ∈ (s : Set β) from hw) hl
    refine ((h1 l (h2 (.inr hl'))).1 ?_).coincidesAt.trans ((hSR l).1.trans (hRP w hw l
      (subset_closure (hCO w hl))))
    by_cases h3 : l ∈ tsupport ψ
    · exact .inr ((hSR l).2.2 (hχ1 l ⟨hl', h3⟩).eq_of_nhds)
    · exact .inl (image_eq_zero_of_notMem_tsupport h3)

end FurtherProofs.Orbifold.Family
