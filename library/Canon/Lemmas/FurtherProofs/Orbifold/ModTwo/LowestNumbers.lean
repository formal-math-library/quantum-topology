/-
Numbers of solutions modulo two over orbifolds where the solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestAt
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ContinuationClass
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Comparison

/-!
# Solutions of lowest energy and numbers modulo two

A metric and a perturbation on a four-orbifold with ends need not be regular.  If for some limits
there is one solution of lowest energy, which is regular, then a small change makes all solutions
regular, and the number of solutions modulo two is `1` for these limits.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_parity_eq_one_of_hasLowestAt`: regular data nearby.
* `FurtherProofs.Orbifold.ModTwoSlice.exists_cycle_of_hasLowestAt`: **a cycle** of numbers.
-/

open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type} [Fintype κ] {N : κ → ModTwoSlice} {ε : κ → ℝ} {W : F.Ends (fun k => (N k).datum) ε}
  {Q : Perturbation F} {R : ℝ} {ν : ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {P : Family F Unit}

/-- **Data with one solution of lowest energy** for the limits `x` become regular by a small change.
Then the number of solutions modulo two is `1` for these limits. -/
theorem exists_parity_eq_one_of_hasLowestAt (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsIn W Q 𝒟) {e : ℝ} {x : ∀ k, (N k).Generator}
    (h : W.HasLowestAt (P.problem fun _ _ => ()) e x) :
    ∃ P' : Family F Unit, P'.IsIn W Q 𝒟 ∧
      (∀ x, (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) ∧
        (P'.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} = 1 := by
  have hN (k) := (N k).isRegular
  obtain ⟨S, hS, h0, -, hr⟩ := hP.exists_isRegularTo h𝒟 (fun U hU => hW U (isClopenOnStrata hU)) hN
    (fun k => (N k).exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩) isOpen_univ
      (toFinite _).isCompact (V := ∅) isOpen_empty (by simp) le_rfl fun x z hz => hz.2.2.elim
  have h1 : ((S.comp (f := fun l => (l, (0 : ℝ))) (by fun_prop)).problem fun _ _ => ()) =
      P.problem fun _ _ => () := by
    have h1 (l) : S.metric (l, 0) = P.metric l ∧ S.term (l, 0) = P.term l := h0 l
    exact congrArg₂ (fun p q => (⟨p, q, fun _ _ => ()⟩ : Problem F.theory Unit Unit))
      (funext fun l => (h1 l).1) (funext fun l => (h1 l).2)
  have h2 := hS.toIsCylindrical.eventually_hasOneClass hM hW hN
    (fun k B hB _ hφ h0 => (hN k).eq_zero_of_covForm hB ⟨hφ, .of_compactSpace _, h0⟩)
    (w₀ := (0 : ℝ)) (h1 ▸ h)
  obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually h2).exists
  rw [one_div] at hn
  have hC : F.theory.IsCondition fun (_ : Unit) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  refine ⟨S.comp (f := fun l => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop), hS.comp (by fun_prop),
    fun x => (hr n x).mono fun z hz => ⟨hz, by simp⟩, ?_⟩
  obtain ⟨z, -, -, h3⟩ := hn.exists_count_eq (σ := 1) fun z hz w hw h4 h5 hr =>
    ⟨Family.isRegular_of_isGaugeEquivalent hC hz.1 hw.1 h4 h5 hr, rfl⟩
  exact (congrArg Int.cast h3).trans Int.cast_one

/-- **A cycle of numbers modulo two** which is `1` at the limits of a solution of lowest energy. -/
theorem exists_cycle_of_hasLowestAt (h𝒟 : W.IsContinuationClass 𝒟 R) (hM : HasIndexStep ν I M)
    (hν : 1 < ν) (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsIn W Q 𝒟) {e : ℝ} {x : ∀ k, (N k).Generator}
    (h : W.HasLowestAt (P.problem fun _ _ => ()) e x) :
    ∃ f : (∀ k, (N k).Generator) → ZMod 2, EndFunction.boundary ε f = 0 ∧ f x = 1 := by
  obtain ⟨P', h1, h2, h3⟩ := exists_parity_eq_one_of_hasLowestAt h𝒟 hM hW hP h
  exact ⟨_, boundary_parity_eq_zero hM hν hW h1.toIsCylindrical h2, h3⟩

end FurtherProofs.Orbifold.ModTwoSlice
