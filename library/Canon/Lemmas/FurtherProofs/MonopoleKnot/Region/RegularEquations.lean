/-
Small self-dual forms make the monopole equations on a manifold with ends regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.FormRanges

/-!
# Regular equations near given ones

The equations on a four-manifold with ends become regular if a small self-dual form is added. It has
its support in a compact set off the necks, and it may be taken from each range of forms.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_isRegularOver`
-/

open scoped ContDiff Topology
open Filter Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {F : S.Family Unit} {W : S.Ends N ε} [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

/-- **Regular equations near given ones.**  A form from the range `B` makes equations with necks
regular, if all such equations keep the allowed pairs. -/
theorem HasNecks.exists_isRegularOver (hF : F.HasNecks W) (hN : ∀ k, (N k).IsRegular)
    (hM : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ x ∈ U, t < W.time x) {K : Set M}
    (hK : IsCompact K) (hKF : ∀ m, Disjoint K (F.neckTerm m).support)
    (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
    {B : Set (M → PairSpace)} (hB : S.IsFormRange K B)
    (hA : ∀ {η : M → PairSpace} (hη : S.IsForm η), η ∈ B →
      (F.addForm (b := fun _ => 1) contDiff_const hη).KeepsAllowed W) :
    ∃ η ∈ B, ∃ hη : S.IsForm η, (F.addForm (b := fun _ => 1) contDiff_const hη).IsRegularOver W
      (fun _ _ => ()) univ 1 := by
  obtain ⟨η, hη, hηK, h1⟩ := hF.exists_isForm hN (hM 0) (f := fun _ => ()) contDiff_const
    (fun _ _ _ => ⟨0, rfl⟩) (k := 1) hK hKF hKU
  have h0 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, hn⟩ := (h0.eventually (hB.eventually_smul_mem hη hηK)).exists
  have h := hη.const_smul (n + 1 : ℝ)⁻¹
  refine ⟨_, hn, h, ⟨⟨⟨(hF.addForm _ h).toIsCylindrical, hN, hM,
    S.theory.isCondition_of_contDiff contDiff_const⟩, hA h hn⟩, isOpen_univ,
      (toFinite _).isCompact, fun x => ?_, fun _ _ _ => by simp⟩⟩
  have h2 : (F.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη).term =
      (F.addForm (b := fun _ => 1) contDiff_const h).term := by
    funext l v x
    rw [addForm_term, addForm_term, Pi.smul_apply, one_smul]
  have h3 := h1 n x
  rw [problem, h2] at h3
  exact h3.mono fun z hz => hz.1

end FurtherProofs.MonopoleKnot.SpincBundle.Family
