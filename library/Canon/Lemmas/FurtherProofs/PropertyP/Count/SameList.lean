/-
Complete lists of solutions for the same conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SameEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PersistentList

/-!
# Complete lists for the same conditions

A complete list of solutions with insertions only depends on the values of the perturbation and on
the conditions, but not on the paths and regions by which these are given.

## Main result

* `FurtherProofs.PropertyP.IsSignedList.congr`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P P' : Perturbation (I := I) e q}
  {ι κ κ' Φ α : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {C' : Insertions e G ι κ' Φ}
  {A₀ A₁ : Fin 4 → M → ℍ[ℝ]} {B : α → Fin 4 → M → ℍ[ℝ]} {y : α → ι → M} {ε : α → ℤ}

/-- **Complete lists for the same conditions** with other paths and in larger regions. -/
theorem IsSignedList.congr (hs : IsSignedList he P C A₀ B y ε) (hA : IsNear e A₀ A₁)
    (hA₁ : ∃ b, ∀ i x, ‖A₁ i x‖ ≤ b) (ht : IsTwist e q) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : C'.IsAdmissible P)
    (hP : ∀ {A}, IsConnection I q A → P'.toFun A = P.toFun A)
    (hdom : ∀ i, C'.domain i = C.domain i) (hreg : ∀ i, C.region i ⊆ C'.region i)
    (hval : ∀ A x, C'.value q A x = C.value q A x)
    (hform : ∀ A a x, C'.derivForm q A a x = C.derivForm q A a x) :
    IsSignedList he P' C' A₁ B y ε := by
  have hpts : ∀ A x, C'.derivPoints q A x = C.derivPoints q A x := fun A x => by
    have h1 : ∀ i y, (transportSum q (C'.path i) (C'.weight i) A y, C'.place i y) =
        (transportSum q (C.path i) (C.weight i) A y, C.place i y) := fun i y =>
      congrFun (hval A fun _ => y) i
    have h2 : ∀ i, transportSum q (C'.path i) (C'.weight i) A =
        transportSum q (C.path i) (C.weight i) A :=
      fun i => funext fun y => congrArg Prod.fst (h1 i y)
    have h3 : ∀ i, C'.place i = C.place i := fun i => funext fun y => congrArg Prod.snd (h1 i y)
    simp only [Insertions.derivPoints, h2, h3]
  have hmem : insertionsNear he P' C' A₁ = insertionsNear he P C A₀ := by
    ext z
    simp only [insertionsNear, solutionsNear, mem_ofPred_eq, isSolution_congr hP, hdom, hval]
    exact and_congr_left fun _ => and_congr_right fun _ =>
      ⟨fun h => h.trans hA.symm, fun h => h.trans hA⟩
  obtain ⟨N, hN⟩ := hN
  have hB : ∀ k, MemLp (deformationPotential he (B k)) ∞ (frameVolume e) := fun k => by
    obtain ⟨b, hb⟩ := ((hs.mem k).1.2.trans hA).exists_norm_le_of_bounded hA₁
    exact memLp_top_deformationPotential (fun i => ((hs.mem k).1.1.isConnection i).1.continuous) hN
      hb
  have hl : ∀ k {D l}, IsInsertionLinearization P C (B k) (y k) D l →
      IsInsertionLinearization P' C' (B k) (y k) D l := fun k D l h =>
    ⟨(isLinearization_congr hP ht hK₀ hd (hs.mem k).1.1.isConnection (hB k)).2 h.isLinearization,
      fun hJ hw => (h.eq_derivForm hJ fun i => ⟨(hw i).1.mono (hreg i),
        ae_restrict_of_ae_restrict_of_subset (hreg i) (hw i).2⟩).trans (hform ..).symm⟩
  have hl' : ∀ k {D l}, IsInsertionLinearization P' C' (B k) (y k) D l →
      IsInsertionLinearization P C (B k) (y k) D l := fun k D l h => by
    obtain ⟨⟨D₀, l₀⟩, h₀, -⟩ := hs.isRegularInsertion k
    have hA := (hs.mem k).1.1.isConnection
    have hD := (isLinearization_congr hP ht hK₀ hd hA (hB k)).1 h.isLinearization
    obtain rfl : D = D₀ := hD.eq hd h₀.isLinearization
    refine ⟨hD, fun {J w} hJ hw => ?_⟩
    obtain ⟨w', hw'⟩ := exists_hasValueOn ht hA (hB k) hK₀ hd hC hD hJ
    rw [h.eq_derivForm hJ hw', ← h₀.eq_derivForm hJ hw, (hl k h₀).eq_derivForm hJ hw']
  refine ⟨fun k => hmem ▸ hs.mem k, fun k => ?_, fun hz => hs.existsUnique (hmem ▸ hz),
    fun k m D D' l l' h h' => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hs.isRegularInsertion k
    exact ⟨p, hl k hp, (hpts (B k) (y k)).symm ▸ hp'⟩
  · rw [hpts, hpts]
    exact hs.relSign_eq k m (hl' k h) (hl' m h')

end FurtherProofs.PropertyP
