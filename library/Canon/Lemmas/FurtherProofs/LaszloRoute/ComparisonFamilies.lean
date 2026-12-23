/-
Smooth frames of the Verlinde bundle from frames of vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families
import Canon.Lemmas.FurtherProofs.LaszloRoute.LocalFrames
import Canon.Lemmas.FurtherProofs.LaszloRoute.ThetaFunctions
import Canon.Lemmas.FurtherProofs.LaszloSection.ComparisonFamily

/-!
# Frames of the Verlinde bundle

A family of comparisons over a smooth family of points of Teichmüller space carries a frame of vacua
to a smooth frame of the Verlinde bundle.

## Main results

* `LaszloRoute.IsComparisonFamily.isComparison`: the members of a family of comparisons.
* `LaszloRoute.IsComparisonFamily.exists_frame`: the sections of a frame of vacua.
* `LaszloRoute.hasSmoothFrames`: smooth frames of the Verlinde bundle.
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn FurtherProofs.LaszloSection

namespace LaszloRoute

variable {g N : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {Q : QuantumModuli g N 0}
  {hN : 2 ≤ N} {k : ℕ+} {U U' : Set T} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ t, IsTeichmullerPoint (h t)} {κ : T → Q.Total → List (RootFactor N) → ℂ} {d : ℕ}
  {F : Fin d → T → Module.Dual ℂ (vacuumModule hN k)}

/-- The sections of a smooth family of vacua are a smooth family. -/
theorem IsComparisonFamily.exists_isSectionOf (hκ : IsComparisonFamily Q hN h hh U κ)
    (hU' : IsOpen U') {φ : T → Module.Dual ℂ (vacuumModule hN k)}
    (hφ : ∀ t ∈ U', φ t ∈ vacuaFibre hN k (mirrorMarking (h t)))
    (hφs : ∀ u, ContDiffOn ℝ ∞ (fun t => φ t u) U') :
    ∃ s : T → IrrTotal Q → ℂ, ∀ t ∈ U ∩ U', s t ∈ Q.verlindeFibre k (h t) (hh t) ∧
      IsSectionOf hN k (h t) (κ t) (φ t) (s t) ∧ IsSmoothAt s t := by
  have hU := hκ.isOpen.inter hU'
  obtain ⟨F, hF, hFφ, hFs, hFd⟩ := hκ.exists_section k (U ∩ U') φ hU Set.inter_subset_left
    (fun t ht => hφ t ht.2) fun u => (hφs u).mono Set.inter_subset_right
  refine ⟨fun t p => F t p.1, fun t ht => ⟨(hF t ht).2, fun ρ w p => hFφ t ht ρ w p.1, ?_⟩⟩
  have h1 : ∀ p : IrrTotal Q, ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : T × IrrTotal Q => F q.1 q.2.1) (t, p) := fun p =>
    hFs.contMDiffAt (prod_mem_nhds (hU.mem_nhds ht) univ_mem)
  refine ⟨h1, fun v => ?_⟩
  obtain ⟨G, hG, hGF⟩ := hFd t ht v
  refine ⟨G, hG, fun p => (hGF p).trans ?_⟩
  have h2 : ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, ℂ) ∞ (fun τ => F τ p.1) t :=
    ContMDiffAt.comp (g := fun q : T × IrrTotal Q => F q.1 q.2.1) t (h1 p)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (h2.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv

/-- The members of a family of comparisons are comparisons. -/
theorem IsComparisonFamily.isComparison [FiniteDimensional ℝ T]
    (hκ : IsComparisonFamily Q hN h hh U κ)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (h t) x).1 i j) {t : T} (ht : t ∈ U) :
    IsComparison Q hN (h t) (hh t) (κ t) := by
  refine ⟨hκ.ne_zero t ht, fun k φ hφ => ?_⟩
  obtain ⟨U', d, F, ht', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (t₀ := t) (.of_forall hh)
    (.of_forall fun t x i j => (hs x i j).contDiffAt)
  rw [← hF.span_eq t ht'] at hφ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ
  obtain ⟨G, hG, hGφ, -⟩ := hκ.exists_section k (U ∩ U') (fun t => ∑ i, c i • F i t)
    (hκ.isOpen.inter hF.isOpen) Set.inter_subset_left
    (fun t ht => hF.span_eq t ht.2 ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) fun u => by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact ContDiffOn.sum fun i _ => contDiffOn_const.mul
          ((hF.contDiffOn i u).mono Set.inter_subset_right)
  exact ⟨G t, hG t ⟨ht, ht'⟩, hGφ t ⟨ht, ht'⟩⟩

/-- **The sections of a frame of vacua are a smooth frame.** -/
theorem IsComparisonFamily.exists_frame [FiniteDimensional ℝ T]
    (hκ : IsComparisonFamily Q hN h hh U κ)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (h t) x).1 i j)
    (hF : IsVacuumFrame hN k U' (fun t => mirrorMarking (h t)) F) :
    ∃ s : Fin d → T → IrrTotal Q → ℂ, ∀ t ∈ U ∩ U',
      (∀ i, s i t ∈ Q.verlindeFibre k (h t) (hh t) ∧ IsSmoothAt (s i) t ∧
        IsSectionOf hN k (h t) (κ t) (F i t) (s i t)) ∧
          LinearIndependent ℂ (fun i => s i t) ∧
            Q.verlindeFibre k (h t) (hh t) ≤ Submodule.span ℂ (Set.range fun i => s i t) := by
  choose s hs' using fun i => hκ.exists_isSectionOf (φ := F i) hF.isOpen
    (fun t ht => hF.span_eq t ht ▸ Submodule.subset_span ⟨i, rfl⟩) (hF.contDiffOn i)
  refine ⟨s, fun t ht => ⟨fun i => ⟨(hs' i t ht).1, (hs' i t ht).2.2, (hs' i t ht).2.1⟩, ?_⟩⟩
  obtain ⟨r, hr, hr'⟩ := (hκ.isComparison hs ht.1).exists_sections (hF.linearIndependent t ht.2)
    (hF.span_eq t ht.2)
  rwa [show r = fun i => s i t from funext fun i => (hr i).2.unique (hs' i t ht).2.1 (hh t)] at hr'

/-- **The Verlinde bundle has smooth frames.** -/
theorem hasSmoothFrames (hN : 2 ≤ N) (Q : QuantumModuli g N 0) (k : ℕ+) : HasSmoothFrames Q k := by
  refine hasSmoothFrames_of_local fun Γ hΓ z₀ => ?_
  obtain ⟨U, κ, hz₀, hκ⟩ := exists_comparisonFamily Q hN (fun z : ℝ × ℝ => (hΓ.1 z.1).1 z.2)
    hΓ.2.2 z₀
  obtain ⟨U', d, F, hz₀', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k
    (c := fun z : ℝ × ℝ => Γ z.1 z.2) (t₀ := z₀) (.of_forall fun z => (hΓ.1 z.1).1 z.2)
      (.of_forall fun z x i j => (hΓ.2.2 x i j).contDiffAt)
  obtain ⟨s, hs⟩ := hκ.exists_frame hΓ.2.2 hF
  exact ⟨U ∩ U', (hκ.isOpen.inter hF.isOpen).mem_nhds ⟨hz₀, hz₀'⟩, d, s, fun z hz =>
    ⟨fun i => ⟨((hs z hz).1 i).1, ((hs z hz).1 i).2.1⟩, (hs z hz).2⟩⟩

end LaszloRoute

end
