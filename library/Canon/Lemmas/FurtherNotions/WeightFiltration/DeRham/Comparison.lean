/-
Forms, singular cochains and cochains on smooth simplices have the same cohomology.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Cochain
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.ClosedManifold
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Cochains

/-!
# The de Rham theorem for cochains

On a manifold determined by periods, such as a σ-compact manifold without boundary, integration is
a quasi-isomorphism from the smooth forms to the cochains on smooth simplices, and so is the
restriction of singular cochains.

## Main results

* `FurtherNotions.WeightFiltration.isQuasiIso_integralCochain`
* `FurtherNotions.WeightFiltration.isQuasiIso_restrictCochain`
-/

open Set Finsupp AlgebraicTopology SingularSubdivision
open FilteredCohomology (coboundaries)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace FurtherNotions.WeightFiltration

open Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {q : ℕ}

/-- The value of a difference of functions on a chain. -/
theorem linearCombination_sub_apply {S : Type*} (φ ψ : S → ℝ) (z : S →₀ ℤ) :
    linearCombination ℤ (φ - ψ) z = linearCombination ℤ φ z - linearCombination ℤ ψ z := by
  simp only [linearCombination_apply, Finsupp.sum, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- The smooth cycles: the chains with zero boundary, in degree zero all chains. -/
def IsSmoothCycle : ∀ {q : ℕ}, (SmoothSimplex I M q →₀ ℤ) → Prop
  | 0, _ => True
  | q + 1, z => chainBoundary q z = 0

/-- A cochain on smooth simplices is a coboundary if and only if it vanishes on smooth cycles. -/
theorem mem_coboundaries_smoothCoboundary {φ : SmoothSimplex I M q → ℝ} :
    φ ∈ coboundaries (smoothCoboundary I M) q ↔
      ∀ z : SmoothSimplex I M q →₀ ℤ, IsSmoothCycle z → linearCombination ℤ φ z = 0 := by
  cases q with
  | zero =>
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl z -
      exact linearCombination_zero_apply ℤ z
    · exact funext fun σ => by simpa using h (single σ 1) trivial
  | succ q =>
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨ψ, rfl⟩ z hz
      rw [linearCombination_smoothCoboundary, show chainBoundary q z = 0 from hz, map_zero]
    · obtain ⟨ψ, hψ⟩ := exists_linearCombination_comp_eq (chainBoundary q) φ h
      refine ⟨ψ, funext fun σ => ?_⟩
      have h1 := hψ (single σ 1)
      rw [← linearCombination_smoothCoboundary] at h1
      simpa using h1

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A singular cochain is a coboundary if and only if it vanishes on cycles. -/
theorem mem_coboundaries_singularCoboundary {φ : singularCochain M ℝ q} :
    φ ∈ coboundaries (singularCoboundary ℝ M ℝ) q ↔
      ∀ z : singularChain M q, singularChainBoundary M q z = 0 → linearCombination ℤ φ z = 0 := by
  cases q with
  | zero =>
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl z -
      exact linearCombination_zero_apply ℤ z
    · exact funext fun σ => by simpa using h (single σ 1) rfl
  | succ q =>
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨ψ, rfl⟩ z hz
      rw [linearCombination_singularCoboundary_eq, hz, map_zero]
    · obtain ⟨ψ, hψ⟩ := exists_linearCombination_comp_eq (singularChainBoundary M (q + 1)) φ h
      refine ⟨ψ, funext fun σ => ?_⟩
      have h1 := (linearCombination_singularCoboundary_eq (R := ℝ) q ψ (single σ 1)).trans
        (hψ (single σ 1))
      simpa using h1

omit [IsManifold I ∞ M] in
/-- The values of a singular cochain on smooth chains. -/
theorem linearCombination_restrictCochain (φ : singularCochain M ℝ q)
    (d : SmoothSimplex I M q →₀ ℤ) :
    linearCombination ℤ (restrictCochain I M q φ) d =
      linearCombination ℤ φ (toSingularChain q d) :=
  (linearCombination_mapDomain ℤ SmoothSimplex.toSingular d).symm

/-- A smooth chain is a cycle if and only if it is a relative cycle for the empty set. -/
theorem toSChain_mem_relCycles {z : SmoothSimplex I M q →₀ ℤ} :
    toSChain q z ∈ relCycles I ∅ univ q ↔ IsSmoothCycle z := by
  cases q with
  | zero => exact ⟨fun _ => trivial, fun _ => ⟨toSChain_mem z, fun _ _ => subset_univ _⟩⟩
  | succ q =>
    refine ⟨fun h => toSChain_injective (I := I) ?_, fun h =>
      ⟨⟨toSChain_mem z, fun _ _ => subset_univ _⟩, ?_⟩⟩
    · rw [← sbdry_toSChain, map_zero]
      exact support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
        h.2 hσ ⟨stdSimplex.vertex 0, rfl⟩
    · show sbdry M q (toSChain (q + 1) z) ∈ chainsIn ∅ q
      rw [sbdry_toSChain, show chainBoundary q z = 0 from h, map_zero]
      exact zero_mem _

open Classical in
/-- A cochain on smooth simplices as a function on all chains, zero on the other simplices. -/
def extendCochain (φ : SmoothSimplex I M q → ℝ) : SChain M q →ₗ[ℤ] ℝ :=
  linearCombination ℤ fun σ => if h : IsSmoothOnSimplex I M q σ then φ ⟨σ, h⟩ else 0

omit [IsManifold I ∞ M] in
/-- The values of the extended cochain on smooth chains. -/
theorem extendCochain_toSChain (φ : SmoothSimplex I M q → ℝ) (d : SmoothSimplex I M q →₀ ℤ) :
    extendCochain φ (toSChain q d) = linearCombination ℤ φ d := by
  suffices h : extendCochain φ ∘ₗ toSChain q = linearCombination ℤ φ from LinearMap.congr_fun h d
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply,
    show toSChain (I := I) q (single σ 1) = single ⟨σ.1, σ.continuous⟩ 1 from
      Finsupp.mapDomain_single, extendCochain, linearCombination_single]
  simp only [LinearMap.comp_apply, lsingle_apply, linearCombination_single]
  exact congrArg _ (dif_pos σ.2)

variable (h : IsPeriodDetermined (I := I) unrestricted (∅ : Set M) univ)
include h

/-- **Integration is a quasi-isomorphism** from the smooth forms to the cochains on smooth
simplices. -/
theorem isQuasiIso_integralCochain :
    IsQuasiIso (formDeriv I M) (smoothCoboundary I M) (integralCochain I M) where
  mem_coboundaries q η hη hb := by
    have hex := h.mem_coboundariesOn_univ (mem_cocyclesOn_unrestricted.2
      ⟨η.2, congrArg Subtype.val hη⟩) fun z hz => by
        obtain ⟨d, rfl⟩ := exists_toSChain_eq (relCycles_le_smoothIn hz).1
        rw [schainIntegral_toSChain]
        exact mem_coboundaries_smoothCoboundary.1 hb d (toSChain_mem_relCycles.1 hz)
    cases q with
    | zero => exact Subtype.ext (funext fun x => hex x (mem_univ x))
    | succ q =>
      obtain ⟨α, hα, hαd⟩ := hex
      exact ⟨⟨α, isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x (mem_univ x)).1⟩,
        Subtype.ext (funext fun x => hαd x (mem_univ x))⟩
  exists_lift q φ hφ := by
    obtain ⟨W, -, hW, -, η, hη, hper⟩ := h.exists_form q univ isOpen_univ subset_rfl
      (extendCochain φ) fun z hz => by
        obtain ⟨_, ⟨a, ha, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hz
        have hr0 : r = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
          (hr.2 hσ ⟨stdSimplex.vertex 0, rfl⟩).2
        obtain ⟨d, rfl⟩ := exists_toSChain_eq ha.1
        rw [hr0, add_zero, sbdry_toSChain, extendCochain_toSChain,
          ← linearCombination_smoothCoboundary, hφ]
        exact linearCombination_zero_apply ℤ d
    obtain rfl := univ_subset_iff.1 hW
    obtain ⟨hηs, hηd⟩ := mem_cocyclesOn_unrestricted.1 hη
    refine ⟨⟨η, hηs⟩, Subtype.ext hηd, mem_coboundaries_smoothCoboundary.2 fun z hz => ?_⟩
    have h1 := hper _ (toSChain_mem_relCycles.2 hz)
    rw [schainIntegral_toSChain, extendCochain_toSChain] at h1
    rw [linearCombination_sub_apply, ← h1]
    exact sub_self _

/-- **Restriction to smooth simplices is a quasi-isomorphism** from the singular cochains to the
cochains on smooth simplices. -/
theorem isQuasiIso_restrictCochain [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    IsQuasiIso (singularCoboundary ℝ M ℝ) (smoothCoboundary I M) (restrictCochain I M) where
  mem_coboundaries q φ hφ hb := by
    refine mem_coboundaries_singularCoboundary.2 fun z hz => ?_
    have hzr : IsRelCycle ∅ q (chainEquiv (TopCat.of M) q z) := by
      cases q with
      | zero => trivial
      | succ q =>
        show sbdry M q (chainEquiv (TopCat.of M) (q + 1) z) ∈ chainsIn ∅ q
        rw [← chainEquiv_singularChainBoundary, hz, map_zero]
        exact zero_mem _
    obtain ⟨_, ha, w, r, hr, hza⟩ := h.exists_relCycle_eq_add hzr
    have hr0 : r = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
      hr hσ ⟨stdSimplex.vertex 0, rfl⟩
    obtain ⟨d, rfl⟩ := exists_toSChain_eq (relCycles_le_smoothIn ha).1
    let b : singularChain M q :=
      singularChainBoundary M (q + 1) ((chainEquiv (TopCat.of M) (q + 1)).symm w)
    have hbφ : linearCombination ℤ φ b = 0 := by
      refine (linearCombination_singularCoboundary_eq (R := ℝ) q φ _).symm.trans ?_
      rw [hφ]
      exact linearCombination_zero_apply ℤ _
    have hz' : z = toSingularChain q d + b := by
      apply (chainEquiv (TopCat.of M) q).injective
      rw [map_add, chainEquiv_toSingularChain, hza, hr0, add_zero]
      refine congrArg (toSChain q d + ·) (Eq.symm ?_)
      exact (chainEquiv_singularChainBoundary _).trans
        (congrArg _ (LinearEquiv.apply_symm_apply _ w))
    rw [hz', map_add, ← linearCombination_restrictCochain (I := I),
      mem_coboundaries_smoothCoboundary.1 hb d (toSChain_mem_relCycles.1 ha), zero_add, hbφ]
  exists_lift q φ hφ := by
    obtain ⟨η, hη, hηφ⟩ := (isQuasiIso_integralCochain h).exists_lift q φ hφ
    have hvan : IntegralVanishesOn (I := I) unrestricted (∅ : Set M) := fun k U _ η _ c hc => by
      have hc0 : c = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
        (hc.2 hσ ⟨stdSimplex.vertex 0, rfl⟩).2
      rw [hc0, map_zero]
    obtain ⟨c, hc, -, hcη⟩ := h.exists_periodFunctional hvan (mem_cocyclesOn_unrestricted.2
      ⟨η.2, congrArg Subtype.val hη⟩)
    set ψ : singularCochain M ℝ q := fun σ => c (chainEquiv (TopCat.of M) q (single σ 1))
    have hψ : ∀ z, linearCombination ℤ ψ z = c (chainEquiv (TopCat.of M) q z) := fun z => by
      suffices h1 : linearCombination ℤ ψ = c ∘ₗ (chainEquiv (TopCat.of M) q).toLinearMap from
        LinearMap.congr_fun h1 z
      exact Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp [ψ])
    refine ⟨ψ, funext fun σ => ?_, mem_coboundaries_smoothCoboundary.2 fun z hz => ?_⟩
    · have h1 := (linearCombination_singularCoboundary_eq (R := ℝ) q ψ (single σ 1)).trans (hψ _)
      rw [linearCombination_single, one_smul] at h1
      rw [h1]
      exact (congrArg c (chainEquiv_singularChainBoundary _)).trans (hc _)
    · rw [linearCombination_sub_apply, linearCombination_restrictCochain, hψ,
        chainEquiv_toSingularChain, hcη _ (toSChain_mem_relCycles.2 hz), schainIntegral_toSChain,
        ← linearCombination_integralCochain, ← linearCombination_sub_apply]
      exact mem_coboundaries_smoothCoboundary.1 hηφ z hz

end FurtherNotions.WeightFiltration
