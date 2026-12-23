/-
The boundary term of the Cheeger–Chern–Simons cocycle on smooth chains of SL(n, ℂ).
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycle

/-!
# The boundary term of the cocycle

On a smooth three-chain of `SL(n, ℂ)` the cocycle is the integral of `-(1/6) trace (g⁻¹ dg)³`
corrected by a left invariant homomorphism applied to the boundary, the integral over the prisms
of the straightening of the boundary. It vanishes on simplices in cosets of `N`.

## Main results

* `Gauge.exists_chainCocycleBoundary`: the boundary term.
* `Gauge.chainCocycle_eq_integral`: the value on smooth chains with boundary in cosets.
-/

open TopologicalSpace SingularSubdivision Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ}

open Classical in
variable (n) in
/-- The integral modulo `4π²` on smooth simplices of the open set, zero on the others. -/
def smoothIntegral : SChain (detSlit n) 3 →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  Finsupp.linearCombination ℤ fun σ =>
    if h : σ ∈ Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 then
      ((-(1 / 6) * cubicPeriod (unitDet n) (Finsupp.single (⟨σ, h⟩ :
        Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3) (1 : ℤ)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ))
    else 0

/-- The value on a smooth simplex. -/
theorem smoothIntegral_single
    (τ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3) :
    smoothIntegral n (Finsupp.single (⟨τ.1, τ.continuous⟩ : C(Splx 3, detSlit n)) (1 : ℤ)) =
      ((-(1 / 6) * cubicPeriod (unitDet n) (Finsupp.single τ (1 : ℤ)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := by
  rw [smoothIntegral, Finsupp.linearCombination_single, one_smul]
  exact dif_pos (c := (⟨τ.1, τ.continuous⟩ : C(Splx 3, detSlit n)) ∈
    Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3) τ.2

/-- The value on a smooth chain. -/
theorem smoothIntegral_toSChain
    (d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ) :
    smoothIntegral n (Manifold.toSChain 3 d) = ((-(1 / 6) * cubicPeriod (unitDet n) d : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, mul_add, QuotientAddGroup.mk_add]
  | single σ k =>
    rw [← Finsupp.smul_single_one σ k, map_smul, map_smul, map_zsmul,
      show Manifold.toSChain 3 (Finsupp.single σ (1 : ℤ)) =
          Finsupp.single (⟨σ.1, σ.continuous⟩ : C(Splx 3, detSlit n)) (1 : ℤ) from
        Finsupp.mapDomain_single, smoothIntegral_single, mul_smul_comm]
    rfl

/-- It is invariant under left translations. -/
theorem smoothIntegral_push_slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ)
    (c : SChain (detSlit n) 3) :
    smoothIntegral n (push (slitLeftMul a) 3 c) = smoothIntegral n c := by
  suffices h : smoothIntegral n ∘ₗ push (slitLeftMul a) 3 = smoothIntegral n from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  rw [LinearMap.comp_apply, push_single]
  by_cases h : σ ∈ Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3
  · let τ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 := ⟨σ, h⟩
    refine ((smoothIntegral_single (τ.map (contMDiff_slitLeftMul a))).trans ?_).trans
      (smoothIntegral_single τ).symm
    rw [← Manifold.pushChain_single, cubicPeriod_unitDet_slitLeftMul]
  · simp only [smoothIntegral, Finsupp.linearCombination_single, one_smul]
    rw [dif_neg h, dif_neg fun h' => h ?_]
    have e : σ = (slitLeftMul a⁻¹).comp ((slitLeftMul a).comp σ) := ContinuousMap.ext fun t =>
      Subtype.ext <| by
        show (σ t).1 = (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
          ((a : Matrix (Fin n) (Fin n) ℂ) * (σ t).1)
        rw [← mul_assoc, show (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
          (a : Matrix (Fin n) (Fin n) ℂ) = 1 from congrArg Subtype.val (inv_mul_cancel a), one_mul]
    rw [e]
    exact (Manifold.SmoothSimplex.map (contMDiff_slitLeftMul a⁻¹)
      ⟨(slitLeftMul a).comp σ, h'⟩).2

variable (n) in
/-- The prisms of the straightening of a two-chain. -/
def boundaryPrisms : SChain (detSlit n) 2 →ₗ[ℤ] SChain (detSlit n) 3 :=
  prismChain (straightPrism n) 2 ∘ₗ toSmall (hullCover n) 2 - hop (hullCover n) 2

/-- The prisms commute with left translations. -/
theorem boundaryPrisms_push (a : SpecialLinearGroup (Fin n) ℂ) (c : SChain (detSlit n) 2) :
    boundaryPrisms n (push (slitLeftMul a) 2 c) = push (slitLeftMul a) 3 (boundaryPrisms n c) := by
  have hP : ∀ c, prismChain (straightPrism n) 2 (push (slitLeftMul a) 2 c) =
      push (slitLeftMul a) 3 (prismChain (straightPrism n) 2 c) := fun c => by
    suffices h : prismChain (straightPrism n) 2 ∘ₗ push (slitLeftMul a) 2 =
        push (slitLeftMul a) 3 ∘ₗ prismChain (straightPrism n) 2 from LinearMap.congr_fun h c
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.comp_apply, push_single, prismChain, Finsupp.linearCombination_single,
      one_smul, push_real, straightPrism_slitLeftMul]
  simp only [boundaryPrisms, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    ← push_toSmall _ (isSmall_slitLeftMul_iff a), ← push_hop _ (isSmall_slitLeftMul_iff a), hP]

variable (n) in
/-- **The boundary term.** A left invariant homomorphism on two-chains of `SL(n, ℂ)`, zero on
simplices in cosets of `N`, by which the cocycle differs on smooth chains from the integral. -/
theorem exists_chainCocycleBoundary :
    ∃ D : SChain (SpecialLinearGroup (Fin n) ℂ) 2 →+
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ),
      (∀ (a : SpecialLinearGroup (Fin n) ℂ) z,
        D (push ⟨fun b => a * b, continuous_const_mul a⟩ 2 z) = D z) ∧
      (∀ (τ : C(Splx 2, SpecialLinearGroup (Fin n) ℂ)) (a : SpecialLinearGroup (Fin n) ℂ),
        (∀ t, a⁻¹ * τ t ∈ Ptolemy.unipotentSubgroup n) → D (single τ 1) = 0) ∧
      ∀ (z : SChain (SpecialLinearGroup (Fin n) ℂ) 3)
        (d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ),
        Manifold.toSChain 3 d = push (slInclusion n) 3 z →
          chainCocycle n z = ((-(1 / 6) * cubicPeriod (unitDet n) d : ℂ) :
            ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) + D (sbdry _ 2 z) := by
  refine ⟨(smoothIntegral n ∘ₗ boundaryPrisms n ∘ₗ push (slInclusion n) 2).toAddMonoidHom,
    fun a z => ?_, fun τ a ha => ?_, fun z d hd => ?_⟩
  · show smoothIntegral n (boundaryPrisms n (push _ 2 (push _ 2 z))) =
      smoothIntegral n (boundaryPrisms n (push _ 2 z))
    rw [push_push, show (slInclusion n).comp ⟨fun b => a * b, continuous_const_mul a⟩ =
        (slitLeftMul a).comp (slInclusion n) from ContinuousMap.ext fun b => rfl,
      ← push_push, boundaryPrisms_push, smoothIntegral_push_slitLeftMul]
  · show smoothIntegral n (boundaryPrisms n (push _ 2 (single τ 1))) = 0
    obtain ⟨S, hS, hr⟩ := isSmall_cosetCover a ha
    have hsmall : IsSmall (hullCover n) ((slInclusion n).comp τ) :=
      ⟨S, cosetCover_subset_hullCover hS, hr⟩
    have hE : SmallSupp (cosetCover n)
        (boundaryPrisms n (push (slInclusion n) 2 (single τ 1))) := by
      rw [push_single]
      simp only [boundaryPrisms, LinearMap.sub_apply, LinearMap.comp_apply,
        toSmall_of_isSmall hsmall, hop_single_of_isSmall hsmall, sub_zero]
      exact smallSupp_prismChain (smallSupp_single ⟨S, hS, hr⟩ 1)
    rw [← (boundaryPrisms n (push (slInclusion n) 2 (single τ 1))).sum_single, Finsupp.sum,
      map_sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [smoothIntegral, Finsupp.linearCombination_single]
    split_ifs with h
    · rw [cubicPeriod_unitDet_eq_zero (d := single ⟨σ, h⟩ 1), mul_zero, QuotientAddGroup.mk_zero,
        smul_zero]
      rw [show Manifold.toSChain 3 (single (⟨σ, h⟩ : Manifold.SmoothSimplex
          𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3) 1) = single σ 1 from
        Finsupp.mapDomain_single]
      exact smallSupp_single (hE σ hσ) 1
    · exact smul_zero _
  · show _ = _ + smoothIntegral n (boundaryPrisms n (push _ 2 (sbdry _ 2 z)))
    rw [push_sbdry, ← hd]
    set c := Manifold.toSChain 3 d with hc
    have he : sbdry _ 2 c ∈ supported ℤ ℤ
        (Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 2) := by
      rw [hc, Manifold.sbdry_toSChain]
      exact Manifold.toSChain_mem _
    obtain ⟨u, hu⟩ := Manifold.exists_toSChain_eq
      (Manifold.hop_mem_supported (hullCover n) he)
    have hsm : toSmall (hullCover n) 2 (sbdry _ 2 c) ∈ supported ℤ ℤ
        (Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 2) := by
      show sbdry _ 2 c - sbdry _ 2 (hop (hullCover n) 2 (sbdry _ 2 c)) -
        hop (hullCover n) 1 (sbdry _ 1 (sbdry _ 2 c)) ∈ _
      have hb : sbdry _ 2 (hop (hullCover n) 2 (sbdry _ 2 c)) ∈ supported ℤ ℤ
          (Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 2) := by
        rw [← hu, Manifold.sbdry_toSChain]
        exact Manifold.toSChain_mem _
      rw [sbdry_sbdry, map_zero, sub_zero]
      exact Submodule.sub_mem _ he hb
    have hP : prismChain (straightPrism n) 2 (toSmall (hullCover n) 2 (sbdry _ 2 c)) ∈
        supported ℤ ℤ (Manifold.smoothMaps 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3) := by
      refine Manifold.map_mem_supported _ (fun σ hσ => ?_) hsm
      simp only [prismChain, Finsupp.linearCombination_single, one_smul]
      exact Manifold.real_mem_supported (Manifold.straight_mem contMDiff_subtype_val
        (detSlit n).2 (contMDiffOn_intoDetSlit n) hσ) _
    obtain ⟨v, hv⟩ := Manifold.exists_toSChain_eq hP
    obtain ⟨w, hw⟩ := exists_straighten_boundary n c
    have hcycle : Manifold.chainBoundary 2 (straighten n 3 c - d - (v - u)) = 0 := by
      refine Manifold.toSChain_injective ?_
      have e : Manifold.toSChain (2 + 1) (straighten n 3 c - d - (v - u)) =
          sbdry _ (2 + 1) w := by
        rw [map_sub (Manifold.toSChain (2 + 1)), map_sub (Manifold.toSChain (2 + 1)),
          map_sub (Manifold.toSChain (2 + 1)), hw]
        erw [hv, hu]
        rw [hc]
        abel
      rw [← Manifold.sbdry_toSChain, e, sbdry_sbdry, map_zero]
    have h0 := coe_neg_sixth_cubicPeriod_eq_zero hcycle
    have hE : boundaryPrisms n (sbdry _ 2 c) = Manifold.toSChain 3 (v - u) := by
      rw [map_sub, hv]
      erw [hu]
      rfl
    rw [hE, smoothIntegral_toSChain, chainCocycle_apply, ← hd]
    simp only [map_sub, mul_sub, QuotientAddGroup.mk_sub] at h0 ⊢
    rw [sub_sub, sub_eq_zero] at h0
    exact h0

/-- **The value on a smooth chain** whose boundary lies in cosets is its integral. -/
theorem chainCocycle_eq_integral {z : SChain (SpecialLinearGroup (Fin n) ℂ) 3}
    (hb : ∀ τ ∈ (sbdry _ 2 z).support, ∃ a : SpecialLinearGroup (Fin n) ℂ,
      ∀ t, a⁻¹ * τ t ∈ Ptolemy.unipotentSubgroup n)
    {d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ}
    (hd : Manifold.toSChain 3 d = push (slInclusion n) 3 z) :
    chainCocycle n z = ((-(1 / 6) * cubicPeriod (unitDet n) d : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := by
  obtain ⟨D, -, hD0, hD⟩ := exists_chainCocycleBoundary n
  have h0 : D (sbdry _ 2 z) = 0 := by
    rw [← (sbdry _ 2 z).sum_single, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    obtain ⟨a, ha⟩ := hb τ hτ
    rw [← Finsupp.smul_single_one τ, map_zsmul, hD0 τ a ha, smul_zero]
  rw [hD z d hd, h0, add_zero]

end Gauge

end
