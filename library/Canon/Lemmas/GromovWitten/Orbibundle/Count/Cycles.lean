/-
Cocycles of an orbibundle with support at finitely many vectors.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Count.FibreBall
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Orbit
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.FundamentalValue

/-!
# Cocycles with support at finitely many vectors

Let a cocycle on the total space of an orbibundle have its support at finitely many vectors.  On the
cycles relative to the complement of large balls in the fibres it has the same values as a sum of
cocycles at zero vectors, each times the sum of the values of the cocycle at the vectors in the
chart over the point.

## Main results

* `GromovWitten.Orbibundle.killsRelCycles_sub_sum`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} {E : Orbibundle chart w}

/-- A cocycle **with support at finitely many vectors** is a sum of cocycles at zero vectors. -/
theorem killsRelCycles_sub_sum [T2Space B] (hD : v + D ≠ 0) {Z : Finset E.Total}
    {χ : singularCochain E.Total ℂ (2 * (v + D))} (hχ : IsRelCocycleOn (Z : Set E.Total) univ χ)
    {a : E.Total → ℂ} (ha : ∀ x ∈ Z, ∀ q, (E.chartAt (E.proj x)).total.map q = x →
      ∀ O, IsOpen O → q ∈ O → ∃ g ∈ singularChainsIn _ O (2 * (v + D)),
        (E.chartAt (E.proj x)).total.orientation g q ∧ Finsupp.linearCombination ℤ χ
          (singularChainPush _ (E.chartAt (E.proj x)).total.map g) = a x)
    {P : Finset B} (hP : ∀ x ∈ Z, E.proj x ∈ P) {R : ℝ} (hR : 0 ≤ R)
    (hZR : ∀ x ∈ Z, x ∈ E.fibreBall (E.proj x) R)
    {T : B → singularCochain E.Total ℂ (2 * (v + D))}
    (hTd : ∀ b ∈ P, singularCoboundary ℂ E.Total ℂ (2 * (v + D)) (T b) = 0)
    (hT0 : ∀ b ∈ P, IsVanishingOn (T b) {E.zero b}ᶜ)
    (hT1 : ∀ b ∈ P, ∀ g, (E.chartAt b).total.orientation g (E.chartAt b).total.centre →
      Finsupp.linearCombination ℤ (T b) (singularChainPush _ (E.chartAt b).total.map g) = 1) :
    KillsRelCycles (⋃ b ∈ P, E.fibreBall b R) univ (χ - ∑ b ∈ P,
      (∑ q ∈ (finite_zerosOver Z b).toFinset, a ((E.chartAt b).total.map q)) • T b) := by
  classical
  have := E.t2Space
  set K := ⋃ b ∈ P, E.fibreBall b R
  have hK : IsClosed K := (P.isCompact_biUnion fun b _ => E.isCompact_fibreBall).isClosed
  have hZK : ∀ x ∈ Z, x ∈ K := fun x hx => mem_biUnion (hP x hx) (hZR x hx)
  have hzK : ∀ b ∈ P, E.zero b ∈ K := fun b hb => mem_biUnion hb (E.zero_mem_fibreBall hR)
  -- the open sets round the fibres
  let U : B → Set E.Total := fun b => (E.chartAt b).total.target ∩ E.proj ⁻¹' (P.erase b : Set B)ᶜ
  have hU : ∀ b, IsOpen (U b) := fun b => (E.chartAt b).total.isOpen_target.inter
    ((P.erase b).finite_toSet.isClosed.isOpen_compl.preimage E.proj.continuous)
  have hSU : ∀ b ∈ P, E.fibreBall b R ⊆ U b := fun b _ x hx =>
    ⟨E.fibreBall_subset_target hx, fun h => (Finset.mem_erase.1 h).1 (E.proj_of_mem_fibreBall hx)⟩
  have hrel : IsRelCocycleOn K univ (χ - ∑ b ∈ P,
      (∑ q ∈ (finite_zerosOver Z b).toFinset, a ((E.chartAt b).total.map q)) • T b) := by
    refine ⟨(hχ.1.mono fun x hx => ⟨mem_univ _, fun h => hx.2 (hZK x h)⟩).sub fun σ hσ => ?_,
      isVanishingOn_univ_iff.2 ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun b hb => (((hT0 b hb).mono fun x hx h =>
        hx.2 (mem_singleton_iff.1 h ▸ hzK b hb)).smul _) σ hσ
    · rw [map_sub, isVanishingOn_univ_iff.1 hχ.2, map_sum, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun b hb => by rw [map_smul, hTd b hb, smul_zero]
  refine killsRelCycles_of_cover hK (fun b _ => hU b) hSU (fun b hb b' _ hne => ?_) hrel
    fun b hb => ?_
  · exact disjoint_left.2 fun x hx hx' => hx'.2 (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨by rwa [E.proj_of_mem_fibreBall hx], by rwa [E.proj_of_mem_fibreBall hx]⟩))
  -- over one point
  let c := (E.chartAt b).total
  have hC : IsCompact (c.map ⁻¹' E.fibreBall b R) :=
    c.isCompact_preimage E.isCompact_fibreBall E.fibreBall_subset_target
  obtain ⟨Φ, hΦU, hΦ⟩ := exists_isOrientedFundamentalChain_mem c.isOrientation_orientation hC
    ((hU b).preimage c.map.continuous) (preimage_mono (hSU b hb))
  refine c.killsRelCycles_of_fundamentalChain (by omega) hK (hU b) inter_subset_left hC
    E.isPreconnected_preimage_fibreBall (fun q => ⟨fun hq => ⟨mem_biUnion hb hq, hSU b hb hq⟩,
      fun hq => ?_⟩) (hrel.mono (subset_univ _)) hΦ hΦU ?_
  · obtain ⟨b', hb', hq'⟩ := mem_iUnion₂.1 hq.1
    by_cases h : b' = b
    · exact h ▸ hq'
    · exact absurd (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by rwa [E.proj_of_mem_fibreBall hq'],
        by rwa [E.proj_of_mem_fibreBall hq']⟩)) hq.2.2
  -- the values on the fundamental chain
  have h0 : ∀ b' ∈ P, b' ≠ b → cochainEval ℂ ℂ (singularChainPush (2 * (v + D)) c.map Φ)
      ((∑ q ∈ (finite_zerosOver Z b').toFinset, a ((E.chartAt b').total.map q)) • T b') = 0 :=
    fun b' hb' hne => ((hT0 b' hb').smul _).linearCombination_eq_zero
      (singularChainPush_mem_singularChainsIn _ _ (T := {E.zero b'}ᶜ) (fun q hq h =>
        hq.2 (Finset.mem_coe.2 (Finset.mem_erase.2 (by
          rw [mem_singleton_iff.1 h, E.proj_zero]
          exact ⟨hne, hb'⟩)))) hΦU)
  have h1 : Finsupp.linearCombination ℤ (T b) (singularChainPush (2 * (v + D)) c.map Φ) = 1 :=
    hT1 b hb Φ (hΦ.2 _ ((E.total_toFun_zero b).symm.subst (motive := (· ∈ E.fibreBall b R))
      (E.zero_mem_fibreBall hR)))
  have h2 : Finsupp.linearCombination ℤ χ (singularChainPush (2 * (v + D)) c.map Φ) =
      ∑ q ∈ (finite_zerosOver Z b).toFinset, a (c.map q) := by
    have hQ := finite_zerosOver Z b
    have hQC : (hQ.toFinset : Set c.source) ⊆ c.map ⁻¹' E.fibreBall b R := fun q hq => by
      have hq := hQ.mem_toFinset.1 hq
      exact hq.2 ▸ hZR _ hq.1
    rw [← linearCombination_singularCochainMap_eq (R := ℂ)]
    refine c.value_eq_sum (a := fun q => a (c.map q)) ((hU b).preimage c.map.continuous) hΦ hΦU hQC
      (hQC.trans (preimage_mono (hSU b hb))) ⟨(hχ.1.singularCochainMap ℂ c.map).mono fun q hq =>
        ⟨mem_univ _, fun h => hq.2 (hQ.mem_toFinset.2 ⟨h, by_contra fun hne =>
          hq.1.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hP _ h⟩))⟩)⟩, ?_⟩
      fun q hq O hO hqO => ?_
    · rw [← singularCochainMap_singularCoboundary, isVanishingOn_univ_iff.1 hχ.2, map_zero]
      exact isVanishingOn_zero _ _
    · have hq := hQ.mem_toFinset.1 hq
      simp only [linearCombination_singularCochainMap_eq]
      have h := ha _ hq.1
      rw [hq.2] at h
      exact h q rfl O hO hqO
  change cochainEval ℂ ℂ _ _ = 0
  rw [map_sub, map_sum, Finset.sum_eq_single b h0 fun h => absurd hb h, map_smul,
    cochainEval_apply, cochainEval_apply, h1, h2, smul_eq_mul, mul_one, sub_self]

end GromovWitten.Orbibundle
