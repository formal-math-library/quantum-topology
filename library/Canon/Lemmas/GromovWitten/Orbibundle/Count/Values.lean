/-
Integrals over the base of an orbibundle from the values at finitely many vectors.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Count.CentreValue
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Cycles
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Scale

/-!
# Integrals from the values at finitely many vectors

Let the product of a Thom cocycle of an orbibundle and of a cocycle of the base agree near infinity
with a cocycle that has its support at finitely many vectors.  Then the integral of the cocycle of
the base is the sum of the values at these vectors, each divided by the number of automorphisms of
the vector.

Route: the boundary of a relative cycle is scaled off large balls in the fibres over the vectors;
near these balls both sides are multiples of cocycles at zero vectors.

## Main results

* `GromovWitten.Orbibundle.integral_eq_sum_of_values`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {weight : B → ℕ}
  {chart : B → OrbifoldChart D B} {w : Fin v → ℕ} {E : Orbibundle chart w}

/-- **The integral from the values** of a cocycle at finitely many vectors. -/
theorem integral_eq_sum_of_values [T2Space B] [CompactSpace B] (hB : IsOrbifoldAtlas weight chart)
    (hv : v + D ≠ 0) {τ : singularCochain E.Total ℂ (2 * v)} (hτ : E.IsThomCocycle τ)
    {Z : Finset E.Total} {χ : singularCochain E.Total ℂ (2 * (v + D))}
    (hχ : IsRelCocycleOn (Z : Set E.Total) univ χ) {a : E.Total → ℂ}
    (ha : ∀ x ∈ Z, ∀ q, (E.chartAt (E.proj x)).total.map q = x →
      ∀ O, IsOpen O → q ∈ O → ∃ g ∈ singularChainsIn _ O (2 * (v + D)),
        (E.chartAt (E.proj x)).total.orientation g q ∧ Finsupp.linearCombination ℤ χ
          (singularChainPush _ (E.chartAt (E.proj x)).total.map g) = a x)
    {K : Set E.Total} (hK : IsCompact K) (c : singularCocyclesB ℂ B ℂ (2 * D))
    (hc : KillsRelCycles K univ (χ - cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D)
      (2 * (v + D)) τ (singularCochainMap ℂ ℂ (2 * D) E.proj c.1)))
    (hinj : ∀ a : singularCocyclesB ℂ B ℂ (2 * D), KillsRelCycles (range E.zero) univ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D) (2 * (v + D)) τ
        (singularCochainMap ℂ ℂ (2 * D) E.proj a.1)) →
      hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk a)) = 0) :
    hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk c)) =
      ∑ x ∈ Z, a x * (E.stabilizerCard x : ℂ)⁻¹ := by
  classical
  set P := Z.image E.proj
  -- cocycles at the points of the base and at the zero vectors
  have hω : ∀ b, ∃ ω : singularCocyclesB ℂ B ℂ (2 * D), IsVanishingOn ω.1 {b}ᶜ ∧
      ∀ g, (chart b).orientation g (chart b).centre →
        Finsupp.linearCombination ℤ ω.1 (singularChainPush (2 * D) (chart b).map g) = 1 := by
    intro b
    obtain ⟨ω, hω, hω0, hω1⟩ := (chart b).exists_centreCocycle
    refine ⟨⟨ω, mem_singularCocycles_iff.2 hω⟩, ?_, hω1⟩
    rwa [show (chart b).map (chart b).centre = b from E.apply_zero b] at hω0
  choose ω hω0 hω1 using hω
  choose T hTd hT0 hTω hT1 using fun b =>
    exists_zeroCocycle hτ b (mem_singularCocycles_iff.1 (ω b).2) (hω0 b) (hω1 b)
  obtain ⟨R, hR, hZR⟩ := exists_scale_mem_fibreBall Z
  have hcyc := killsRelCycles_sub_sum hv hχ ha (fun x hx => Finset.mem_image_of_mem _ hx) hR
    (fun x hx => by simpa [E.one_scale] using hZR x hx 1) (fun b _ => hTd b) (fun b _ => hT0 b)
    fun b _ => hT1 b
  -- the difference of the cocycle and the sum of the cocycles at the points
  let n : B → ℂ := fun b => ∑ q ∈ (finite_zerosOver Z b).toFinset, a ((E.chartAt b).total.map q)
  have hdiff : KillsRelCycles (range E.zero) univ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D) (2 * (v + D)) τ
        (singularCochainMap ℂ ℂ (2 * D) E.proj (c - ∑ b ∈ P, n b • ω b).1)) := by
    refine killsRelCycles_of_union (hK.union (P.isCompact_biUnion fun b _ =>
      E.isCompact_fibreBall (b := b) (R := R))) (hτ.isRelCocycleOn_cup (by omega)
        (mem_singularCocycles_iff.1 (c - ∑ b ∈ P, n b • ω b).2)) fun z hz hdz => ?_
    have h1 := hc z hz (singularChainsIn_mono (sdiff_subset_sdiff_right
      (subset_union_left.trans subset_union_right)) _ hdz)
    have h2 := hcyc z hz (singularChainsIn_mono (sdiff_subset_sdiff_right
      (subset_union_right.trans subset_union_right)) _ hdz)
    have h3 := fun b => hTω b z hz (singularChainsIn_mono (sdiff_subset_sdiff_right
      subset_union_left) _ hdz)
    simp only [linearCombination_sub_cochain, sub_eq_zero] at h1 h2 h3
    let Λ : singularCocyclesB ℂ B ℂ (2 * D) →ₗ[ℂ] ℂ := cochainEval ℂ ℂ z ∘ₗ
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D) (2 * (v + D)) τ ∘ₗ
        singularCochainMap ℂ ℂ (2 * D) E.proj ∘ₗ Submodule.subtype _
    change Λ (c - ∑ b ∈ P, n b • ω b) = 0
    rw [map_sub, map_sum, sub_eq_zero]
    refine h1.symm.trans (h2.trans ?_)
    rw [← cochainEval_apply (R := ℂ), map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul]
    exact congrArg (n b • ·) (h3 b).symm
  let I : singularCocyclesB ℂ B ℂ (2 * D) →ₗ[ℂ] ℂ := hB.integral ∘ₗ
    ComplexCohomology.of (2 * D) ∘ₗ Submodule.mkQ _
  have h0 : I (c - ∑ b ∈ P, n b • ω b) = 0 := hinj _ hdiff
  rw [map_sub, map_sum, sub_eq_zero] at h0
  refine h0.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := E.proj) (t := P)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, ← sum_zerosOver_mul_inv Z b a, smul_eq_mul, hB.natCard_group b]
  exact congrArg (_ * ·) (hB.integral_centreCocycle b (ω b) (hω0 b) (hω1 b))

end GromovWitten.Orbibundle
