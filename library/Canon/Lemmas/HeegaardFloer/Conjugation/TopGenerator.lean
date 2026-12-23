/-
Top generators under conjugation.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel

/-!
# The top generator of conjugate families

An antiholomorphic homeomorphism that exchanges two families of curves matches the common points
of their tori.  As it keeps the indices and multiplicities of classes and the counts of discs for
conjugate paths, it matches torsion generators, their degrees and the complexes on the levels
`i ≤ 0`, so it carries a cycle that represents the top generator to one that does.

## Main definitions

* `HeegaardFloer.Conjugation.IsConjugateCurves.generatorEquiv`: the matching.

## Main results

* `HeegaardFloer.Conjugation.isTopGenerator_conj`: the top generators correspond.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The image of a common point of the tori is a common point of the new tori. -/
theorem IsConjugateCurves.symHomeomorph_mem_iff (H : IsConjugateCurves h a b a' b')
    (x : SymmetricProductSpace S d) :
    x ∈ torus a ∩ torus b ↔ symHomeomorph h d x ∈ torus a' ∩ torus b' := by
  rw [← H.image_upper, ← H.image_lower, mem_inter_iff, mem_inter_iff,
    (symHomeomorph h d).injective.mem_set_image, (symHomeomorph h d).injective.mem_set_image,
    and_comm]

/-- The matching of the generators of a pair of families with those of the conjugate pair. -/
def IsConjugateCurves.generatorEquiv (H : IsConjugateCurves h a b a' b') :
    ↥(torus a ∩ torus b) ≃ ↥(torus a' ∩ torus b') :=
  (symHomeomorph h d).toEquiv.subtypeEquiv H.symHomeomorph_mem_iff

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The matching is the map of symmetric products. -/
theorem IsConjugateCurves.coe_generatorEquiv (H : IsConjugateCurves h a b a' b')
    (y : ↥(torus a ∩ torus b)) :
    (H.generatorEquiv y : SymmetricProductSpace S' d) = symHomeomorph h d y :=
  rfl

/-- Torsion generators correspond. -/
theorem isTorsionGenerator_iff (H : IsConjugateCurves h a b a' b') (z : S)
    (y : ↥(torus a ∩ torus b)) :
    IsTorsionGenerator a' b' (h z) (H.generatorEquiv y) ↔ IsTorsionGenerator a b z y := by
  refine ⟨fun ht φ μ n hμ hn => ht (H.classEquiv y.1 y.1 φ) μ n
    ((hasClassMaslovIndex_classEquiv_iff H φ μ).2 hμ)
    ((hasClassMultiplicity_classEquiv_iff H z φ n).2 hn), fun ht φ' μ n hμ hn => ?_⟩
  obtain ⟨φ, rfl⟩ := (H.classEquiv y.1 y.1).surjective φ'
  exact ht φ μ n ((hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ)
    ((hasClassMultiplicity_classEquiv_iff H z φ n).1 hn)

/-- Generators in one class correspond to generators in one class. -/
theorem areInOneSpinClass_conj (H : IsConjugateCurves h a b a' b') (z : S)
    {y y' : ↥(torus a ∩ torus b)} (hyy' : AreInOneSpinClass a b z y y') :
    AreInOneSpinClass a' b' (h z) (H.generatorEquiv y) (H.generatorEquiv y') := by
  obtain ⟨φ, μ, n, hμ, hn⟩ := hyy'
  exact ⟨H.classEquiv y.1 y'.1 φ, μ, n, (hasClassMaslovIndex_classEquiv_iff H φ μ).2 hμ,
    (hasClassMultiplicity_classEquiv_iff H z φ n).2 hn⟩

/-- A degree of the torsion generators gives one on the conjugate families. -/
theorem isTorsionDegree_conj (H : IsConjugateCurves h a b a' b') (z : S)
    {M : ↥(torus a ∩ torus b) → ℤ} (hM : IsTorsionDegree a b z M) :
    IsTorsionDegree a' b' (h z) (M ∘ H.generatorEquiv.symm) := by
  intro y₁ y₂ h₁ h₂ φ' μ n hμ hn
  obtain ⟨x₁, rfl⟩ := H.generatorEquiv.surjective y₁
  obtain ⟨x₂, rfl⟩ := H.generatorEquiv.surjective y₂
  obtain ⟨φ, rfl⟩ := (H.classEquiv x₁.1 x₂.1).surjective φ'
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact hM x₁ x₂ ((isTorsionGenerator_iff H z x₁).1 h₁) ((isTorsionGenerator_iff H z x₂).1 h₂) φ
    μ n ((hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ)
    ((hasClassMultiplicity_classEquiv_iff H z φ n).1 hn)

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The relabelling of pairs of a generator and a level. -/
def IsConjugateCurves.chainMap (H : IsConjugateCurves h a b a' b') (L : Set ℤ) :
    (↥(torus a ∩ torus b) × L →₀ ZMod 2) ≃ₗ[ZMod 2]
      (↥(torus a' ∩ torus b') × L →₀ ZMod 2) :=
  Finsupp.domLCongr (H.generatorEquiv.prodCongr (Equiv.refl L))

/-- Homogeneous torsion chains correspond. -/
theorem isHomogeneousTorsion_iff (H : IsConjugateCurves h a b a' b') (z : S)
    (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ)
    (v : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    IsHomogeneousTorsion a' b' (h z) (M ∘ H.generatorEquiv.symm) e (H.chainMap _ v) ↔
      IsHomogeneousTorsion a b z M e v := by
  have hs : ∀ p, H.chainMap _ v (H.generatorEquiv p.1, p.2) = v p := fun p => by
    simp [IsConjugateCurves.chainMap, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]
  constructor
  · intro hv p hp
    obtain ⟨h1, h2⟩ := hv (H.generatorEquiv p.1, p.2)
      (Finsupp.mem_support_iff.2 (by rw [hs]; exact Finsupp.mem_support_iff.1 hp))
    exact ⟨(isTorsionGenerator_iff H z p.1).1 h1, by simpa using h2⟩
  · intro hv q hq
    obtain ⟨p, hp⟩ := H.generatorEquiv.surjective q.1
    have hq' : q = (H.generatorEquiv p, q.2) := Prod.ext hp.symm rfl
    obtain ⟨h1, h2⟩ := hv (p, q.2)
      (Finsupp.mem_support_iff.2 (by rw [← hs, ← hq']; exact Finsupp.mem_support_iff.1 hq))
    rw [hq']
    exact ⟨(isTorsionGenerator_iff H z p).2 h1, by simpa using h2⟩

/-- The relabelling carries the differential on the levels `i ≤ 0` to the differential. -/
theorem nonPositiveDifferential_conj (H : IsConjugateCurves h a b a' b') (z : S)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hJJ' : IntertwinesConjugate (symDiffeomorph H.anti d) J J')
    (v : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    H.chainMap _ (nonPositiveDifferential a b z J v) =
      nonPositiveDifferential a' b' (h z) J' (H.chainMap _ v) :=
  (ComplexTransport.linearCombination_domLCongr
    (H.generatorEquiv.prodCongr (Equiv.refl (Set.Iic (0 : ℤ))))
    (fun p q => levelCount_symHomeomorph H z hJ hJ' hJJ' p.1.1 q.1.1 _) v).symm

/-- **The relabelled top generator is a top generator** of the conjugate families for a conjugate
path. -/
theorem isTopGenerator_conj (H : IsConjugateCurves h a b a' b') (z : S)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hJJ' : IntertwinesConjugate (symDiffeomorph H.anti d) J J')
    {θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator a b z J θ) :
    IsTopGenerator a' b' (h z) J' (H.chainMap _ θ) := by
  obtain ⟨hone, M, e, hM, hhom, hcyc, hnb, heq, htop⟩ := hθ
  have hD := nonPositiveDifferential_conj H z hJ hJ' hJJ'
  have hrange : ∀ v, H.chainMap _ v ∈ LinearMap.range (nonPositiveDifferential a' b' (h z) J') ↔
      v ∈ LinearMap.range (nonPositiveDifferential a b z J) := fun v => by
    constructor
    · rintro ⟨w', hw'⟩
      obtain ⟨w, rfl⟩ := (H.chainMap _).surjective w'
      exact ⟨w, (H.chainMap _).injective ((hD w).trans hw')⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, (hD w).symm⟩
  have hcycle : ∀ v, nonPositiveDifferential a' b' (h z) J' (H.chainMap _ v) = 0 ↔
      nonPositiveDifferential a b z J v = 0 := fun v => by
    rw [← hD, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun y y' hy hy' => ?_, M ∘ H.generatorEquiv.symm, e, isTorsionDegree_conj H z hM,
    (isHomogeneousTorsion_iff H z M e θ).2 hhom, (hcycle θ).2 hcyc, fun hb => hnb ((hrange θ).1 hb),
    fun θ' h1 h2 => ?_, fun e' θ' he h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := H.generatorEquiv.surjective y
    obtain ⟨x', rfl⟩ := H.generatorEquiv.surjective y'
    exact areInOneSpinClass_conj H z
      (hone x x' ((isTorsionGenerator_iff H z x).1 hy) ((isTorsionGenerator_iff H z x').1 hy'))
  · obtain ⟨w, rfl⟩ := (H.chainMap _).surjective θ'
    rcases heq w ((isHomogeneousTorsion_iff H z M e w).1 h1) ((hcycle w).1 h2) with hr | hr
    · exact Or.inl ((hrange w).2 hr)
    · exact Or.inr (by rw [← map_sub]; exact (hrange _).2 hr)
  · obtain ⟨w, rfl⟩ := (H.chainMap _).surjective θ'
    exact (hrange w).2 (htop e' w he ((isHomogeneousTorsion_iff H z M e' w).1 h1) ((hcycle w).1 h2))

end Conjugation
end HeegaardFloer
