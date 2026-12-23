/-
Classes of discs carried by a biholomorphism of surfaces.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FurtherTheory.PathOverInterval
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Regular
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.UnparametrizedHomeomorph

/-!
# Carried classes

A biholomorphism of surfaces that carries the circles, in any order, and the path at the times
between zero and one carries the classes of discs with their indices, multiplicities and discs, and
regular discs to regular ones.  Only the numbers of circles need be equal.

## Main definitions

* `FurtherTheory.FloerNaturality.IsCarriedClass h p J J' φ φ'`: what the classes have in common.

## Main results

* `FurtherTheory.FloerNaturality.exists_equiv_isCarriedClass`: the bijection of the classes.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {n n' : ℕ}
  {a b : Fin n → Set S} {a' b' : Fin n' → Set S'} {x y : SymmetricProductSpace S n}
  {x' y' : SymmetricProductSpace S' n'}

/-- The class `φ'` corresponds to `φ` under the map `h` of the surfaces: it has its indices, its
multiplicities at corresponding points and its unparametrised discs for the path `J'` in place of
`J`, and each of its discs is constant or regular when a disc of `φ` is. -/
structure IsCarriedClass (h : S → S') (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n))
    (J' : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S' n'))
    (φ : WhitneyClass (torus a) (torus b) x y) (φ' : WhitneyClass (torus a') (torus b') x' y') :
    Prop where
  /-- The indices. -/
  isMaslovIndex_iff : ∀ μ, IsMaslovIndex a' b' φ' μ ↔ IsMaslovIndex a b φ μ
  /-- The multiplicities. -/
  isClassMultiplicity_iff : ∀ q m,
    IsClassMultiplicity a' b' (h q) φ' m ↔ IsClassMultiplicity a b q φ m
  /-- The spaces of unparametrised discs. -/
  nonempty_homeomorph :
    Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin n → ℂ) J (torus a) (torus b) x y φ ≃ₜ
      UnparametrizedModuliSpace 𝓘(ℝ, Fin n' → ℂ) J' (torus a') (torus b') x' y' φ')
  /-- The discs. -/
  exists_disc : ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin n' → ℂ) J' (torus a') (torus b') x' y' φ',
    ∃ u ∈ moduliSpace 𝓘(ℝ, Fin n → ℂ) J (torus a) (torus b) x y φ,
      (∀ z z', u z = u z' → u' z = u' z') ∧
        (TR.IsRegularDisc p J (torus a) (torus b) x y u →
          TR.IsRegularDisc p J' (torus a') (torus b') x' y' u')

/-- **The classes correspond** under a biholomorphism of the surfaces that carries the circles, in
any order, and the path. -/
theorem exists_equiv_isCarriedClass (e : n' = n) {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S' n')}
    (hJ : IntertwinesPaths h J J') {τ ρ : Fin n' ≃ Fin n} (ha : ∀ i, a' i = h '' a (τ i))
    (hb : ∀ i, b' i = h '' b (ρ i)) (hx : Carries h x x') (hy : Carries h y y') {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ Ψ : WhitneyClass (torus a) (torus b) x y ≃ WhitneyClass (torus a') (torus b') x' y',
      ∀ φ, IsCarriedClass h p J J' φ (Ψ φ) := by
  subst e
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  have hcar : ∀ q q', Carries h q q' → q' = Transport.symMap (d := n') σ q := fun q q' hq =>
    ((Conjugation.carries_iff_eq h q q').1 hq).symm
  obtain rfl := hcar x x' hx
  obtain rfl := hcar y y' hy
  obtain ⟨F, hF, hFJ⟩ := hJ
  obtain rfl : F = Transport.symMap (d := n') σ := funext fun q => hcar q _ (hF q)
  set Φ := realDiffeomorph (Transport.symMap (d := n') σ) with hΦ
  have hE : EqOn (pullbackPath Φ J') J (Icc 0 1) := fun r hr => funext fun q =>
    ContinuousLinearMap.ext fun v => mfderiv_injective Φ q
      ((intertwines_pullbackPath Φ J' r q v).trans (hFJ r hr q v).symm)
  refine ⟨Transport.classMap (σ := σ) ha hb x y, fun φ =>
    ⟨Transport.isMaslovIndex_classMap_iff ha hb φ,
      fun q m => Transport.isClassMultiplicity_classMap_iff ha hb q φ m, ?_, fun u' hu' => ?_⟩⟩
  · let E : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n') ≃ₜ
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n') :=
      { toEquiv := compEquiv Φ
        continuous_toFun := ContinuousMap.continuous_postcomp _
        continuous_invFun := ContinuousMap.continuous_postcomp _ }
    refine nonempty_unparametrizedHomeomorph E (fun u => ?_) (image_setOf_isTranslate Φ)
    rw [← moduliSpace_congr hE]
    exact compEquiv_mem_moduliSpace_iff (intertwines_pullbackPath Φ J')
      (Transport.isWhitneyDisk_compEquiv_iff ha hb) (Transport.mk_comp_eq_classMap_iff ha hb φ) u
  · obtain ⟨u, hu, rfl⟩ :=
      Transport.exists_mem_moduliSpace ha hb (intertwines_pullbackPath Φ J') φ hu'
    refine ⟨u, moduliSpace_congr hE _ _ _ _ φ ▸ hu,
      fun z z' hz => congrArg Φ hz, fun hreg => ?_⟩
    exact TR.isRegularDisc_of_intertwines (Θ := Φ.toHomeomorph.toOpenPartialHomeomorph) hp hp'
      Φ.contMDiff.contMDiffOn Φ.symm.contMDiff.contMDiffOn (fun s hs z _ v => hFJ s hs z v)
      (fun z _ => Transport.symMap_mem_torus_iff ha z)
      (fun z _ => Transport.symMap_mem_torus_iff hb z) (fun _ => mem_univ _) (mem_univ _)
      (mem_univ _) hreg _ fun _ => rfl

end FurtherTheory.FloerNaturality

end
