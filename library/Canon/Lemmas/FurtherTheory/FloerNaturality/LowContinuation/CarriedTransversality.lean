/-
Biholomorphisms of surfaces carry transversality in low index.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FurtherTheory.PathOverInterval
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.HeegaardFloer.Conjugation.TransverseClass

/-!
# Transversality carried along biholomorphisms

A biholomorphism of surfaces that carries the circles, in any order, and the path carries the
classes of discs and their indices.  It carries those that are cut out transversally to such
classes, so transversality in low index is carried.

## Main results

* `FurtherTheory.FloerNaturality.hasRegularLowDiscs_of_intertwinesPaths`: the theorem.
-/

open Set Metric HeegaardFloer HeegaardFloer.Conjugation HeegaardFloer.ModuliTransport FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Transversality of a class depends on the path at the times in `[0, 1]` alone. -/
theorem isTransverseClass_congr_path {S X : Type*} {n : ℕ} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] {q : (Fin n → S) → X}
    {a b : Fin n → Set S} {J J₁ : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X} (h : EqOn J J₁ (Icc 0 1))
    {x y : X} {φ : WhitneyClass (torus.model q a) (torus.model q b) x y}
    (ht : IsKnotFilteredComplex.IsTransverseClass q a b J φ) :
    IsKnotFilteredComplex.IsTransverseClass q a b J₁ φ := fun u hu => by
  obtain ⟨r, hr, hm, hl, hs⟩ := ht u (moduliSpace_congr h _ _ _ _ φ ▸ hu)
  exact ⟨r, hr, hm, FarFloer.Signs.isLinearization_congr_path h hl,
    FarFloer.Signs.operator_congr_path h r ▸ hs⟩

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {n n' : ℕ}

/-- **Transversality in low index is carried by a biholomorphism** `h` of surfaces that carries the
circles, in any order, and the path. -/
theorem hasRegularLowDiscs_of_intertwinesPaths (e : n' = n) {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S' n')}
    (hJ : IntertwinesPaths h J J') (hac : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J)
    {a b : Fin n → Set S} {a' b' : Fin n' → Set S'}
    {π ρ : Fin n' ≃ Fin n} (ha : ∀ i, a' i = h '' a (π i)) (hb : ∀ i, b' i = h '' b (ρ i))
    {G : Set (SymmetricProductSpace S n)} {G' : Set (SymmetricProductSpace S' n')}
    (hG : ∀ x' ∈ G', ∃ x ∈ G, Carries h x x')
    (H : HasRegularLowDiscs a b G J) :
    HasRegularLowDiscs a' b' G' J' := by
  subst e
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  have hcar : ∀ q q', Carries h q q' → q' = Transport.symMap (d := n') σ q := fun q q' hq =>
    ((Conjugation.carries_iff_eq h q q').1 hq).symm
  intro x' hx' y' hy' φ' μ hμ1 hμ
  obtain ⟨x, hx, hxx⟩ := hG x' hx'
  obtain ⟨y, hy, hyy⟩ := hG y' hy'
  obtain rfl := hcar x x' hxx
  obtain rfl := hcar y y' hyy
  obtain ⟨φ, rfl⟩ := (Transport.classMap (σ := σ) ha hb x y).surjective φ'
  obtain ⟨F, hF, hFJ⟩ := hJ
  obtain rfl : F = Transport.symMap (d := n') σ := funext fun q => hcar q _ (hF q)
  set Φ := realDiffeomorph (Transport.symMap (d := n') σ)
  have hE : EqOn (pullbackPath Φ J') J (Icc 0 1) := fun r hr => funext fun q =>
    ContinuousLinearMap.ext fun v => mfderiv_injective Φ q
      ((intertwines_pullbackPath Φ J' r q v).trans (hFJ r hr q v).symm)
  have ht := H x hx y hy φ μ hμ1 ((Transport.isMaslovIndex_classMap_iff ha hb φ μ).1 hμ)
  induction φ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    have hu' := (Transport.isWhitneyDisk_compEquiv_iff (σ := σ) ha hb u).2 hu
    have himg : ∀ {c : Fin n' → Set S} {c' : Fin n' → Set S'} {τ : Fin n' ≃ Fin n'},
        (∀ i, c' i = h '' c (τ i)) → Φ.toHomeomorph '' torus c = torus c' := fun hc =>
      Subset.antisymm (image_subset_iff.2 (Transport.mapsTo_symMap (σ := σ) hc)) fun z hz =>
        ⟨_, Transport.mapsTo_symMap_symm (σ := σ) hc hz, Φ.apply_symm_apply z⟩
    rw [← (Transport.mk_comp_eq_classMap_iff (σ := σ) ha hb (Quot.mk _ ⟨u, hu⟩) u hu hu').2 rfl]
    exact isTransverseClass_comp (intertwines_pullbackPath Φ J')
      (GenericPaths.isAlmostComplexPath_congr (fun r hr => (hE hr).symm) hac) (himg ha) (himg hb) hu
      hu' (isTransverseClass_congr_path hE.symm ht)

end FurtherTheory.FloerNaturality

end
