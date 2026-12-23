/-
The chain maps of stabilisations with a long neck exist and are homotopy equivalences.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StretchedMap
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# The chain maps of stabilisations

For a long neck the map `x ↦ x × {c}` is a bijection of the generators, and the map of complexes of
a regular family from the stretched path to the path of the new vertex is bijective.  So with such a
family a stabilisation has a chain map, and every one is homotopic to an isomorphism of complexes.

## Main results

* `FurtherProofs.FloerNaturality.exists_isStabilisationChainMap`: the chain map.
* `FurtherProofs.FloerNaturality.exists_isHomotopyInverse_of_isStabilisationChainMap`: the
  inverse.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.AnalyticBridge (data)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

section Inverse

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {U δ : Module.End R M} {U' δ' : Module.End R M'} {φ ψ : M →ₗ[R] M'}

/-- A map that is homotopic to a bijective chain map has a homotopy inverse. -/
theorem exists_isEquivariantHomotopyInverse_of_bijective
    (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) (hψ : Bijective ψ) :
    ∃ g, IsEquivariantHomotopyInverse U δ U' δ' φ g := by
  let e := LinearEquiv.ofBijective ψ hψ
  have hψe : ψ ∘ₗ (e.symm : M' →ₗ[R] M) = LinearMap.id := LinearMap.ext e.apply_symm_apply
  have heψ : (e.symm : M' →ₗ[R] M) ∘ₗ ψ = LinearMap.id := LinearMap.ext e.symm_apply_apply
  have hg : IsEquivariantChainMap U' δ' U δ (e.symm : M' →ₗ[R] M) := by
    have key : ∀ {A : Module.End R M} {A' : Module.End R M'}, ψ ∘ₗ A = A' ∘ₗ ψ →
        (e.symm : M' →ₗ[R] M) ∘ₗ A' = A ∘ₗ (e.symm : M' →ₗ[R] M) := fun {A A'} hA => by
      refine LinearMap.ext fun v => e.injective ?_
      have h1 := LinearMap.congr_fun hA (e.symm v)
      have h2 : ψ (e.symm v) = v := e.apply_symm_apply v
      simp only [LinearMap.comp_apply, h2] at h1
      exact (e.apply_symm_apply _).trans h1.symm
    exact ⟨key h.2.1.1, key h.2.1.2⟩
  exact ⟨_, h.1, hg, heψ ▸ h.comp_left hg, hψe ▸ h.comp_right hg⟩

end Inverse

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}

/-- The map of complexes of a regular family from a stretched path is a bijective chain map. -/
theorem exists_bijective_continuationChainMap (hlong : IsLongNeck K ε s J') {T : ℝ}
    {L : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) n'.diagram.SymProduct}
    (hL : IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
      n'.diagram.nearDiagonal n'.diagram.metric univ J' n'.path T L)
    (hreg : IsRegularStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) L) :
    ∃ c : n'.diagram.homology J' f (n'.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]] n'.floerGroup,
      InducesOnHomology (continuationChainMap n'.diagram f s L) c ∧
        Bijective (continuationChainMap n'.diagram f s L) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n'.diagram.genus + 1 - 1 := by have := hlong.1.1; omega
  obtain ⟨c, hc, hb, -⟩ := exists_bijective_of_isStripFamily (A := data n'.diagram hd) rfl
    (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) f
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd n'.isAdmissible)
    (hasStrongDomainAntichain_of_isAdmissibleFor n'.diagram hd n'.isAdmissible)
    (isLowRegular_of_isLongNeck hlong hd (by norm_num) ENNReal.ofNat_ne_top)
    (isLowRegular_vertex n' hd _) hL fun x _ y _ φ u hu => hreg.1 x.1 x.2 y.1 y.2 φ u hu
  exact ⟨c, hc, hb⟩

/-- **The chain map of a stabilisation exists**, when a regular family over the strip leads from the
stretched path to that of the new vertex. -/
theorem exists_isStabilisationChainMap (hlong : IsLongNeck K ε s J') {T : ℝ}
    {L : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) n'.diagram.SymProduct}
    (hL : IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
      n'.diagram.nearDiagonal n'.diagram.metric univ J' n'.path T L)
    (hreg : IsRegularStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) L) :
    ∃ φ, IsStabilisationChainMap n n' K ε J' φ := by
  obtain ⟨σ, ⟨-, hε, h, hp, hσ⟩, -⟩ := existsUnique_isStabilisationMap_of_isLongNeck n hlong
  obtain ⟨c, hc, -⟩ := exists_bijective_continuationChainMap hlong hL hreg
  exact ⟨_, hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg,
    (IsEquivariantChainMap.comp ⟨hc.2.1, hc.1⟩ ⟨hσ.2.1, hσ.1⟩).homotopic⟩

/-- **The chain map of a stabilisation with a long neck has a homotopy inverse.** -/
theorem exists_isHomotopyInverse_of_isStabilisationChainMap (hlong : IsLongNeck K ε s J')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K ε J' φ) :
    ∃ ψ, n.IsHomotopyInverse n' φ ψ := by
  obtain ⟨hε, h, ψ, σ, hp, rfl, -, T, L, hL, hreg, hhom⟩ := hφ
  obtain ⟨-, -, hb⟩ := exists_bijective_continuationChainMap hlong hL hreg
  refine exists_isEquivariantHomotopyInverse_of_bijective hhom
    (Bijective.comp (f := levelMap _ f.levels) hb ?_)
  obtain ⟨e₀, he₀⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  let e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s := e₀.subtypeEquiv fun x =>
    CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
  rw [levelMap_pointCoefficient_equiv e fun x y => (he₀ x.1 y.1).trans
    ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩]
  convert (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
    (e.prodCongr (Equiv.refl f.levels))).bijective using 1
  funext v
  simp [Finsupp.equivMapDomain_eq_mapDomain]

end FurtherProofs.FloerNaturality

end
