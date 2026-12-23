/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.TwistedModuli.ClosedImage
import Canon.Lemmas.FurtherProofs.TwistedModuli.DenseManifold
import Canon.Lemmas.FurtherProofs.TwistedModuli.Equaliser
import Canon.Lemmas.FurtherProofs.TwistedModuli.HolomorphicPoints
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorImmersion

/-!
# The moduli space of twisted representations as a variety

The tensor products with two representations embed the moduli space of flat `SU(n)`-connections with
central holonomy in a product of two moduli spaces.  If these are the spaces of complex points of
varieties, so is the moduli space.

## Main results

* `TwistedModuli.exists_twistedVariety`
-/

open CategoryTheory AlgebraicGeometry Set Matrix StatementNotions FlatConnection QuantumRep.SUn
open FurtherTheory FurtherTheory.Faithful StatementNotions.SchemePoints
open scoped Kronecker Manifold ContDiff MatrixGroups

noncomputable section

namespace TwistedModuli

variable {g n p q r s k₀ k c : ℕ} [NeZero n] [NeZero r] [NeZero s] {d : ZMod n} {d₁ : ZMod p}
  {d₂ : ZMod q} {z : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
  {z₀ : Subgroup.center (specialUnitaryGroup (Fin s) ℂ)}
  {w₁ : Subgroup.center (specialUnitaryGroup (Fin k₀) ℂ)}
  {w₂ : Subgroup.center (specialUnitaryGroup (Fin k) ℂ)}
  {w : Subgroup.center (specialUnitaryGroup (Fin c) ℂ)}
  {σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) z}
  {σ₀ : centralHolonomyVariety g (specialUnitaryGroup (Fin s) ℂ) z₀}
  {κ₁ : centralHolonomyVariety g (specialUnitaryGroup (Fin k₀) ℂ) w₁}
  {κ₂ : centralHolonomyVariety g (specialUnitaryGroup (Fin k) ℂ) w₂}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g p))) (irreducibleModuli g p d₁)]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g q))) (irreducibleModuli g q d₂)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g p)) ∞ (irreducibleModuli g p d₁)]
  [IsManifold (𝓡 (moduliDim g q)) ∞ (irreducibleModuli g q d₂)]
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {J : ∀ m : irreducibleModuli g n d,
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g n)) m}
  {J₁ : ∀ m : irreducibleModuli g p d₁,
    TangentSpace (𝓡 (moduliDim g p)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g p)) m}
  {J₂ : ∀ m : irreducibleModuli g q d₂,
    TangentSpace (𝓡 (moduliDim g q)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g q)) m}
  {S S₀ S₁ : Over (Spec (CommRingCat.of ℂ))} [IsProper S.hom] [IsProper S₀.hom] [IsSeparated S₁.hom]

omit [NeZero n] [NeZero r] [IsProper S.hom] in
/-- The tensor product with a representation, as a map to the complex points, is holomorphic. -/
theorem isHolomorphicPointAt_tensorIrreducible (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hA : IsModuliAtlas g n d) (hA₁ : IsModuliAtlas g p d₁)
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
    (hJ₁ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J₁ m)) {e : Fin n × Fin r ≃ Fin p}
    (he : kroneckerHom e (specialUnitaryCentre n d, z) = specialUnitaryCentre p d₁)
    (hσ : ∀ ρ : IrreducibleRep g n d, IsIrreducible (combine he σ ρ.1).1)
    {j : irreducibleModuli g p d₁ → analyticPoints S}
    (hj : IsComplexStructure (𝓡 (moduliDim g p)) j J₁) (m : irreducibleModuli g n d) :
    IsHolomorphicPointAt (𝓡 (moduliDim g n)) (fun m => J m)
      (fun m => j (tensorIrreducible he σ hσ m)) m := by
  have hτ := contMDiff_tensorIrreducible he σ hσ hA hA₁ (by lia)
  exact (IsHolomorphicPointAt.of_isComplexStructure hj _).comp (hτ m) fun v =>
    mfderiv_tensorIrreducible_rotation he σ hσ hh (hτ.mdifferentiable (by simp) m) (fun γ hγ =>
      (hA.contMDiffAt_toModuli (by lia) (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
      (hJ m) (hJ₁ _) v

/-- **The moduli space of twisted representations as a variety**: it is the space of complex points
of a closed subscheme of the product of two moduli spaces that are varieties, if the tensor products
with `σ₀ ⊗ σ*` and `σ ⊗ σ*` are morphisms from these varieties. -/
theorem exists_twistedVariety (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hA : IsModuliAtlas g n d)
    (hA₁ : IsModuliAtlas g p d₁) (hA₂ : IsModuliAtlas g q d₂)
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
    (hJ₁ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J₁ m))
    (hJ₂ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J₂ m))
    -- the two representations
    (hσ : IsAdjointIrreducible fun x => (σ.1 x).1) (hσ₀ : IsAdjointIrreducible fun x => (σ₀.1 x).1)
    (hr : n ^ 2 + 1 < r ^ 2) (hs : n ^ 2 + 1 < s ^ 2) (hrs : (q * s) ^ 2 + 1 < r ^ 2)
    {e : Fin n × Fin r ≃ Fin p} {e₀ : Fin n × Fin s ≃ Fin q}
    (he : kroneckerHom e (specialUnitaryCentre n d, z) = specialUnitaryCentre p d₁)
    (he₀ : kroneckerHom e₀ (specialUnitaryCentre n d, z₀) = specialUnitaryCentre q d₂)
    {e₁ : Fin s × Fin r ≃ Fin k₀} {e₂ : Fin r × Fin r ≃ Fin k} {f₁ : Fin p × Fin k₀ ≃ Fin c}
    {f₂ : Fin q × Fin k ≃ Fin c}
    (hκ₁ : ∀ x, (κ₁.1 x).1 = reindex e₁ e₁ ((σ₀.1 x).1 ⊗ₖ (σ.1 x).1.map star))
    (hκ₂ : ∀ x, (κ₂.1 x).1 = reindex e₂ e₂ ((σ.1 x).1 ⊗ₖ (σ.1 x).1.map star))
    (h₁ : kroneckerHom f₁ (specialUnitaryCentre p d₁, w₁) = w)
    (h₂ : kroneckerHom f₂ (specialUnitaryCentre q d₂, w₂) = w)
    -- the moduli spaces that are varieties, and the morphisms between them
    (Φ : analyticPoints S ≃ₜ SpecialUnitaryModuli g p d₁)
    (hΦ : IsComplexStructure (𝓡 (moduliDim g p))
      (fun m : irreducibleModuli g p d₁ => Φ.symm m.1) J₁)
    (Φ₀ : analyticPoints S₀ ≃ₜ SpecialUnitaryModuli g q d₂)
    (hΦ₀ : IsComplexStructure (𝓡 (moduliDim g q))
      (fun m : irreducibleModuli g q d₂ => Φ₀.symm m.1) J₂)
    {Φ₁ : analyticPoints S₁ → MulAction.orbitRel.Quotient
      (ConjAct (specialUnitaryGroup (Fin c) ℂ)) (centralHolonomyVariety g _ w)}
    (hΦ₁ : Function.Injective Φ₁) (f : S ⟶ S₁) (f₀ : S₀ ⟶ S₁)
    (hf : ∀ y, Φ₁ (AnalyticPoints.map f y) = combineModuli h₁ κ₁ (Φ y))
    (hf₀ : ∀ y, Φ₁ (AnalyticPoints.map f₀ y) = combineModuli h₂ κ₂ (Φ₀ y)) :
    ∃ (Z : Over (Spec (CommRingCat.of ℂ))) (μ : Z ⟶ S) (μ₀ : Z ⟶ S₀)
      (Ψ : SpecialUnitaryModuli g n d ≃ₜ analyticPoints Z), IsProper Z.hom ∧ IsIntegral Z.left ∧
        (∀ m, Φ (AnalyticPoints.map μ (Ψ m)) = combineModuli he σ m) ∧
        (∀ m, Φ₀ (AnalyticPoints.map μ₀ (Ψ m)) = combineModuli he₀ σ₀ m) ∧
        IsComplexStructure (𝓡 (moduliDim g n)) (fun m : irreducibleModuli g n d => Ψ m.1) J := by
  have : CompactSpace (SpecialUnitaryModuli g n d) := compactSpace_moduli
  obtain ⟨C, hC, hCt, hCV⟩ := hσ.exists_isClosed hr hrs he he₀ hκ₁ hκ₂ h₁ h₂
  let t (m : SpecialUnitaryModuli g n d) := Φ.symm (combineModuli he σ m)
  let t₀ (m : SpecialUnitaryModuli g n d) := Φ₀.symm (combineModuli he₀ σ₀ m)
  have ht : Continuous t := Φ.symm.continuous.comp
    (continuous_combineModuli (continuous_kroneckerHom e) he σ)
  have ht₀ : Continuous t₀ := Φ₀.symm.continuous.comp
    (continuous_combineModuli (continuous_kroneckerHom e₀) he₀ σ₀)
  have hΦt (m) : Φ (t m) = combineModuli he σ m := Φ.apply_symm_apply _
  have hΦt₀ (m) : Φ₀ (t₀ m) = combineModuli he₀ σ₀ m := Φ₀.apply_symm_apply _
  have hCt' (m) : (t m, t₀ m) ∉ Φ.prodCongr Φ₀ ⁻¹' C := fun hm => hCt m (by
    rw [← hΦt, ← hΦt₀]
    exact hm)
  have hft (m) : AnalyticPoints.map f (t m) = AnalyticPoints.map f₀ (t₀ m) := hΦ₁ (by
    rw [hf, hf₀, hΦt, hΦt₀]
    exact combineModuli_combineModuli he he₀ hκ₁ hκ₂ h₁ h₂ m)
  have hV (y y₀) (hy : AnalyticPoints.map f y = AnalyticPoints.map f₀ y₀) :
      (∃ m, t m = y ∧ t₀ m = y₀) ∨ (y, y₀) ∈ Φ.prodCongr Φ₀ ⁻¹' C := by
    refine (hCV (Φ y) (Φ₀ y₀) (by rw [← hf, ← hf₀, hy])).imp_left ?_
    rintro ⟨m, h1, h2⟩
    exact ⟨m, Φ.symm_apply_eq.2 h1, Φ₀.symm_apply_eq.2 h2⟩
  obtain ⟨P, Z, i, a, b, Ψ, hab, hi, hZ, hΨ, hΨ₀⟩ := exists_subscheme_of_pairs f f₀ ht ht₀
    (Φ.symm.injective.comp (hσ.injective_combineModuli hr he)) hft
    (hC.preimage (Φ.prodCongr Φ₀).continuous) hCt' hV
  have hσ' (ρ : IrreducibleRep g n d) := (hσ.isIrreducible_combine hr he).2 ρ.2
  have hσ₀' (ρ : IrreducibleRep g n d) := (hσ₀.isIrreducible_combine hs he₀).2 ρ.2
  have hZp : IsProper Z.hom := by
    have : IsProper a.left := MorphismProperty.of_isPullback hab.flip ‹IsProper S₀.hom›
    rw [← Over.w i, ← Over.w a]
    infer_instance
  have hJ' : IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Ψ m.1) J := by
    refine isComplexStructure_of_immersion
      (Ψ.isOpenEmbedding.comp isOpen_irreducibleModuli.isOpenEmbedding_subtypeVal)
      (fun m => .of_isClosedImmersion i (.of_isPullback a b hab ?_ ?_)) hΦ (i ≫ a)
      (τ := tensorIrreducible he σ hσ') (fun m => hΨ m.1)
      (contMDiff_tensorIrreducible he σ hσ' hA hA₁ (by lia))
      (injective_mfderiv_tensorIrreducible he σ hσ' hA hA₁ (by lia))
    · simp only [← map_comp, hΨ]
      exact isHolomorphicPointAt_tensorIrreducible hg hh hA hA₁ hJ hJ₁ he hσ' hΦ m
    · simp only [← map_comp, hΨ₀]
      exact isHolomorphicPointAt_tensorIrreducible hg hh hA hA₂ hJ hJ₂ he₀ hσ₀' hΦ₀ m
  have hcone : HasConeCharts g n d := LaszloCone.hasConeCharts hg (Nat.pos_of_neZero n)
  have := hcone.preconnectedSpace hg (Nat.pos_of_neZero n)
  have hdense : DenseRange fun m : irreducibleModuli g n d => Ψ m.1 :=
    Ψ.surjective.denseRange.comp hcone.dense.denseRange_val Ψ.continuous
  have := connectedSpace_moduli (d := d) hg (Nat.pos_of_neZero n)
  have : ConnectedSpace (irreducibleModuli g n d) :=
    { toNonempty := hcone.dense.nonempty.to_subtype }
  have := irreducibleSpace_of_isComplexStructure hJ' hdense
  exact ⟨Z, i ≫ a, i ≫ b, Ψ, hZp, isIntegral_of_irreducibleSpace_of_isReduced _,
    fun m => by rw [hΨ, hΦt], fun m => by rw [hΨ₀, hΦt₀], hJ'⟩

end TwistedModuli
