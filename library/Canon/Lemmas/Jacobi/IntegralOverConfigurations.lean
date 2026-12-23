/-
Integrals over configurations: uniqueness, the zero form, one point on the flat torus.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.Integral.ModelSpace

/-!
# Integrals over the configurations of points

* `Jacobi.Diagram.IsIntegralOverConfigurations.unique`: such an integral is unique.
* `Jacobi.Diagram.isIntegralOverConfigurations_zero`: the form that vanishes has integral zero.
* `Jacobi.Diagram.isIntegralOverConfigurations_flatTorus_iff`: for one point on the flat
  three-torus with its standard orientation the integral of a form with continuous coefficient is
  the Lebesgue integral of the coefficient over the unit cube.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {m : ℕ}
  {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}

/-- An integral over configurations is unique. -/
theorem IsIntegralOverConfigurations.unique {r r' : ℝ}
    (h : IsIntegralOverConfigurations o F r) (h' : IsIntegralOverConfigurations o F r') :
    r = r' := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  rw [← (h ρ hρ).2, ← (h' ρ hρ).2]

/-- The form that vanishes has integral zero. -/
theorem isIntegralOverConfigurations_zero (hF : ∀ x u, F x u = 0) :
    IsIntegralOverConfigurations o F 0 := by
  intro ρ _
  have hi : ∀ c, weightedIntegrand o F (fun a b => ρ a b) c = fun _ => (0 : ℝ) := fun c =>
    funext fun y => by simp [weightedIntegrand, hF]
  refine ⟨fun c => ?_, ?_⟩
  · rw [hi c]
    exact MeasureTheory.integrableOn_zero
  · simp [hi]

open Manifold in
/-- For one point on the flat three-torus with its standard orientation the integral is the
integral over the unit cube. -/
theorem isIntegralOverConfigurations_flatTorus_iff
    {α : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] ℝ}
    (hα : Continuous (FlatTorus.pullback α))
    {F : (Fin 1 → FlatTorus 3) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hF : ∀ x, F x (fun a => EuclideanSpace.single a.2 1) =
      α (x 0) fun i => EuclideanSpace.single i (1 : ℝ)) (r : ℝ) :
    IsIntegralOverConfigurations (FlatTorus.orientation 3) F r ↔
      r = ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        FlatTorus.pullback α z fun i => EuclideanSpace.single i (1 : ℝ) := by
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have hvol : b.addHaar = volume := by
    rw [Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  have hsign : ∀ q, frameSign ((FlatTorus.orientation 3).toFun q) ⇑b = 1 := fun q => by
    refine if_pos ⟨b, rfl, ?_⟩
    exact (Basis.orientation_reindex _ _).trans rfl
  have hframe : ∀ (c : FlatTorus 3) (z v : EuclideanSpace ℝ (Fin 3)),
      z ∈ (extChartAt (𝓡 3) c).target →
      tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z) ((extChartAt (𝓡 3) c).symm z) v =
        v := fun c z v hz => by
    rw [FlatTorus.tangentCoordChange_eq_id ((extChartAt (𝓡 3) c).map_target hz)
      (mem_extChartAt_source _)]
    rfl
  let g : SmoothPartitionOfUnity (FlatTorus 3) (𝓡 3) (FlatTorus 3) Set.univ → FlatTorus 3 →
      EuclideanSpace ℝ (Fin 3) → ℝ := fun ρ c z =>
    ρ c (FlatTorus.proj z) * FlatTorus.pullback α z fun i => EuclideanSpace.single i (1 : ℝ)
  have hint : ∀ (ρ : SmoothPartitionOfUnity (FlatTorus 3) (𝓡 3) (FlatTorus 3) Set.univ)
      (c : Fin 1 → FlatTorus 3), ∀ y ∈ configurationChartDomain c,
      weightedIntegrand (FlatTorus.orientation 3) F (fun a b => ρ a b) c y = g ρ (c 0) (y 0) := by
    intro ρ c y hy
    have hfr : configurationChartFrame c (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
        fun a => EuclideanSpace.single a.2 1 := funext fun a => hframe _ _ _ (hy.1 a.1)
    simp only [weightedIntegrand, configurationSign, Fin.prod_univ_one, hfr, hF]
    rw [show (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) = ⇑b from funext fun i => by simp [b, finCongr], hsign, mul_one,
      FlatTorus.extChartAt_symm_apply]
    rfl
  have hmp := volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3))
  have hdom : ∀ c : Fin 1 → FlatTorus 3, configurationChartDomain c =
      MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3)) ⁻¹'
        (extChartAt (𝓡 3) (c 0)).target := fun c => by
    ext y
    simp [configurationChartDomain, Fin.forall_fin_one, Function.injective_of_subsingleton]
  have hmain : ∀ ρ : SmoothPartitionOfUnity (FlatTorus 3) (𝓡 3) (FlatTorus 3) Set.univ,
      ρ.IsSubordinate (fun c => (chartAt (EuclideanSpace ℝ (Fin 3)) c).source) →
      (∀ c : Fin 1 → FlatTorus 3, IntegrableOn (weightedIntegrand (FlatTorus.orientation 3) F
          (fun a b => ρ a b) c) (configurationChartDomain c)) ∧
        ∑ᶠ c : Fin 1 → FlatTorus 3, ∫ y in configurationChartDomain c,
          weightedIntegrand (FlatTorus.orientation 3) F (fun a b => ρ a b) c y =
        ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
          FlatTorus.pullback α z fun i => EuclideanSpace.single i (1 : ℝ) := by
    intro ρ hρ
    have hsub : ∀ c, tsupport (ρ c) ⊆ (extChartAt (𝓡 3) c).source := fun c => by
      rw [extChartAt_source]
      exact hρ c
    have hgc : ∀ c, Continuous (g ρ c) := fun c =>
      ((ρ c).contMDiff.continuous.comp FlatTorus.continuous_proj).mul
        ((continuous_eval_const _).comp hα)
    have hgi : ∀ c, IntegrableOn (g ρ c) (extChartAt (𝓡 3) c).target := fun c => by
      have hK : IsCompact (extChartAt (𝓡 3) c '' tsupport (ρ c)) :=
        (isClosed_tsupport _).isCompact.image_of_continuousOn
          ((continuousOn_extChartAt c).mono (hsub c))
      refine ((hgc c).continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
        (isOpen_extChartAt_target c).measurableSet fun z hz => ?_
      refine mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun hm => hz.2 ?_) _
      refine ⟨_, hm, ?_⟩
      rw [← FlatTorus.extChartAt_symm_apply c z]
      exact (extChartAt (𝓡 3) c).right_inv hz.1
    refine ⟨fun c => ?_, ?_⟩
    · refine IntegrableOn.congr_fun ?_ (fun y hy => (hint ρ c y hy).symm)
        (hdom c ▸ (MeasurableEquiv.funUnique _ _).measurable
          (isOpen_extChartAt_target (c 0)).measurableSet)
      rw [hdom c]
      exact (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.funUnique _ _).measurableEmbedding).2 (hgi (c 0))
    · have key := chartSum_flatTorus 3 hα b ρ.toPartitionOfUnity id hsub
      rw [← key, chartSum, hvol]
      refine (finsum_congr fun c => ?_).trans
        (finsum_comp_equiv (Equiv.funUnique (Fin 1) (FlatTorus 3)))
      rw [setIntegral_congr_fun (hdom c ▸ (MeasurableEquiv.funUnique _ _).measurable
          (isOpen_extChartAt_target (c 0)).measurableSet) (hint ρ c), hdom c]
      refine (hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique _ _).measurableEmbedding
        (g ρ (c 0)) _).trans ?_
      refine setIntegral_congr_fun (isOpen_extChartAt_target (c 0)).measurableSet fun z hz => ?_
      have e : ∀ j, tangentCoordChange (𝓡 3) (c 0) ((extChartAt (𝓡 3) (c 0)).symm z)
          ((extChartAt (𝓡 3) (c 0)).symm z) (b j) = b j := fun j => hframe _ z _ hz
      refine Eq.symm ((congrArg₂ (fun (u : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
          EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
          ρ (c 0) ((extChartAt (𝓡 3) (c 0)).symm z) *
            frameSign ((FlatTorus.orientation 3).toFun ((extChartAt (𝓡 3) (c 0)).symm z)) u *
              α ((extChartAt (𝓡 3) (c 0)).symm z) w) (funext e) (funext fun j => e _)).trans ?_)
      rw [hsign, mul_one, FlatTorus.extChartAt_symm_apply]
      simp [g, b, finCongr, FlatTorus.pullback]
      exact Or.inl rfl
  exact ⟨fun h => by
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3)
      (FlatTorus 3)
    rw [← (h ρ hρ).2, (hmain ρ hρ).2], fun h ρ hρ => h ▸ hmain ρ hρ⟩

end Jacobi.Diagram

end
