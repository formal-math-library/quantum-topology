/-
Compact bounds on the annihilators of the linearisation, from local systems on blocks.
-/
import Canon.Lemmas.Analysis.NahmPole.AnnihilatorEstimate
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Support
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values

/-!
# Annihilators of the linearisation

Where the linearisation reads as a system of Dirac type on a finite-dimensional inner product
space, a functional that vanishes on its range is, on the elements supported in a compact piece,
bounded by compact operators.  With such bounds on the members of a finite open cover a compact
operator bounds the norm of these functionals, as the criterion of Fredholmness asks.

## Main definitions

* `KapustinWitten.EdgeLebesgue.HasCompactBoundOn A Z S`: the bound on a piece.

## Main results

* `KapustinWitten.IsLinearisationOn.hasCompactBoundOn`: the bound from a local system.
* `KapustinWitten.EdgeLebesgue.exists_isCompactOperator_norm_le`: the bound on the norm.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}

namespace EdgeLebesgue

/-- A compact operator into `Z` bounds the functionals in `A` on the elements supported in `S`. -/
def HasCompactBoundOn (A : Submodule ℝ (StrongDual ℝ (EdgeLebesgue 𝒰 lam))) (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Set W) : Prop :=
  ∃ T : A →L[ℝ] Z, IsCompactOperator T ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : A, ∀ u : EdgeLebesgue 𝒰 lam,
    u.IsSupported S → |(ℓ : StrongDual ℝ (EdgeLebesgue 𝒰 lam)) u| ≤ C * ‖T ℓ‖ * ‖u‖

/-- **The bound on the norm.**  Compact bounds on the members of a finite open cover give a
compact operator that bounds the norm. -/
theorem exists_isCompactOperator_norm_le {A : Submodule ℝ (StrongDual ℝ (EdgeLebesgue 𝒰 lam))}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ} {S : Fin N → Set W}
    (hSo : ∀ c, IsOpen (S c)) (hScov : ∀ x, ∃ c, x ∈ S c)
    (h : ∀ c, HasCompactBoundOn A Z (S c)) :
    ∃ K : A →L[ℝ] Fin N → Z, IsCompactOperator K ∧ ∃ C : ℝ, ∀ ℓ : A, ‖ℓ‖ ≤ C * ‖K ℓ‖ := by
  classical
  choose T hT C hC hb using h
  refine ⟨∑ c, (ContinuousLinearMap.single ℝ (fun _ : Fin N => Z) c).comp (T c), ?_, ∑ c, C c,
    fun ℓ => ?_⟩
  · exact Finset.sum_induction _ (fun f : A →L[ℝ] Fin N → Z => IsCompactOperator f)
      (fun f g hf hg => hf.add hg) isCompactOperator_zero fun c _ =>
        (hT c).clm_comp (ContinuousLinearMap.single ℝ (fun _ : Fin N => Z) c)
  set K := ∑ c, (ContinuousLinearMap.single ℝ (fun _ : Fin N => Z) c).comp (T c)
  have hK : ∀ c, K ℓ c = T c ℓ := fun c => by simp [K, Finset.sum_pi_single]
  rw [Finset.sum_mul]
  refine norm_le_of_isSupported hSo hScov _ (fun c => mul_nonneg (hC c) (norm_nonneg _))
    fun c u hu => (hb c ℓ u hu).trans ?_
  rw [← hK c]
  gcongr
  · exact hC c
  · exact norm_le_pi_norm _ c

end EdgeLebesgue

variable [CompleteSpace 𝔸]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}

/-- The linearisation does not enlarge supports. -/
theorem IsLinearisationOn.isSupported (hT : IsLinearisationOn g F T) {f : EdgeSobolev 𝒰 lam}
    {K : Set W} (hf : ∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d),
      param (𝒰.chart d) z ∉ K → f.rep d z = 0) : (T f).IsSupported K := fun d => by
  filter_upwards [hT f d, hf d] with z hz hz' hK
  rw [hz, hz' hK]
  have h0 : (unweight lam (z 3) (0 : OneJet 𝔸 × OneJet 𝔸).1,
      unweight lam (z 3) (0 : OneJet 𝔸 × OneJet 𝔸).2) = (0 : OneJet 𝔸 × OneJet 𝔸) := by
    simp [unweight, Prod.ext_iff, funext_iff]
  rw [h0, linearization]
  exact smul_eq_zero_of_right _ (linearizationMap _ _ _ _).map_zero

/-- **The bound from a local system.**  Over a set `K` in the core of a chart let values on the
blocks extend to elements through a frame `N` of the values of the equations, and let each test
field on the blocks be read by an element supported in `K` whose linearisation is the system in
this frame.  If the fields orthogonal to the system have a cut-off bounded by multiples of
`ρ y`, compact operators bound the annihilators on the set where the cut-off is one. -/
theorem IsLinearisationOn.hasCompactBoundOn [FiniteDimensional ℝ 𝔸] (hT : IsLinearisationOn g F T)
    (A : Submodule ℝ (StrongDual ℝ (EdgeLebesgue 𝒰 (lam - 1)))) [CompleteSpace A]
    (hA : ∀ ℓ ∈ A, ℓ.comp T = 0) {c : Fin 𝒰.size} {S K : Set W} (hSK : S ⊆ K)
    (hKc : K ⊆ 𝒰.core c) {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] {U : Set Coord} (hU : IsOpen U) (hUR : U ⊆ 𝒰.region c)
    {N : Coord → B →L[ℝ] Target 𝔸} {N' : Coord → Target 𝔸 →L[ℝ] B} (hN'c : ContinuousOn N' U)
    {M : ℝ} (hM : 0 ≤ M) (hN'b : ∀ z ∈ U, ‖N' z‖ ≤ M)
    (hNN' : ∀ z ∈ U, ∀ v ∈ equationValues G, N z (N' z v) = v)
    (E : Lp B 2 (volume.restrict U) →L[ℝ] EdgeLebesgue 𝒰 (lam - 1))
    (hES : ∀ v, (E v).IsSupported K)
    (hEc : ∀ v, (E v).rep c =ᵐ[volume.restrict (𝒰.region c)] U.indicator fun z => N z (v z))
    {a : Fin 4 → Coord → B →L[ℝ] B} {γ : Fin 4 → Fin 4 → Coord → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : B,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * γ i j x * ⟪p, q⟫)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (γ i j) U)
    (hpos : ∀ x ∈ U, ∀ p : Fin 4 → B, p ≠ 0 → 0 < ∑ i, ∑ j, γ i j x * ⟪p i, p j⟫)
    {β : Coord → B →L[ℝ] B} (hβ : ContDiffOn ℝ ∞ β U)
    (hfield : ∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ f : EdgeSobolev 𝒰 lam,
        (∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d),
          param (𝒰.chart d) z ∉ K → f.rep d z = 0) ∧
        ∀ᵐ z ∂volume.restrict (𝒰.region c),
          linearization g F (𝒰.chart c) (𝒰.triv c) z
              (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2) =
            U.indicator (fun z => N z
              ((∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z))) z)
    {χ : Coord → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    (hSU : ∀ z ∈ 𝒰.region c, param (𝒰.chart c) z ∈ S → z ∈ U ∧ χ z = 1)
    {κ : Type*} [Fintype κ] {ρ : κ → Coord → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρs : ∀ j, HasCompactSupport (ρ j)) (hρU : ∀ j, tsupport (ρ j) ∩ {z | 0 < z 3} ⊆ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ k : Coord → B, MemLp k 2 (volume.restrict U) →
      (∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ z, ⟪(∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z),
          z 3 ^ (1 - lam) • k z⟫ = 0) →
      ∫ z in U, ‖χ z • k z‖ ^ 2 ≤ C * ∑ j, ∫ z in U, ‖(ρ j z * z 3) • k z‖ ^ 2) :
    EdgeLebesgue.HasCompactBoundOn A (κ → Lp B 2 (volume : Measure Coord)) S := by
  classical
  have hUpos : U ⊆ {z | 0 < z 3} := fun z hz => (hUR hz).2
  have hae : ∀ {p : Coord → Prop}, (∀ᵐ z ∂volume.restrict U, p z) →
      ∀ᵐ z ∂volume.restrict (𝒰.region c), z ∈ U → p z := fun {p} hp =>
    ae_restrict_of_ae ((ae_restrict_iff' hU.measurableSet).1 hp)
  have hb : ∀ i, Pi.basisFun ℝ (Fin 4) i = Pi.single i (1 : ℝ) := Pi.basisFun_apply ℝ (Fin 4)
  -- the linearisation of the element of a test field is the extension of the system
  have hrange : ∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ v : Lp B 2 (volume.restrict U), v =ᵐ[volume.restrict U] (fun z => z 3 ^ (1 - lam) •
        ((∑ i, a i z (fderiv ℝ ψ z (Pi.basisFun ℝ (Fin 4) i))) + β z (ψ z))) →
      ∀ ℓ : A, (ℓ : StrongDual ℝ (EdgeLebesgue 𝒰 (lam - 1))) (E v) = 0 := by
    intro ψ hψ hψs hψU v hv ℓ
    obtain ⟨f, hf, hfc⟩ := hfield ψ hψ hψs hψU
    have heq : T f = E v := by
      refine EdgeLebesgue.eq_of_isSupported hKc (hT.isSupported hf) (hES v) ?_
      filter_upwards [hT f c, hfc, hEc v, hae hv] with z h1 h2 h3 h4
      rw [h1, h2, h3]
      by_cases hz : z ∈ U
      · simp only [indicator_of_mem hz, h4 hz, map_smul, hb]
      · simp [indicator_of_notMem hz]
    rw [← heq]
    exact DFunLike.congr_fun (hA ℓ ℓ.2) f
  -- an element supported where the cut-off is one is an extension
  have hQ : ∀ u ∈ {u : EdgeLebesgue 𝒰 (lam - 1) | u.IsSupported S},
      ∃ v v' : Lp B 2 (volume.restrict U), ‖v‖ ≤ M * ‖u‖ ∧
        v' =ᵐ[volume.restrict U] (fun z => χ z • v z) ∧ E v' = u := by
    intro u hu
    have hu1 : MemLp (u.rep c) 2 (volume.restrict U) :=
      (Lp.memLp (u.1 c)).mono_measure (Measure.restrict_mono hUR le_rfl)
    have hm : MemLp (fun z => N' z (u.rep c z)) 2 (volume.restrict U) := by
      refine hu1.of_le_mul (c := M) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hN'c.aestronglyMeasurable hU.measurableSet).prodMk hu1.aestronglyMeasurable))
        ((ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun z hz => ?_))
      exact ((N' z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hN'b z hz) (norm_nonneg _))
    have hm' := NahmPole.integrable_norm_sq_smul (μ := volume) hχ hχs (Lp.memLp (hm.toLp _))
    refine ⟨hm.toLp _, hm'.toLp _, ?_, hm'.coeFn_toLp, ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm u.1 c : ‖u.1 c‖ ≤ ‖u‖) hM)
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
        (le_trans ?_ (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hUR le_rfl)) _))
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((ae_restrict_iff' hU.measurableSet).2
        (ae_of_all _ fun z hz => ((N' z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hN'b z hz) (norm_nonneg _)))) 2
    · refine EdgeLebesgue.eq_of_isSupported hKc (hES _) (hu.mono hSK) ?_
      filter_upwards [hEc (hm'.toLp _), hu c, (isWeightedValue_coe u.2).1 c,
        hae hm'.coeFn_toLp, hae hm.coeFn_toLp, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
        with z h1 h2 h3 h4 h5 hzR
      rw [h1]
      by_cases hzS : param (𝒰.chart c) z ∈ S
      · obtain ⟨hzU, hχ1⟩ := hSU z hzR hzS
        rw [indicator_of_mem hzU, h4 hzU, hχ1, one_smul, h5 hzU]
        exact hNN' z hzU _ h3
      · by_cases hzU : z ∈ U
        · rw [indicator_of_mem hzU, h4 hzU, h5 hzU, h2 hzS, map_zero, smul_zero, map_zero]
        · rw [indicator_of_notMem hzU, h2 hzS]
  obtain ⟨R, hR, C', hC', hbd⟩ := NahmPole.exists_compact_bound_of_range (μ := volume)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.basisFun ℝ (Fin 4)) hU
    hUpos ha hsym hγ hpos hβ (w := fun z => z 3 ^ (1 - lam))
    (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).rpow_const_of_ne fun z hz => (hUpos hz).ne')
    (fun z hz => (Real.rpow_pos_of_pos (hUpos hz) _).ne') E A
    hrange hχ hχs hρ hρs hρU hC
    (fun k hk hweak => hest k hk fun ψ h1 h2 h3 => by simpa only [hb] using hweak ψ h1 h2 h3)
    (Q := {u | u.IsSupported S}) hM hQ
  refine ⟨∑ j, (ContinuousLinearMap.single ℝ (fun _ : κ => Lp B 2 (volume : Measure Coord))
    j).comp (R j), ?_, C' * Fintype.card κ, by positivity, fun ℓ u hu => ?_⟩
  · exact Finset.sum_induction _
      (fun f : A →L[ℝ] κ → Lp B 2 (volume : Measure Coord) => IsCompactOperator f)
      (fun f g hf hg => hf.add hg) isCompactOperator_zero fun c _ =>
        (hR c).clm_comp (ContinuousLinearMap.single ℝ (fun _ : κ => Lp B 2 (volume : Measure Coord)) c)
  · refine (hbd ℓ u hu).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'
    set Φ := ∑ j, (ContinuousLinearMap.single ℝ (fun _ : κ => Lp B 2 (volume : Measure Coord))
      j).comp (R j)
    have hΦ : ∀ j, Φ ℓ j = R j ℓ := fun j => by simp [Φ, Finset.sum_pi_single]
    refine (Finset.sum_le_card_nsmul _ _ ‖Φ ℓ‖ fun j _ => ?_).trans_eq (by simp)
    rw [← hΦ j]
    exact norm_le_pi_norm _ j

end KapustinWitten

end
