/-
Test fields in a frame and the two kinds of bounds on annihilators in the coordinate space.
-/
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Local
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Annihilators in a frame

When a frame of pairs of one-forms turns the linearisation into a system, the readings of the
test fields have the system for their linearisation.  The fields orthogonal to the system have
cut-off multiples bounded by multiples `ρ y`: trivially away from `y = 0`, and in a collar by the
collar inequality for the formal adjoint.

## Main results

* `KapustinWitten.exists_field_of_frame`: the linearisation of a test field in a frame.
* `KapustinWitten.exists_collar_annihilator_bound`: the bound in a collar.
* `KapustinWitten.exists_interior_annihilator_bound`: the bound away from `y = 0`.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- The tangential and the normal coordinate vectors as a basis. -/
def collarBasis : Module.Basis (Option (Fin 3)) ℝ Coord :=
  (Pi.basisFun ℝ (Fin 4)).reindex finSuccEquivLast

theorem collarBasis_none : collarBasis none = Pi.single 3 1 := by
  rw [collarBasis, Module.Basis.reindex_apply, Pi.basisFun_apply]
  rfl

theorem collarBasis_some (i : Fin 3) : collarBasis (some i) = Pi.single i.castSucc 1 := by
  rw [collarBasis, Module.Basis.reindex_apply, finSuccEquivLast_symm_some, Pi.basisFun_apply]

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]

/-- **The bound in a collar**, in the form the annihilators of the linearisation need: for
`|λ - 1/2| < m`, if `y ^ (1 - λ) k` is orthogonal to a system with pole `A` near `y = 0`, then
`χ k` is bounded by the multiples of `y k` by the derivatives of `χ`. -/
theorem exists_collar_annihilator_bound {A : B →L[ℝ] B} {a : Fin 3 → Coord → B →L[ℝ] B}
    {G : Fin 3 → Fin 3 → Coord → ℝ} {m : ℝ}
    (h : NahmPole.PoleData (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (Pi.single 3 1) (fun i => Pi.single i.castSucc 1) A a G m)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) {K : Set Coord}
    (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : Fin 3 → B, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam - 1 / 2| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (O : Set Coord) (χ : Coord → ℝ) (b : Coord → B →L[ℝ] B)
        (a' : Fin 4 → Coord → B →L[ℝ] B) (β : Coord → B →L[ℝ] B),
        IsOpen O → O ⊆ K → ContDiff ℝ ∞ χ → tsupport χ ⊆ O → (∀ z ∈ tsupport χ, z 3 ≤ δ) →
        ContDiffOn ℝ ∞ b (O ∩ {z | 0 < z 3}) →
        (∀ z ∈ O ∩ {z | 0 < z 3}, ‖b z‖ ≤ η * (z 3)⁻¹ ∧
          a' 3 z = ContinuousLinearMap.id ℝ B ∧ (∀ i : Fin 3, a' i.castSucc z = a i z) ∧
          β z = (z 3)⁻¹ • A + b z) →
        ∀ k : Coord → B, MemLp k 2 (volume.restrict (O ∩ {z | 0 < z 3})) →
          (∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ O ∩ {z | 0 < z 3} →
            ∫ z, ⟪(∑ i, a' i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z),
              z 3 ^ (1 - lam) • k z⟫ = 0) →
          ∫ z in O ∩ {z | 0 < z 3}, ‖χ z • k z‖ ^ 2 ≤
            C * ∑ i, ∫ z in O ∩ {z | 0 < z 3},
              ‖(fderiv ℝ χ z (collarBasis i) * z 3) • k z‖ ^ 2 := by
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ := h.exists_annihilator_bound (μ := volume) ha hG collarBasis
    collarBasis_none collarBasis_some hK hc hpos hlam
  refine ⟨δ, hδ, η, hη, C, hC, fun O χ b a' β hO hOK hχ hχO hχδ hb hat k hk hweak => ?_⟩
  refine hest O χ b k hO hOK hχ hχO hχδ hb (fun z hz => (hat z hz).1) hk fun ψ hψ hψs hψU => ?_
  rw [← hweak ψ hψ hψs hψU]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [show (1 / 2 : ℝ) - (lam - 1 / 2) = 1 - lam by ring]
  refine congrArg₂ (fun p q : B => ⟪p, q⟫) ?_ rfl
  by_cases hz : z ∈ tsupport ψ
  · obtain ⟨-, h3, hi, hβ⟩ := hat z (hψU hz)
    rw [Fin.sum_univ_castSucc, show (Fin.last 3 : Fin 4) = 3 from rfl, h3, hβ]
    simp only [hi, NahmPole.poleSystem, ContinuousLinearMap.id_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply]
    abel
  · simp [NahmPole.poleSystem, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

omit [FiniteDimensional ℝ B] in
/-- **The bound away from `y = 0`**: a cut-off supported in an open set of `0 < y` is `y` times a
smooth function with compact support there. -/
theorem exists_interior_annihilator_bound {U : Set Coord} (hU : IsOpen U) {χ : Coord → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hUpos : U ⊆ {z | 0 < z 3}) :
    ∃ ρ : Coord → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ∩ {z | 0 < z 3} ⊆ U ∧
      ∀ (k : Coord → B), ∫ z in U, ‖χ z • k z‖ ^ 2 ≤
        1 * ∑ _i : Option (Fin 3), ∫ z in U, ‖(ρ z * z 3) • k z‖ ^ 2 := by
  have hρ : ContDiff ℝ ∞ fun z => χ z • (z 3)⁻¹ :=
    DiracSystem.contDiff_smul_of_contDiffOn hU hχ hχU
      ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => (hUpos hz).ne')
  refine ⟨_, hρ, hχs.smul_right, inter_subset_left.trans ((tsupport_smul_subset_left _ _).trans hχU),
    fun k => ?_⟩
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun _ : Option (Fin 3) =>
    ∫ z in U, ‖(χ z • (z 3)⁻¹ * z 3) • k z‖ ^ 2) (fun i _ => setIntegral_nonneg hU.measurableSet
      fun z _ => sq_nonneg _) (Finset.mem_univ none))
  refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
  simp only [smul_eq_mul, mul_assoc, inv_mul_cancel₀ (show (0 : ℝ) < z 3 from hUpos hz).ne',
    mul_one]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}

omit [FiniteDimensional ℝ B] in
/-- **The linearisation of a test field in a frame.**  If pairs of smooth one-forms with compact
support in a region and values in the Lie algebra are read by elements supported in `K`, and the
frame `M` turns the linearisation into a system with frame `N` of the values, the element of
`M ψ` has the system at `ψ` for its linearisation. -/
theorem exists_field_of_frame {c : Fin 𝒰.size} {K : Set W} {U : Set Coord} (hU : IsOpen U)
    {M : Coord → B →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hM : ContDiffOn ℝ ∞ M U) (hMG : ∀ z ∈ U, ∀ x, M z x ∈ fieldValues G)
    {N : Coord → B →L[ℝ] Target 𝔸} {a : Fin 4 → Coord → B →L[ℝ] B} {β : Coord → B →L[ℝ] B}
    (hsys : ∀ z ∈ U, ∀ (w : B) (dw : Fin 4 → B),
      linearization g F (𝒰.chart c) (𝒰.triv c) z
          (((M z w).1, fun μ => (M z (dw μ) + fderiv ℝ M z (Pi.single μ 1) w).1),
            ((M z w).2, fun μ => (M z (dw μ) + fderiv ℝ M z (Pi.single μ 1) w).2)) =
        N z ((∑ i, a i z (dw i)) + β z w))
    (hext : ∀ η : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ z, η z ∈ fieldValues G) →
      ∃ f : EdgeSobolev 𝒰 lam,
        (∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d),
          param (𝒰.chart d) z ∉ K → f.rep d z = 0) ∧
        ∀ᵐ z ∂volume.restrict (𝒰.region c),
          (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2) =
            (jet (fun y => (η y).1) z, jet (fun y => (η y).2) z))
    {ψ : Coord → B} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∃ f : EdgeSobolev 𝒰 lam,
      (∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d),
        param (𝒰.chart d) z ∉ K → f.rep d z = 0) ∧
      ∀ᵐ z ∂volume.restrict (𝒰.region c),
        linearization g F (𝒰.chart c) (𝒰.triv c) z
            (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2) =
          U.indicator (fun z => N z
            ((∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z))) z := by
  set η : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun z => M z (ψ z)
  have h0 : ∀ z ∉ tsupport ψ, η z = 0 := fun z hz => by
    simp [η, image_eq_zero_of_notMem_tsupport hz]
  have hts : tsupport η ⊆ tsupport ψ := closure_minimal (fun z hz => by
    by_contra h'
    exact hz (h0 z h')) (isClosed_tsupport ψ)
  have hη : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · exact (hM.clm_apply hψ.contDiffOn).contDiffAt (hU.mem_nhds hz)
    · refine (contDiffAt_const (c := (0 : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)))).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hz (hψU h)) h0
  have hηG : ∀ z, η z ∈ fieldValues G := fun z => by
    by_cases hz : z ∈ tsupport ψ
    · exact hMG z (hψU hz) _
    · rw [h0 z hz]
      exact fun ν => ⟨zero_mem _, zero_mem _⟩
  obtain ⟨f, hf, hfc⟩ :=
    hext η hη (HasCompactSupport.intro hψs h0) (hts.trans hψU) hηG
  refine ⟨f, hf, ?_⟩
  filter_upwards [hfc] with z hz
  rw [hz]
  by_cases hzU : z ∈ U
  · have hd : HasFDerivAt η ((M z).comp (fderiv ℝ ψ z) + (fderiv ℝ M z).flip (ψ z)) z :=
      ((hM.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzU)).hasFDerivAt.clm_apply
        (hψ.differentiable (by simp) z).hasFDerivAt
    have hν : ∀ (L : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸) μ,
        fderiv ℝ (fun y => L (η y)) z (Pi.single μ 1) =
          L (M z (fderiv ℝ ψ z (Pi.single μ 1)) + fderiv ℝ M z (Pi.single μ 1) (ψ z)) := fun L μ => by
      rw [show (fun y => L (η y)) = L ∘ η from rfl, (L.hasFDerivAt.comp z hd).fderiv]
      simp
    rw [indicator_of_mem hzU, ← hsys z hzU]
    refine congrArg _ (Prod.ext (Prod.ext rfl (funext₂ fun μ ν => ?_))
      (Prod.ext rfl (funext₂ fun μ ν => ?_)))
    · exact hν ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
        (ContinuousLinearMap.fst ℝ _ _)) μ
    · exact hν ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
        (ContinuousLinearMap.snd ℝ _ _)) μ
  · have hz' : η =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hzU (hψU h)) h0
    have hj : (jet (fun y => (η y).1) z, jet (fun y => (η y).2) z) =
        (0 : OneJet 𝔸 × OneJet 𝔸) := by
      refine Prod.ext (Prod.ext ?_ (funext₂ fun μ ν => ?_)) (Prod.ext ?_ (funext₂ fun μ ν => ?_))
      · simp [jet, hz'.eq_of_nhds]
      · show fderiv ℝ (fun y => (η y).1 ν) z (Pi.single μ 1) = 0
        have he : (fun y => (η y).1 ν) =ᶠ[𝓝 z] fun _ => (0 : 𝔸) :=
          hz'.mono fun y hy => by simp only [hy]; rfl
        rw [he.fderiv_eq]
        simp
      · simp [jet, hz'.eq_of_nhds]
      · show fderiv ℝ (fun y => (η y).2 ν) z (Pi.single μ 1) = 0
        have he : (fun y => (η y).2 ν) =ᶠ[𝓝 z] fun _ => (0 : 𝔸) :=
          hz'.mono fun y hy => by simp only [hy]; rfl
        rw [he.fderiv_eq]
        simp
    rw [indicator_of_notMem hzU, hj]
    exact (linearizationMap _ _ _ _).map_zero

end KapustinWitten

end
