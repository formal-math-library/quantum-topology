/-
Chains that represent the fundamental class of an oriented manifold along its compact subsets, and
the pairings of cohomology groups that they give.
-/
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.Checks.FundamentalOrientation
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue
import Canon.Lemmas.Export.LocalDegreeFundamental
import Canon.Lemmas.Links3.AlgebraicTopology.CompactSupport
import Canon.Lemmas.RelativeCohomology.StepClass
import Canon.Lemmas.TopManifold.OrientationTransport
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Fundamental chains and the cup product

Along a compact subset `K` of an oriented manifold `M` there is a chain that represents the
fundamental class: its boundary lies in the complement of `K`, and at the points of `K` it has the
classes that the orientation prescribes.  Two such chains are homologous modulo the complement of
`K`. A chain whose boundary lies in the complement of `K` gives a pairing of `H^p(M; R)` with
`H^q(M, M ∖ K; R)`.

## Main definitions and results

* `Published3.CompactSupport.exists_chain`: existence of the chains.
* `Published3.CompactSupport.homologousRel_of_class_eq`: their uniqueness.
* `Published3.CompactSupport.relativeCupPairing`: the pairing of a chain.
* `Published3.CompactSupport.cupValue_eq_of_homologousRel`: homologous chains give the same pairing.
* `Published3.CompactSupport.isUnit_cupValue_line`: a value on the line.
-/

open AlgebraicTopology CategoryTheory Set Simplicial TopManifold TopologicalSpace
open scoped Topology

universe u v

noncomputable section

namespace Published3.CompactSupport

variable {M : Type u} [TopologicalSpace M]

section Chains

variable {n : ℕ} {K : Set M}

/-- Along a compact subset of an oriented manifold of positive dimension there is a chain that
represents the fundamental class. -/
theorem exists_chain [T2Space M] [NeZero n]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ : ROrientation ℤ n M) (hK : IsCompact K) :
    ∃ z : singularChain M n, singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1) ∧
      ∀ x ∈ K, relChainClass {x}ᶜ n z = (μ.toFun x).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have := Export.regularSpace_of_charts hM
  obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact
    (fun A hA => Export.isDetectedAlong_of_charts hM hA) hK (fun x _ => (μ.toFun x).val)
    (fun x _ => by
      obtain ⟨U, hU, hxU, w, -, hw⟩ := μ.locally_consistent x
      obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      exact ⟨A, hA, hAc, (homologyAlong.restrict ℤ hAU _).hom w, fun y hy _ =>
        (homologyAlong.restrict_restrict ℤ _ _ _ _).trans (hw y (hAU hy))⟩)
  obtain ⟨z, hz, h⟩ := exists_relChainClass_eq Kᶜ d α
  refine ⟨z, hz, fun x hx => ?_⟩
  have h1 := restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hx) hz
  rw [h] at h1
  exact h1.symm.trans (hα x hx)

/-- Two chains with boundary in the complement of a compact subset `K` of a manifold and with the
same classes at the points of `K` are homologous modulo the complement of `K`. -/
theorem homologousRel_of_class_eq [T2Space M] [NeZero n]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hK : IsCompact K) {z z' : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1))
    (hz' : singularChainBoundary M n z' ∈ singularChainsIn M Kᶜ (n - 1))
    (h : ∀ x ∈ K, relChainClass {x}ᶜ n z = relChainClass {x}ᶜ n z') : HomologousRel Kᶜ z z' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine homologousRel_of_relChainClass_eq hz hz'
    (sub_eq_zero.1 (Export.isDetectedAlong_of_charts hM hK _ fun x hx => ?_))
  have h1 := restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hx) hz
  have h2 := restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hx) hz'
  rw [h x hx] at h1
  rw [map_sub, sub_eq_zero]
  exact h1.trans h2.symm

/-- A fundamental cycle of a closed oriented smooth manifold represents at every point the class
that the orientation of its fundamental class prescribes. -/
theorem relChainClass_eq_of_isFundamentalCycle {Y : BordismB.ClosedOrientedManifold n}
    {z : singularChain Y.carrier n} (hz : Manifold.IsFundamentalCycle Y.orientation z)
    {μ : ROrientation ℤ n Y.carrier}
    (hμ : Export.Manifold.IsFundamentalClass μ Y.fundamentalClass) (K : Set Y.carrier) :
    singularChainBoundary Y.carrier n z ∈ singularChainsIn Y.carrier Kᶜ (n - 1) ∧
      ∀ x ∈ K, relChainClass {x}ᶜ n z = (μ.toFun x).val := by
  refine ⟨?_, fun x _ =>
    (Checks.FundamentalOrientation.isFundamentalClass_iff_relChainClass Y hz μ).1 hμ x⟩
  rw [hz.boundary_eq_zero]
  exact Submodule.zero_mem _

end Chains

variable {R : Type v} [CommRing R] {p q : ℕ}

/-- The value of a cup product of cochains on the chain `z`, as a bilinear map. -/
def cupValue (R : Type v) [CommRing R] (z : singularChain M (p + q)) :
    singularCochain M R p →ₗ[R] singularCochain M R q →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun φ ψ => Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ ψ) z)
    (fun φ φ' ψ => by
      rw [map_add, LinearMap.add_apply]
      exact linearCombination_add_cochain _ _ z)
    (fun r φ ψ => by
      rw [map_smul, LinearMap.smul_apply]
      exact linearCombination_smul_cochain r _ z)
    (fun φ ψ ψ' => by
      rw [map_add]
      exact linearCombination_add_cochain _ _ z)
    (fun r φ ψ => by
      rw [map_smul]
      exact linearCombination_smul_cochain r _ z)

/-- A cochain relative to `S` vanishes on the simplices in `S`. -/
theorem isVanishingOn_of_mem {S : Set M} {ψ : singularCochain M R q}
    (hψ : ψ ∈ relativeCochains R M R S q) : IsVanishingOn ψ S :=
  mem_relativeCochains_iff_forall.1 hψ

variable {K : Set M} {z : singularChain M (p + q)}

/-- On a chain whose boundary lies in the complement of `K` the product of a coboundary and a
cocycle with support in `K` has the value zero. -/
theorem cupValue_eq_zero_left
    (hz : singularChainBoundary M (p + q) z ∈ singularChainsIn M Kᶜ (p + q - 1))
    {φ : singularCochain M R p} (hφ : φ ∈ singularCoboundariesB R M R p)
    {ψ : singularCochain M R q} (hψ : ψ ∈ relativeCocycles R M R Kᶜ q) : cupValue R z φ ψ = 0 := by
  cases p with
  | zero => rw [(Submodule.mem_bot R).1 hφ, map_zero, LinearMap.zero_apply]
  | succ p' =>
    obtain ⟨φ, rfl⟩ := hφ
    have h := linearCombination_cochainCupAux_boundary (LinearMap.mul R R)
      (show p' + 1 + q = p' + q + 1 by omega) φ ψ z
    rw [((isVanishingOn_of_mem hψ.1).cochainCupAux_right _ _ _ _).linearCombination_eq_zero hz,
      LinearMap.mem_ker.1 hψ.2, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h
    exact h.symm

/-- On a chain whose boundary lies in the complement of `K` the product of a cocycle and the
coboundary of a cochain with support in `K` has the value zero. -/
theorem cupValue_eq_zero_right
    (hz : singularChainBoundary M (p + q) z ∈ singularChainsIn M Kᶜ (p + q - 1))
    {φ : singularCochain M R p} (hφ : φ ∈ singularCocyclesB R M R p)
    {ψ : singularCochain M R q} (hψ : ψ ∈ relativeCoboundaries R M R Kᶜ q) :
    cupValue R z φ ψ = 0 := by
  cases q with
  | zero => rw [(Submodule.mem_bot R).1 hψ, map_zero]
  | succ q' =>
    obtain ⟨ψ, hψ, rfl⟩ := hψ
    have h := linearCombination_cochainCupAux_boundary (LinearMap.mul R R)
      (show p + (q' + 1) = p + q' + 1 from rfl) φ ψ z
    rw [((isVanishingOn_of_mem hψ).cochainCupAux_right _ _ _ _).linearCombination_eq_zero hz,
      LinearMap.mem_ker.1 hφ, map_zero, LinearMap.zero_apply, linearCombination_zero_cochain,
      zero_add] at h
    rcases neg_one_pow_eq_or ℤ p with h1 | h1
    · rw [h1, one_smul] at h
      exact h.symm
    · rw [h1, neg_one_smul, eq_comm, neg_eq_zero] at h
      exact h

/-- The pairing `(a, b) ↦ ⟨a ∪ b, z⟩` of `H^p(M; R)` with `H^q(M, M ∖ K; R)`, for a chain `z` whose
boundary lies in the complement of `K`. -/
def relativeCupPairing (R : Type v) [CommRing R]
    (hz : singularChainBoundary M (p + q) z ∈ singularChainsIn M Kᶜ (p + q - 1)) :
    singularCohomologyB R M R p →ₗ[R] relativeCohomology R M R Kᶜ q →ₗ[R] R :=
  LinearMap.liftQ₂ _ _
    ((cupValue R z).compl₁₂ (singularCocyclesB R M R p).subtype
      (relativeCocycles R M R Kᶜ q).subtype)
    (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupValue_eq_zero_left hz hφ ψ.2))
    (fun _ hψ => LinearMap.mem_ker.2 (LinearMap.ext fun φ => cupValue_eq_zero_right hz φ.2 hψ))

/-- Homologous chains modulo the complement of `K` give the same values to the products of cocycles
the second of which has support in `K`. -/
theorem cupValue_eq_of_homologousRel {z' : singularChain M (p + q)} (h : HomologousRel Kᶜ z z')
    {φ : singularCochain M R p} (hφ : φ ∈ singularCocyclesB R M R p)
    {ψ : singularCochain M R q} (hψ : ψ ∈ relativeCocycles R M R Kᶜ q) :
    cupValue R z φ ψ = cupValue R z' φ ψ := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h := linearCombination_cochainCupAux_boundary (LinearMap.mul R R)
    (show p + q + 1 = p + q + 1 from rfl) φ ψ w
  rw [LinearMap.mem_ker.1 hφ, LinearMap.mem_ker.1 hψ.2, map_zero, map_zero, LinearMap.zero_apply,
    linearCombination_zero_cochain, smul_zero, add_zero, hw, map_sub, map_sub, sub_eq_zero] at h
  exact (sub_eq_zero.1 (h.trans (((isVanishingOn_of_mem hψ.1).cochainCupAux_right
    (LinearMap.mul R R) p (p + q) φ).linearCombination_eq_zero hu))).symm

section Line

/-- The coordinate of the line. -/
def coordinate (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- The coordinate is continuous. -/
theorem continuous_coordinate : Continuous coordinate := by
  unfold coordinate
  fun_prop

/-- The coordinate has no zero off the origin. -/
theorem coordinate_ne_zero :
    ∀ x ∈ (({0} : Compacts (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))ᶜ,
      coordinate x ≠ 0 := by
  intro x hx h
  refine hx ?_
  ext i
  rw [Subsingleton.elim i 0]
  exact h

/-- Some chain with boundary off the origin has the value `1` on the product of `1` and the
coboundary of the step at the origin. -/
theorem exists_cupValue_line : ∃ σ : singularChain (EuclideanSpace ℝ (Fin 1)) (0 + 1),
    singularChainBoundary _ (0 + 1) σ ∈
      singularChainsIn _ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) (0 + 1 - 1) ∧
    cupValue (p := 0) (q := 1) ℤ σ (fun _ => 1)
      (singularCoboundary ℤ _ ℤ 0 (stepCochain ℤ coordinate)) = 1 := by
  have hne : ∀ t : ℝ, t ≠ 0 → EuclideanSpace.single (0 : Fin 1) t ∈
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := fun t ht h => ht (by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (mem_singleton_iff.1 h))
  let γ : Path (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) (EuclideanSpace.single 0 1) :=
    PathConnectedSpace.somePath _ _
  refine ⟨Finsupp.single (SingularSimplex.ofPath γ) 1, ?_, ?_⟩
  · rw [singularChainBoundary_single_ofPath]
    exact Submodule.sub_mem _
      (single_mem_singularChainsIn_of_forall_mem _ (fun _ => hne 1 one_ne_zero) 1)
      (single_mem_singularChainsIn_of_forall_mem _ (fun _ => hne (-1) (by norm_num)) 1)
  · refine (Finsupp.linearCombination_single ℤ _ _).trans ?_
    rw [one_smul, cochainCup_const_left]
    refine (one_mul _).trans ((singularCoboundary_zero_ofPath _ γ).trans ?_)
    rw [stepCochain_vertexAt, stepCochain_vertexAt]
    simp [coordinate]

/-- On a chain that represents the fundamental class of the line along the origin the product of `1`
and the coboundary of the step at the origin has the value `1` or `-1`. -/
theorem isUnit_cupValue_line {z : singularChain (EuclideanSpace ℝ (Fin 1)) (0 + 1)}
    {μ : ROrientation ℤ (0 + 1) (EuclideanSpace ℝ (Fin 1))}
    (hz : singularChainBoundary _ (0 + 1) z ∈
      singularChainsIn _ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) (0 + 1 - 1))
    (hzμ : relChainClass {0}ᶜ (0 + 1) z = (μ.toFun 0).val) :
    IsUnit (cupValue (p := 0) (q := 1) ℤ z (fun _ => 1)
      (singularCoboundary ℤ _ ℤ 0 (stepCochain ℤ coordinate))) := by
  obtain ⟨σ, hσ, hσ1⟩ := exists_cupValue_line
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
    ((μ.toFun 0).span_eq_top.symm ▸ Submodule.mem_top : relChainClass {0}ᶜ (0 + 1) σ ∈
      Submodule.span ℤ {(μ.toFun 0).val})
  have hk' : relChainClass {0}ᶜ (0 + 1) (k • z) = relChainClass {0}ᶜ (0 + 1) σ :=
    (relChainClass_zsmul hz k).trans ((congrArg (k • ·) hzμ).trans
      ((int_smul_eq_zsmul _ _ _).symm.trans hk))
  have h2 : HomologousRel ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ (k • z) σ :=
    homologousRel_of_class_eq (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
      isCompact_singleton (by rw [map_zsmul]; exact Submodule.smul_mem _ k hz) hσ
      fun x hx => by rw [mem_singleton_iff.1 hx, hk']
  have h3 := cupValue_eq_of_homologousRel h2 (const_mem_singularCocycles_zero (R := ℤ) 1)
    (singularCoboundary_stepCochain_mem ℤ continuous_coordinate coordinate_ne_zero)
  rw [hσ1] at h3
  refine IsUnit.of_mul_eq_one k ?_
  rw [mul_comm]
  exact ((map_smul (Finsupp.linearCombination ℤ _) k z).symm).trans h3

end Line

end Published3.CompactSupport
