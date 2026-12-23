/-
Homogeneous quasi-Hamiltonian spaces: conjugacy classes.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Fusion
import Canon.Lemmas.Manifold.SubmersionDescent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Conjugacy classes

A homogeneous space of `G` with an equivariant immersion `Φ` into `G`, such as a conjugacy class,
carries exactly one two-form with the values `(1/2) ((Ad (Φ x) ξ, η) - (Ad (Φ x) η, ξ))` on
generating fields, and this form makes it a quasi-Hamiltonian space.

## Main results

* `ContinuousAlternatingMap.exists_toBilin_eq`: alternating bilinear maps are two-forms.
* `LieGroup.surjective_mfderiv_orbitMap_of_surjective`: an orbit map is a submersion.
* `LieGroup.exists_isQuasiHamiltonian_of_homogeneous`: the two-form of a conjugacy class.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace ContinuousAlternatingMap

/-- An alternating bilinear map on a finite-dimensional space is the bilinear map of a two-form. -/
theorem exists_toBilin_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hb : b.IsAlt) :
    ∃ s : V [⋀^Fin 2]→L[ℝ] ℝ, s.toBilin = b := by
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ b)
  let one : V [⋀^Fin 1]→L[ℝ] V :=
    ofSubsingleton ℝ V V (0 : Fin 1) (ContinuousLinearMap.id ℝ V)
  refine ⟨(2 : ℝ)⁻¹ • Manifold.wedgeOneAt B one one,
    LinearMap.ext fun u => LinearMap.ext fun w => ?_⟩
  have h : Manifold.wedgeOneAt B one one ![u, w] = b u w - b w u :=
    alternatizeUncurryFin_wedge_apply_one (E := V) B one one u w
  show (2 : ℝ)⁻¹ * Manifold.wedgeOneAt B one one ![u, w] = _
  rw [h, ← hb.neg u w]
  ring

end ContinuousAlternatingMap

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]

/-- If the generating fields span the tangent spaces, every orbit map is a submersion. -/
theorem surjective_mfderiv_orbitMap_of_surjective
    (hsurj : ∀ x, Surjective (infinitesimalAt (G := G) I J (M := M) x)) (x : M) (g : G) :
    Surjective (mfderiv I J (fun k : G => k • x) g) := fun u => by
  obtain ⟨ξ, hξ⟩ := hsurj (g • x) u
  refine ⟨mfderiv I I (fun h : G => h * g) 1 ξ, (mfderiv_orbitMap_apply (J := J) x g _).trans ?_⟩
  have h := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => h * g⁻¹)
    (f := fun h : G => h * g) 1 (mdifferentiableAt_mul_const g⁻¹ g)
    (mdifferentiableAt_mul_const g 1) (one_mul g) ξ
  rw [show (fun h : G => h * g⁻¹) ∘ (fun h : G => h * g) = id from
    funext fun h => mul_inv_cancel_right h g, mfderiv_id] at h
  exact (congrArg (fun z : E => generatingVectorField (G := G) I J z (g • x)) h.symm).trans hξ

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [IsManifold J ∞ M]

/-- **Conjugacy classes.** A transitive space with an equivariant immersion into the group carries
exactly one two-form with the values `(1/2) ((Ad (Φ x) ξ, η) - (Ad (Φ x) η, ξ))` on generating
fields, and it is quasi-Hamiltonian with that map as moment map. -/
theorem exists_isQuasiHamiltonian_of_homogeneous (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {Φ : M → G} (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinj : ∀ x, Injective (mfderiv J I Φ x))
    (hsurj : ∀ x, Surjective (infinitesimalAt (G := G) I J (M := M) x)) (x₀ : M)
    (htrans : Surjective fun g : G => g • x₀) :
    ∃ σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x (ξ η : GroupLieAlgebra I G),
        σ x ![generatingVectorField I J ξ x, generatingVectorField I J η x] =
        1 / 2 * (m.bilin (adjointEquiv I (Φ x) ξ) η - m.bilin (adjointEquiv I (Φ x) η) ξ)) ∧
      (∀ σ' : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ x (ξ η : GroupLieAlgebra I G),
          σ' x ![generatingVectorField I J ξ x, generatingVectorField I J η x] =
          1 / 2 * (m.bilin (adjointEquiv I (Φ x) ξ) η - m.bilin (adjointEquiv I (Φ x) η) ξ)) →
        σ' = σ) ∧
      IsQuasiHamiltonian J m σ Φ := by
  have hΦd : ∀ x, MDifferentiableAt J I Φ x := fun x => (hΦ x).mdifferentiableAt (by simp)
  have hv : ∀ (x : M) (ξ : E), momentDeriv I J Φ x (infinitesimalAt (G := G) I J x ξ) =
      (adjointEquiv I (Φ x)).symm ξ - ξ := fun x =>
    momentDeriv_infinitesimalAt (hΦd x) fun g => heq g x
  have hex : ∀ x : M, ∃ s : TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ, ∀ ξ η : E,
      s.toBilin (infinitesimalAt (G := G) I J x ξ) (infinitesimalAt (G := G) I J x η) =
        2⁻¹ * (m.bilin (adjointEquiv I (Φ x) ξ) η - m.bilin (adjointEquiv I (Φ x) η) ξ) :=
    fun x => by
      obtain ⟨b, ⟨hb, hb'⟩, -⟩ := QuasiHamiltonian.existsUnique_skew_form m.bilin_comm
        (m.bilin_adjointEquiv (Φ x)) (hsurj x) (hv x)
      obtain ⟨s, hs⟩ := ContinuousAlternatingMap.exists_toBilin_eq (V := F) b hb
      exact ⟨s, fun ξ η => (LinearMap.congr_fun₂ hs _ _).trans (hb' ξ η)⟩
  choose σ hσ using hex
  have hval : ∀ x (ξ η : GroupLieAlgebra I G),
      σ x ![generatingVectorField I J ξ x, generatingVectorField I J η x] =
      1 / 2 * (m.bilin (adjointEquiv I (Φ x) ξ) η - m.bilin (adjointEquiv I (Φ x) η) ξ) :=
    fun x ξ η => (hσ x ξ η).trans (by rw [one_div])
  refine ⟨σ, hval, fun σ' h' => eq_of_toBilin_eq fun x u w => ?_, ?_⟩
  · obtain ⟨ξ, rfl⟩ := hsurj x u
    obtain ⟨η, rfl⟩ := hsurj x w
    exact (h' x ξ η).trans (hval x ξ η).symm
  -- the pull-back along an orbit map
  set c := Φ x₀ with hc
  let π : G → M := fun g => g • x₀
  have hπ : ContMDiff I J ∞ π := contMDiff_id.smul (I := I) contMDiff_const
  have hdπ : ∀ g, Surjective (mfderiv I J π g) :=
    surjective_mfderiv_orbitMap_of_surjective hsurj x₀
  let ρ : (g : G) → TangentSpace I g [⋀^Fin 2]→L[ℝ] ℝ := (1 / 2 : ℝ) • Manifold.wedgeOne I
    m.formCLM (Manifold.pullback I I (fun g : G => g * c) (leftMaurerCartan I))
    (Manifold.pullback I I (fun g : G => g⁻¹) (rightMaurerCartan I))
  have hpull : Manifold.pullback I J π σ = ρ := by
    refine eq_of_toBilin_eq (J := I) fun g u w => ?_
    have hdu : ∀ z : TangentSpace I g, mfderiv I J π g z = infinitesimalAt (G := G) I J (g • x₀)
        (adjointEquiv I g (Manifold.pullback I I (id : G → G) (leftMaurerCartan I) g ![z])) :=
      fun z => by
        refine (mfderiv_orbitMap_apply (J := J) x₀ g z).trans ?_
        rw [rightMaurerCartan_eq_adjointRep]
        simp [Manifold.pullback_apply, mfderiv_id]
        rfl
    have hA : ∀ z : E, adjointEquiv I (Φ (g • x₀)) (adjointEquiv I g z) =
        adjointEquiv I g (adjointEquiv I c z) := fun z => by
      rw [heq]
      exact (adjointRep_mul (g * c * g⁻¹) g z).symm.trans
        ((congrArg (fun k : G => adjointRep I k z) (inv_mul_cancel_right _ _)).trans
          (adjointRep_mul g c z))
    have h1 : (fun i => mfderiv I J π g (![u, w] i)) =
        ![mfderiv I J π g u, mfderiv I J π g w] :=
      funext fun i => by fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.toBilin_apply, Manifold.pullback_apply, h1]
    refine (congrArg₂ (fun p q => (σ (π g)).toBilin p q) (hdu u) (hdu w)).trans ?_
    rw [hσ, hA, hA, m.bilin_adjointEquiv, m.bilin_adjointEquiv, ← one_div]
    show _ = 1 / 2 * Manifold.wedgeOne I m.formCLM _ _ g ![u, w]
    rw [wedgeOne_pullback_conj_apply m (f := fun g : G => g) mdifferentiable_id c g u w]
    simp only [OrthogonalStructure.formCLM_apply, ChartCalculus.chartAd_eq_adjointRep]
    rfl
  have hρ : Manifold.IsSmoothForm I ρ := (isSmoothForm_wedgeOne_pullback m
    (contMDiff_id.mul contMDiff_const) contMDiff_id.inv).const_smul _
  have hsmooth : Manifold.IsSmoothForm J σ :=
    Manifold.isSmoothForm_of_pullback_submersion hπ htrans hdπ (hpull ▸ hρ)
  have hd : Manifold.extDeriv J σ + Manifold.pullback J I Φ m.cartanThreeForm = 0 := by
    refine Manifold.eq_zero_of_pullback_eq_zero (I := I) htrans hdπ ?_
    rw [Manifold.pullback_add, ← Manifold.extDeriv_pullback hsmooth hπ, hpull,
      ← Manifold.pullback_comp_form (hΦ.mdifferentiable (by simp)) (hπ.mdifferentiable (by simp)),
      show Φ ∘ π = fun g : G => g * c * g⁻¹ from funext fun g => heq g x₀]
    exact (congrArg (· + _) (extDeriv_wedgeOne_pullback_conj m (f := fun g : G => g)
      contMDiff_id c)).trans (neg_add_cancel _)
  refine isQuasiHamiltonian_of_disjoint hm ‹_› hsmooth hΦ heq (fun g => ?_)
    (eq_neg_of_add_eq_zero_left hd) (fun x ξ w => ?_) fun x u _ hu => ?_
  · refine eq_of_toBilin_eq fun x u w => ?_
    obtain ⟨ξ, rfl⟩ := hsurj x u
    obtain ⟨η, rfl⟩ := hsurj x w
    have he : ∀ ζ : E, mfderiv J J (fun y : M => g • y) x (infinitesimalAt (G := G) I J x ζ) =
        infinitesimalAt (G := G) I J (g • x) (adjointEquiv I g ζ) := fun ζ =>
      mfderiv_smul_generatingVectorField (J := J) g ζ x
    have hA : ∀ z : E, adjointEquiv I (Φ (g • x)) (adjointEquiv I g z) =
        adjointEquiv I g (adjointEquiv I (Φ x) z) := fun z => by
      rw [heq]
      exact (adjointRep_mul (g * Φ x * g⁻¹) g z).symm.trans
        ((congrArg (fun k : G => adjointRep I k z) (inv_mul_cancel_right _ _)).trans
          (adjointRep_mul g (Φ x) z))
    rw [pullback_toBilin, he, he, hσ, hσ, hA, hA, m.bilin_adjointEquiv, m.bilin_adjointEquiv]
  · obtain ⟨η, rfl⟩ := hsurj x w
    rw [hσ, QuasiHamiltonian.skew_eq_moment (m.bilin_adjointEquiv (Φ x)) m.bilin_comm, ← hv]
  · refine hinj x ?_
    have h := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => Φ x * h)
      (f := fun h : G => (Φ x)⁻¹ * h) (Φ x) (mdifferentiableAt_const_mul (Φ x) 1)
      (mdifferentiableAt_const_mul (Φ x)⁻¹ (Φ x)) (inv_mul_cancel _) (mfderiv J I Φ x u)
    rw [show (fun h : G => Φ x * h) ∘ (fun h : G => (Φ x)⁻¹ * h) = id from
      funext fun h => mul_inv_cancel_left (Φ x) h, mfderiv_id] at h
    rw [map_zero]
    exact h.trans ((congrArg (mfderiv I I (fun h : G => Φ x * h) 1) hu).trans (map_zero _))

end LieGroup

end
