/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChernSimons.ChernWeil.Homomorphism
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.FHT.Twisting.Exists
import Canon.Lemmas.KTheory.Transgression.CircleForm
import Canon.Lemmas.KTheory.Transgression.ClassExists
import Canon.Lemmas.KTheory.Transgression.GroupFilling
import Canon.Lemmas.KTheory.Transgression.HighestForm
import Canon.Lemmas.KTheory.Transgression.LevelExists
import Canon.Lemmas.KTheory.Transgression.Onto
import Canon.Lemmas.KTheory.Transgression.TorsionFree
import Canon.Lemmas.KTheory.Transgression.UniversalBundle
import Canon.Lemmas.Lie.CompactMatrixGroup

/-!
# The levels of a simply connected compact group

The coordinates of a level identify `H⁴(BG; ℤ)` with the families of integers, one for each simple
factor of `G`.  They are the values of the invariant form of the level on the coroots of the highest
roots.  So a level with the coordinates zero has the form zero and is a class of torsion, and
`H⁴(BG; ℤ)` has no torsion.

## Main results

* `Supplements.eq_zero_of_hasLevelCoordinates`: a level with the coordinates zero is zero.
* `Supplements.exists_addEquiv_hasLevelCoordinates`: the isomorphism.
* `Supplements.hasLevelCoordinates_iff_form`: the values of the invariant form.
-/

open AlgebraicTopology CategoryTheory KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup TopGSpace ChernSimons ChernSimons.FormUnique
open scoped Matrix.Norms.L2Operator Manifold ContDiff

noncomputable section

namespace Supplements

attribute [local instance] pointAction continuousSMul_point

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L]
  [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type}
  [Fintype J] {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {EG : TopGSpace G}

/-- **A level with the coordinates zero is zero.** -/
theorem eq_zero_of_hasLevelCoordinates
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (h : HasLevelCoordinates φ H C e EG lam 0) : lam = 0 := by
  classical
  have hG := h.isCompactForm
  have hEG := h.isUniversalFree
  have : CompactSpace G := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  have : ContractibleSpace EG.obj.V := hEG.2
  obtain ⟨B, θ, hB, hpt⟩ :=
    IsAdaptedDecomposition.exists_isFactorFrame ⟨h.isFactorDecomposition, hT⟩ hG
  obtain ⟨d, _, _⟩ := LieGroup.exists_lieGroup_of_injective (G := G)
    (ι := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective)
  have hξ := hEG.isUniversalPrincipalBundle
  obtain ⟨U⟩ := Universal.nonempty_universalData (𝓡 d) hξ lam
  have hU : U.form = 0 := form_eq_zero hB fun j => by
    obtain ⟨s, hs, hk⟩ := h.exists_circle j
    obtain ⟨σ, hσ⟩ := exists_loop (E := EuclideanSpace ℝ (Fin d)) s hs
    refine ⟨σ, fun t => ?_, (apply_velocity_eq hEG U.isFormOfLevel σ
      (continuous_of_toMatrix_exp hs) hσ hk).trans Int.cast_zero⟩
    have h₁ := exp_highestCoroot (C := C) (fun y =>
      (hB.toIsCompactFrame.toMatrix_torusElement y).trans (hpt y)) j t
    rw [hB.toIsCompactFrame.toMatrix_torusElement] at h₁
    rw [← hσ, hs]
    refine Eq.trans ?_ (h₁.symm.trans (congrArg _ (funext fun x => ?_)))
    · push_cast
      rfl
    · simp [Pi.single_apply]
  have h₁ := (isFormOfLevel_iff_chernWeilClass_eq hξ).1 U.isFormOfLevel
  rw [hU, map_zero] at h₁
  obtain ⟨S⟩ := (isSimplexTorsor_orbitProjection hEG).nonempty_simplexSection 3
    fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)
  exact eq_zero_of_coefficientClassMap_eq_zero S h₁.symm

/-- **The levels are the families of integers**, one for each simple factor: the coordinates are an
isomorphism of `H⁴(BG; ℤ)` with these families. -/
theorem exists_addEquiv_hasLevelCoordinates
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hC : IsFactorDecomposition H b C e)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (hEG : IsUniversalFree G EG) :
    ∃ f : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4 ≃+ (J → ℤ),
      ∀ lam k, HasLevelCoordinates φ H C e EG lam k ↔ f lam = k := by
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  have : ContractibleSpace EG.obj.V := hEG.2
  choose s hs using exists_highestCircle hG hC hT
  choose u g hu hg using fun j => exists_classifyingMap_circle (EG := EG)
    (continuous_of_toMatrix_exp (hs j))
  choose f hf using fun lam => exists_hasLevelCoordinates hG hC hT hEG lam
  have hg' : ∀ {lam k}, HasLevelCoordinates φ H C e EG lam k → ∀ j,
      singularCohomologyB.map ℤ ℤ 4 (g j) lam = k j • cupProductB (p := 2) (q := 2)
        (LinearMap.mul ℤ ℤ) CircleUniversalSphere.chern CircleUniversalSphere.chern :=
    fun {lam k} h j => by
      obtain ⟨s', hs', hk⟩ := h.exists_circle j
      obtain rfl : s j = s' := MonoidHom.ext fun z => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        exact toMatrix_injective ((hs j t).trans (hs' t).symm)
      exact hk _ CircleUniversalSphere.isUniversalFree (u j) (g j) (hu j) (hg j) _
        exists_eq_zsmul_chern
  have hinj : ∀ {a b : J → ℤ}, (∀ j, a j • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ)
      CircleUniversalSphere.chern CircleUniversalSphere.chern = b j • cupProductB (p := 2) (q := 2)
        (LinearMap.mul ℤ ℤ) CircleUniversalSphere.chern CircleUniversalSphere.chern) → a = b :=
    fun h => funext fun j => (CircleClassifying.existsUnique_zsmul_cup
      CircleUniversalSphere.isUniversalFree exists_eq_zsmul_chern _).unique
        rfl (h j)
  have hiff : ∀ lam k, HasLevelCoordinates φ H C e EG lam k ↔ f lam = k := fun lam k =>
    ⟨fun h => hinj fun j => (hg' (hf lam) j).symm.trans (hg' h j), fun h => h ▸ hf lam⟩
  have hadd : ∀ a b, f (a + b) = f a + f b := fun a b => hinj fun j => by
    rw [← hg' (hf (a + b)) j, map_add, hg' (hf a) j, hg' (hf b) j]
    exact (add_zsmul _ _ _).symm
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' f hadd) ⟨(injective_iff_map_eq_zero _).2
    fun lam h => eq_zero_of_hasLevelCoordinates hT ((hiff lam 0).2 h), fun k => ?_⟩, hiff⟩
  obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, -, -, hτ⟩ := exists_twisting_hasLevel ⟨hC, hT⟩ hG k
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨c, hc⟩ := exists_hasTwistingClass τ hEG
  obtain ⟨lam, rfl⟩ := exists_transgression_eq hEG
    (fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)) c
  exact ⟨lam, hasLevel_unique (hasLevel_of_hasTwistingClass hT hEG (hf lam) hc) hτ⟩

open Classical in
/-- **The coordinates are the values of the invariant form** of the level on the coroots `θ_j^∨` of
the highest roots: on the velocity of the loop `t ↦ exp (2 π i t θ_j^∨)` the form has the value
`k j`. -/
theorem hasLevelCoordinates_iff_form {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
    {pol : LieGroup.InvariantQuadraticForm 𝓘(ℝ, E) G}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hC : IsFactorDecomposition H b C e)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (hEG : IsUniversalFree G EG) (h : IsFormOfLevel 𝓘(ℝ, E) G (orbitProj EG) lam pol)
    (k : J → ℤ) : HasLevelCoordinates φ H C e EG lam k ↔
      ∀ (j : J) (σ : Loop 𝓘(ℝ, E) G), (∀ t : ℝ, toMatrix G (σ t) = NormedSpace.exp
        ((2 * Real.pi * t * Complex.I : ℂ) • φ (∑ i, ((C j).comark i : ℂ) •
          (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H))) →
            pol.1 ![σ.velocity, σ.velocity] = k j := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  have key : ∀ {k}, HasLevelCoordinates φ H C e EG lam k → ∀ (j : J) (σ : Loop 𝓘(ℝ, E) G),
      (∀ t : ℝ, toMatrix G (σ t) = NormedSpace.exp ((2 * Real.pi * t * Complex.I : ℂ) •
        φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H))) →
          pol.1 ![σ.velocity, σ.velocity] = k j := fun hk j σ hσ => by
    obtain ⟨s, hs, hk⟩ := hk.exists_circle j
    refine apply_velocity_eq hEG h σ (continuous_of_toMatrix_exp hs) (fun t => ?_) hk
    refine toMatrix_injective ((hs _).trans (Eq.trans ?_ (hσ t).symm))
    push_cast
    rfl
  refine ⟨key, fun hk => ?_⟩
  obtain ⟨k', hk'⟩ := exists_hasLevelCoordinates hG hC hT hEG lam
  obtain rfl : k' = k := funext fun j => by
    obtain ⟨s, hs, -⟩ := hk'.exists_circle j
    obtain ⟨σ, hσ⟩ := exists_loop (E := E) s hs
    have hσ' : ∀ t : ℝ, toMatrix G (σ t) = NormedSpace.exp ((2 * Real.pi * t * Complex.I : ℂ) •
        φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H)) :=
      fun t => by
        rw [← hσ, hs]
        push_cast
        rfl
    exact_mod_cast (key hk' j σ hσ').symm.trans (hk j σ hσ')
  exact hk'

end Supplements
