/-
The complexification of a simply connected compact group with its torus.
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.AffineGroupScheme.Connected
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.Lemmas.Lie.MatrixGroup.CompactForm
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Differential
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Torus

/-!
# The complexification of a simply connected compact group

## Main results

* `FurtherProofs.VerlindeRow.exists_complexification`.
-/

noncomputable section

open Coalgebra HopfAlgebra Matrix Module NormedSpace LieAlgebra.IsKilling WithConv
open LowDimensionalTopology.Complexification
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.VerlindeRow

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The matrices of the group with numbered rows and columns. -/
def numberedMatrix (G : Subgroup (Matrix.unitaryGroup n ℂ)) :
    G →* Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)).toAlgHom.toMonoidHom.comp
    ((Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)

/-- The matrices depend continuously on the element. -/
theorem continuous_numberedMatrix : Continuous (numberedMatrix G) :=
  (continuous_subtype_val.comp continuous_subtype_val).matrix_submatrix _ _

/-- An element is determined by its matrix. -/
theorem numberedMatrix_injective : Function.Injective (numberedMatrix G) := fun _ _ h =>
  Subtype.ext (Subtype.ext ((Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)).injective h))

/-- The matrices are unitary. -/
theorem numberedMatrix_mem (g : G) :
    numberedMatrix G g ∈ unitaryGroup (Fin (Fintype.card n)) ℂ := by
  have h := mem_unitaryGroup_iff.1 (g : unitaryGroup n ℂ).2
  rw [mem_unitaryGroup_iff]
  have h' := congrArg (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)) h
  rw [map_mul, map_one] at h'
  exact h'

/-- The exponential of a matrix with numbered rows. -/
theorem exp_reindexAlgEquiv (X : Matrix n n ℂ) :
    exp (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n) X) =
      Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n) (exp X) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) :=
    .restrictScalars ℚ ℂ _
  exact (map_exp (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n))
    (continuous_id.matrix_submatrix _ _) X).symm

/-- A matrix coefficient of a continuous representation is a representative function. -/
theorem isRepresentativeFunction_mulVec {K : Type*} [Group K] [TopologicalSpace K] {k : ℕ}
    {V : K →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V) (v : Fin k → ℂ) (a : Fin k) :
    IsRepresentativeFunction fun g => (V g *ᵥ v) a := by
  refine ⟨(continuous_apply a).comp (hV.matrix_mulVec continuous_const), ?_⟩
  let T : (Fin k → ℂ) →ₗ[ℂ] (K → ℂ) :=
    LinearMap.pi fun g => LinearMap.proj a ∘ₗ Matrix.toLin' (V g)
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  refine ⟨V g *ᵥ v, funext fun x => ?_⟩
  simp [T, Matrix.mulVec_mulVec]

variable [CompactSpace G] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ} {e : Fin N ≃ ↥b.support}

omit [CompactSpace G] in
/-- The matrix coefficient of the highest vector of a fundamental representation. -/
theorem exists_weightFunction
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (i : Fin N) : ∃ u : G → ℂ, IsRepresentativeFunction u ∧ u 1 ≠ 0 ∧ ∀ (j : Fin N) (γ : ℝ → G),
      (∀ t : ℝ, ((γ t : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = exp (t •
        ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e j : H.root) : H)))) →
      ∀ g t, u (g * γ t) = Complex.exp (t * (2 * Real.pi * Complex.I *
        ((Pi.single i 1 : Fin N → ℤ) j : ℂ))) * u g := by
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  have hdom : IsDominantWeight H b (ω (Pi.single i 1)) :=
    isDominantWeight_of_forall_mem_support b fun α hα => by
      refine ⟨(Pi.single i 1 : Fin N → ℕ) (e.symm ⟨α, hα⟩), ?_⟩
      have h := hω (Pi.single i 1) (e.symm ⟨α, hα⟩)
      rw [e.apply_symm_apply] at h
      refine h.trans ?_
      rcases eq_or_ne (e.symm ⟨α, hα⟩) i with h' | h' <;> simp [h']
  obtain ⟨k, ρ, hk, hρ, hirr, v, hv, hpos, hwt⟩ := exists_irreducible_highest_matrix H hdom
  obtain ⟨V, hV⟩ := hG.exists_isHighestWeightRepresentation hk ρ hρ hirr hv hpos hwt
  obtain ⟨σ, hσ, -, v, hv, -, hwt, -⟩ := hV.exists_highest
  let f : G →* G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype :=
    ((Matrix.unitaryGroup n ℂ).subtype.comp G.subtype).codRestrict _
      fun g => Submonoid.mem_map.2 ⟨g, g.2, rfl⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
  refine ⟨fun g => (V (f g) *ᵥ v) a, isRepresentativeFunction_mulVec
    (V := V.comp f) (hV.continuous.comp hf) v a, by simpa using ha, fun j γ hγ g t => ?_⟩
  set x : H := (2 * Real.pi * Complex.I : ℂ) • (rootSystem H).coroot (e j) with hx
  have hφ : φ x = (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e j : H.root) : H) :=
    map_smul φ _ _
  have hmem : φ x ∈ Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) :=
    fun s => by
      rw [hφ, ← hγ]
      exact (f (γ s)).2
  have h1 : V (f (γ t)) = exp (t • σ x) := by
    rw [← hσ x hmem t]
    exact congrArg V (Subtype.ext ((hγ t).trans (congrArg (fun Y => exp (t • Y)) hφ.symm)))
  have h2 : V (f (γ t)) *ᵥ v = Complex.exp (t * (2 * Real.pi * Complex.I *
      ((Pi.single i 1 : Fin N → ℤ) j : ℂ))) • v := by
    rw [h1]
    refine Matrix.exp_mulVec_of_mulVec_eq_smul ?_
    have h3 : σ x *ᵥ v = (2 * Real.pi * Complex.I * ((Pi.single i 1 : Fin N → ℤ) j : ℂ)) • v := by
      rw [← hω, ← smul_eq_mul, ← map_smul]
      exact hwt x
    rw [Matrix.smul_mulVec, h3, ← Complex.coe_smul, smul_smul]
  show (V (f (g * γ t)) *ᵥ v) a = _ * (V (f g) *ᵥ v) a
  rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

omit [CompactSpace G] in
/-- The Lie algebra of the group by matrices with numbered rows. -/
theorem lieAlgebra_numberedMatrix : Gauge.lieAlgebra (MonoidHom.mrange (numberedMatrix G)) =
    Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n) ''
      Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) := by
  set R := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)
  have key : ∀ X : Matrix n n ℂ, exp (R X) ∈ MonoidHom.mrange (numberedMatrix G) ↔
      exp X ∈ G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype := fun X => by
    rw [exp_reindexAlgEquiv]
    constructor
    · rintro ⟨g, hg⟩
      exact Submonoid.mem_map.2 ⟨g, g.2, R.injective hg⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨⟨g, hg⟩, congrArg R h⟩
  refine Set.Subset.antisymm (fun X hX => ⟨R.symm X, fun t => ?_, R.apply_symm_apply X⟩) ?_
  · rw [← key, ← Complex.coe_smul, ← map_smul, R.apply_symm_apply]
    exact hX t
  · rintro _ ⟨X, hX, rfl⟩ t
    rw [← Complex.coe_smul, ← map_smul, key]
    exact hX t

/-- The complexification of a connected group is connected. -/
theorem connectedSpace_of_isComplexification {K : Type*} [Group K] [TopologicalSpace K]
    [PreconnectedSpace K] {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
    {ι : K →* WithConv (B →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    ConnectedSpace (PrimeSpectrum B) := by
  refine (AlgebraicGeometry.AffineGroupScheme.ConnectedExample.connectedSpace_primeSpectrum_iff
    B).2 ⟨⟨0, 1, fun h => ?_⟩, fun a ha => ?_⟩
  · have h' := congrArg (ι 1).ofConv h
    rw [map_zero, map_one] at h'
    exact zero_ne_one h'
  · have hv : ∀ g, (ι g).ofConv a = 0 ∨ (ι g).ofConv a = 1 := fun g =>
      IsIdempotentElem.iff_eq_zero_or_one.1 (ha.map (ι g).ofConv)
    have hc : Continuous fun g => (ι g).ofConv a :=
      (hι.range_eq.subset ⟨a, rfl⟩ : IsRepresentativeFunction _).1
    have h0 : IsClosed {g | (ι g).ofConv a = 0} := isClosed_eq hc continuous_const
    have h1 : IsClosed {g | (ι g).ofConv a = 0}ᶜ := by
      convert isClosed_eq hc (continuous_const (y := (1 : ℂ))) using 1
      ext g
      rcases hv g with h | h <;> simp [h]
    rcases isClopen_iff.1 ⟨h0, isClosed_compl_iff.1 h1⟩ with h | h
    · refine Or.inr (hι.injective (funext fun g => ?_))
      show (ι g).ofConv a = (ι g).ofConv 1
      rw [map_one]
      exact (hv g).resolve_left fun hg => (h.subset hg : g ∈ (∅ : Set K))
    · refine Or.inl (hι.injective (funext fun g => ?_))
      show (ι g).ofConv a = (ι g).ofConv 0
      rw [map_zero]
      exact h.superset (Set.mem_univ g)

/-- **The complexification** of a simply connected compact group, with its Lie algebra and a torus
for the weights of a Cartan subalgebra. -/
theorem exists_complexification {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L] (b : (rootSystem H).Base) {N : ℕ} (e : Fin N ≃ ↥b.support)
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (ι : G →* WithConv (B →ₐ[ℂ] ℂ)) (η : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ B)
      (τ : B →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin N → ℤ)),
      IsComplexification ι ∧ ConnectedSpace (PrimeSpectrum B) ∧ Function.Surjective τ ∧
      ∀ i, torusLie τ ((Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom _ i)) =
        η ((rootSystem H).coroot (e i : H.root) : H) := by
  have : SimplyConnectedSpace G :=
    KTheory.ConjugationTwisting.simplyConnectedSpace_group hG.simplyConnectedSpace
  let R := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)
  have hcomp := isComplexification_toPoints (continuous_numberedMatrix (G := G))
    numberedMatrix_injective numberedMatrix_mem
  obtain ⟨η, hη⟩ := exists_lieEquiv (ψ := R.toLinearMap ∘ₗ φ) (continuous_numberedMatrix (G := G))
    numberedMatrix_injective numberedMatrix_mem
    (fun x y => by
      simp only [LinearMap.comp_apply, hG.map_lie, AlgEquiv.toLinearMap_apply, map_sub, map_mul])
    (R.injective.comp hG.injective)
    (by rw [LinearMap.range_comp, hG.range_eq, Submodule.map_span, lieAlgebra_numberedMatrix]; rfl)
  obtain ⟨τ, hτ, hτη⟩ := exists_torus η e fun i => by
    obtain ⟨u, hu, hu1, huγ⟩ := exists_weightFunction (e := e) hG i
    obtain ⟨f, rfl⟩ := hcomp.range_eq.superset hu
    refine ⟨f, by rwa [counit_eq_toPoints_one], fun j => ?_⟩
    have hj := hint _ (e j).2
    choose γ hγG hγ using hj
    have h := invariantDerivation_eq_smul hη
      (x := (2 * Real.pi * Complex.I : ℂ) • ((rootSystem H).coroot (e j : H.root) : L))
      (γ := fun t => ⟨γ t, hγG t⟩) (fun t => ?_) (huγ j _ hγ)
    · replace h : (RightComodule.self ℂ (ClosureRing (numberedMatrix G))).lieAction
          (η ((2 * Real.pi * Complex.I : ℂ) • ((rootSystem H).coroot (e j : H.root) : L))) f =
        (2 * Real.pi * Complex.I * ((Pi.single i 1 : Fin N → ℤ) j : ℂ)) • f := h
      rw [map_smul, map_smul, LinearMap.smul_apply] at h
      exact smul_right_injective _ Complex.two_pi_I_ne_zero (h.trans (mul_smul _ _ _))
    · refine (congrArg R (hγ t)).trans ((exp_reindexAlgEquiv _).symm.trans (congrArg exp ?_))
      rw [LinearMap.comp_apply, map_smul φ, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
      rfl
  exact ⟨ClosureRing (numberedMatrix G), inferInstance, inferInstance, inferInstance,
    toPoints (numberedMatrix G), η, τ, hcomp, connectedSpace_of_isComplexification hcomp, hτ, hτη⟩

end FurtherProofs.VerlindeRow
