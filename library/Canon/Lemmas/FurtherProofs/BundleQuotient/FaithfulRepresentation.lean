/-
A faithful unitary representation as a part of a representation in irreducible blocks.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.LowDimensionalTopology.Complexification.Differential
import Canon.Lemmas.FurtherProofs.BundleQuotient.Representation
import Canon.Lemmas.FurtherProofs.ThetaMetric.Velocity

/-!
# Faithful unitary representations

A faithful unitary representation of a simply connected compact group is a part of a representation
in irreducible blocks that is paired with itself.  A complex structure of a space of classes that
rotates the periods of the larger representation rotates those of the part.

## Main results

* `BundleQuotient.exists_isIrreducible_of_injective`: the larger representation.
* `ThetaMetric.IsPeriodRotation.map`: the periods of a part.
-/

noncomputable section

open HopfAlgebra TensorProduct LowDimensionalTopology.Complexification FurtherProofs.CompactFactors
open FlatConnection Goldman ThetaMetric
open scoped Manifold ContDiff Matrix.Norms.L2Operator MatrixGroups

namespace BundleQuotient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}

variable (E) in
/-- A compact group maps to the points of its complexification with a differential. -/
theorem exists_isDifferential (hι : IsComplexification ι) :
    ∃ δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A, IsDifferential 𝓘(ℝ, E) ι δ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, φ, hφ, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  have hκ := isComplexification_toPoints hφ hinj hu
  obtain ⟨f, hf⟩ := exists_bialgHom hκ hι (q := MonoidHom.id G) continuous_id
  refine ⟨(PointDerivation.map f).toLinearMap.restrictScalars ℝ ∘ₗ differential E hφ hu,
    fun a => ?_⟩
  obtain ⟨D, hD, hD'⟩ := isDifferential_differential (E := E) hφ hu (f a)
  rw [show (fun h => (toPoints φ h).ofConv (f a)) = fun h => (ι h).ofConv a from
    funext fun h => hf h a] at hD
  exact ⟨D, hD, fun Z => (PointDerivation.toForm_map ..).trans (hD' Z)⟩

variable [SimplyConnectedSpace G] {n : ℕ} {w : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}

variable (E) in
include E in
/-- **A faithful unitary representation is a part of a representation in irreducible blocks**,
paired with itself, whose coefficients generate. -/
theorem exists_isIrreducible_of_injective (hι : IsComplexification ι) (hw : Continuous w)
    (hw' : Function.Injective w) :
    ∃ (V : BlockRepresentation ℂ A) (ρ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ)
      (f : Matrix (Fin V.n) (Fin V.n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      V.IsIrreducible ∧ (∀ k i j, (ρ k).1 i j = (ι k).ofConv (V.c i j)) ∧ Continuous ρ ∧
        Function.Injective ρ ∧ (∀ k, f (ρ k).1 = (w k).1) ∧
          ∀ k k' M, f ((ρ k).1 * M * (ρ k').1) = (w k).1 * f M * (w k').1 := by
  obtain ⟨δ, hδ⟩ := exists_isDifferential E hι
  have hle : Matrix.specialUnitaryGroup (Fin n) ℂ ≤ Matrix.unitaryGroup (Fin n) ℂ :=
    fun u hu ↦ (Matrix.mem_specialUnitaryGroup_iff.1 hu).1
  let w₀ : G →* Matrix.unitaryGroup (Fin n) ℂ := (Submonoid.inclusion hle).comp w
  have hw₀ : Continuous w₀ := (continuous_subtype_val.comp hw).subtype_mk _
  obtain ⟨u, block, hblock, hind⟩ := exists_unitaryBlocks w₀
  let w₁ : G →* Matrix.unitaryGroup (Fin n) ℂ := (MulAut.conj u).toMonoidHom.comp w₀
  have hw₁ : Continuous w₁ := (continuous_const.mul hw₀).mul continuous_const
  have hinj₁ : Function.Injective w₁ :=
    (MulAut.conj u).injective.comp ((Set.inclusion_injective hle).comp hw')
  obtain ⟨V, e, hV, hVind⟩ := exists_doubling hι hw₁ hinj₁ hblock hind
  let ρ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ :=
    ((double e : _ →* _).comp ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp w₁)).codRestrict _
      fun g ↦ double_mem e (w₁ g)
  have hc (g : G) (i j : Fin V.n) : (ρ g).1 i j = (ι g).ofConv (V.c i j) := by
    have h := congrFun (congrFun (hV g) (e.symm i)) (e.symm j)
    simp only [Matrix.of_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  have hρ : Continuous ρ := ((double e).toLinearMap.toContinuousLinearMap.continuous.comp
    (continuous_subtype_val.comp hw₁)).subtype_mk _
  have hu : (u⁻¹).1 * u.1 = (1 : Matrix (Fin n) (Fin n) ℂ) :=
    congrArg Subtype.val (inv_mul_cancel u)
  let b : Matrix (Fin V.n) (Fin V.n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ (Matrix.reindexAlgEquiv ℂ ℂ e.symm M).toBlocks₁₁
      map_add' := fun M M' ↦ by rw [map_add]; rfl
      map_smul' := fun a M ↦ by rw [map_smul]; rfl }
  have hr (B) : Matrix.reindexAlgEquiv ℂ ℂ e.symm (Matrix.reindexAlgEquiv ℂ ℂ e B) = B :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).symm_apply_apply B
  have hρe (k : G) : Matrix.reindexAlgEquiv ℂ ℂ e.symm (ρ k).1 =
      Matrix.fromBlocks (w₁ k).1 0 0 ((w₁ k).1.map star) := hr _
  have hb (k k' : G) (M) : b ((ρ k).1 * M * (ρ k').1) = (w₁ k).1 * b M * (w₁ k').1 := by
    change (Matrix.reindexAlgEquiv ℂ ℂ e.symm _).toBlocks₁₁ =
      _ * (Matrix.reindexAlgEquiv ℂ ℂ e.symm M).toBlocks₁₁ * _
    rw [map_mul, map_mul, hρe, hρe]
    generalize Matrix.reindexAlgEquiv ℂ ℂ e.symm M = M'
    rw [← M'.fromBlocks_toBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁]
    simp
  let f := LinearMap.mulLeft ℂ (u⁻¹).1 ∘ₗ LinearMap.mulRight ℂ u.1 ∘ₗ b
  have hw₂ (k : G) : (w₁ k).1 = u.1 * (w k).1 * (u⁻¹).1 := rfl
  have hf (k : G) : f (ρ k).1 = (w k).1 := by
    change (u⁻¹).1 * ((Matrix.reindexAlgEquiv ℂ ℂ e.symm (ρ k).1).toBlocks₁₁ * u.1) = _
    rw [hρe, Matrix.toBlocks_fromBlocks₁₁, hw₂, mul_assoc _ (u⁻¹).1, hu, mul_one, ← mul_assoc, hu,
      one_mul]
  refine ⟨V, ρ, f, V.isIrreducible hι hδ hρ hc hVind, hc, hρ, fun k k' h ↦ hw' (Subtype.ext ?_), hf,
    fun k k' M ↦ ?_⟩
  · rw [← hf, h, hf]
  · change (u⁻¹).1 * (b _ * u.1) = _ * ((u⁻¹).1 * (b M * u.1)) * _
    rw [hb, hw₂, hw₂]
    have h₁ : (u⁻¹).1 * (u.1 * (w k).1 * (u⁻¹).1 * b M * (u.1 * (w k').1 * (u⁻¹).1) * u.1) =
        ((u⁻¹).1 * u.1) * (w k).1 * (u⁻¹).1 * b M * u.1 * (w k').1 * ((u⁻¹).1 * u.1) := by
      simp only [mul_assoc]
    rw [h₁, hu, one_mul, mul_one]
    simp only [mul_assoc]

end BundleQuotient

namespace ThetaMetric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*}
  [TopologicalSpace M] [ChartedSpace F M] {π : Type*} [Group π] {U : Set (π →* G)} {g m n : ℕ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {e : π ≃* SurfaceGroup g} {p : U → M}
  {J : ∀ y : M, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y}
  {ρ : G →* Matrix.specialUnitaryGroup (Fin m) ℂ} {w : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}

/-- A complex structure that rotates the periods of a unitary representation rotates those of its
parts. -/
theorem IsPeriodRotation.map (hJ : IsPeriodRotation E h (fun φ : U ↦ rep ρ e φ.1) p J)
    (hρ : Continuous ρ) (hw : Continuous w)
    (f : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hf : ∀ k, f (ρ k).1 = (w k).1)
    (hf' : ∀ k k' M, f ((ρ k).1 * M * (ρ k').1) = (w k).1 * f M * (w k').1) :
    IsPeriodRotation E h (fun φ : U ↦ rep w e φ.1) p J := by
  intro a b hab ha hb hJab
  obtain ⟨H, hH, hp⟩ := hJ a b hab ha hb hJab
  have hfd : DifferentiableOn ℂ (fun z ↦ f (H z)) UpperHalfPlane.upperHalfPlaneSet :=
    (LinearMap.toContinuousLinearMap f).differentiable.comp_differentiableOn hH
  have hD : LieGroup.repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin n) ℂ).subtype.comp w) =
      ((LinearMap.toContinuousLinearMap f).restrictScalars ℝ) ∘L
        LieGroup.repDeriv ((Matrix.specialUnitaryGroup (Fin m) ℂ).subtype.comp ρ) :=
    BundleQuotient.repDeriv_eq (continuous_subtype_val.comp hρ) _ fun k ↦ (hf k).symm
  have hv {c : ℝ → U} (hc : IsSmoothCurve 𝓘(ℝ, E) fun t ↦ (c t).1) (x) :
      velocity (fun t ↦ rep w e (c t).1) 0 1 x = f (velocity (fun t ↦ rep ρ e (c t).1) 0 1 x) := by
    rw [velocity_rep hw hc, velocity_rep hρ hc, hD]
    rfl
  refine ⟨fun z ↦ f (H z), hfd, fun i j ↦ ?_, fun x z hz ↦ ?_⟩
  · exact (differentiableOn_pi.1 (differentiableOn_pi.1 hfd i) j).mono Set.sdiff_subset
  · have h₁ := congrArg f (hp.map_generator x z hz)
    rw [map_add, map_sub, map_smul] at h₁
    refine h₁.trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) (hv hb _).symm
      (congrArg (Complex.I • ·) (hv ha _).symm)) ?_)
    have hs {N : ℕ} (V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ) (k : G) :
        star (V k).1 = (V k⁻¹).1 := by
      rw [map_inv]
      rfl
    let k := (a 0).1 (e.symm (pairGenerator g x))
    change f ((ρ k).1 * H z * star (ρ k).1) = (w k).1 * f (H z) * star (w k).1
    rw [hs, hs, hf']

end ThetaMetric
