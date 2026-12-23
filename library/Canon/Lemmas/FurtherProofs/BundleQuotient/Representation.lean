import Canon.Lemmas.FurtherProofs.BundleQuotient.Doubling
import Canon.Lemmas.FurtherProofs.BundleQuotient.IndependentBlocks
import Canon.Lemmas.FurtherProofs.CompactFactors.BalancedRepresentation
import Canon.Lemmas.FurtherProofs.CompactFactors.UnitaryBlocks
import Canon.Lemmas.FurtherProofs.ThetaMetric.AlgebraicTraceForm

/-!
# The representation of a simply connected compact group

The sum of a faithful unitary representation with the same index on all simple factors and of its
conjugate is a representation in blocks whose trace form is a multiple of the normalised form.

## Main result

* `BundleQuotient.exists_isIrreducible`
-/

noncomputable section

open HopfAlgebra TensorProduct
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace BundleQuotient

section Double

variable {n N : ℕ} (e : Fin n ⊕ Fin n ≃ Fin N)

/-- The sum of a matrix and its conjugate. -/
def double : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  .ofLinearMap
    { toFun M := Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks M 0 0 (M.map star))
      map_add' M M' := by
        rw [← map_add, Matrix.fromBlocks_add]
        simp [Matrix.map_add]
      map_smul' a M := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, RingHom.id_apply]
        rcases e.symm i with i | i <;> rcases e.symm j with j | j <;> simp }
    (by simp [Matrix.map_one])
    fun M M' ↦ by
      change Matrix.reindexAlgEquiv ℂ ℂ e _ =
        Matrix.reindexAlgEquiv ℂ ℂ e _ * Matrix.reindexAlgEquiv ℂ ℂ e _
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      exact congrArg _ (congrArg _ (Matrix.map_mul (f := starRingEnd ℂ)))

/-- The blocks of the sum. -/
theorem double_apply (M : Matrix (Fin n) (Fin n) ℂ) : double e M =
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks M 0 0 (M.map star)) := rfl

/-- The trace of the sum. -/
theorem trace_double (M : Matrix (Fin n) (Fin n) ℂ) :
    (double e M).trace = M.trace + star M.trace := by
  rw [double_apply, Matrix.trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp [Matrix.trace]

/-- The sum of a unitary matrix and its conjugate has determinant one. -/
theorem double_mem (M : Matrix.unitaryGroup (Fin n) ℂ) :
    double e M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hstar : star (double e M) = double e (star (M : Matrix (Fin n) (Fin n) ℂ)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [double_apply, Matrix.star_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases e.symm i with i | i <;> rcases e.symm j with j | j <;> simp
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, hstar, ← map_mul]
  refine ⟨by simp, ?_⟩
  have h : (M : Matrix (Fin n) (Fin n) ℂ).det * star (M : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
    exact (congrArg _ (Matrix.mem_unitaryGroup_iff.1 M.2)).trans Matrix.det_one
  rw [double_apply, Matrix.det_reindexAlgEquiv, Matrix.det_fromBlocks_zero₂₁, ← h]
  exact congrArg _ (RingHom.map_det (starRingEnd ℂ) _).symm

end Double

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The differential of a representation that is a linear function of another. -/
theorem repDeriv_eq {R S : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    [NormedRing S] [NormedAlgebra ℝ S] {φ : G →* R} (hφ : Continuous φ) {ψ : G →* S}
    (f : R →L[ℝ] S) (h : ∀ g, ψ g = f (φ g)) :
    LieGroup.repDeriv (E := E) ψ = f ∘L LieGroup.repDeriv φ := by
  have h' := (f.hasFDerivAt).comp _ (LieGroup.hasFDerivAt_rep_param (E := E) hφ)
  refine Eq.trans ?_ h'.fderiv
  exact congrArg (fderiv ℝ · _) (funext fun a ↦ h _)

variable [SimplyConnectedSpace G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)}
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A}
  {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}

/-- **The representation for frames with an invertible determinant**: a unitary representation with
determinant one of a simply connected compact group, paired with itself and irreducible in blocks,
whose trace form is a multiple of the form normalised by the long roots. -/
theorem exists_isIrreducible (hι : IsComplexification ι) (hδ : IsDifferential 𝓘(ℝ, E) ι δ)
    (hspan : Submodule.span ℂ (Set.range δ) = ⊤) (hb : ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ))
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (V : BlockRepresentation ℂ A) (ρ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ) (m : ℕ),
      0 < m ∧ 2 ≤ V.n ∧ V.IsIrreducible ∧ (∀ g i j, (ρ g).1 i j = (ι g).ofConv (V.c i j)) ∧
        Continuous ρ ∧ Function.Injective ρ ∧ ThetaMetric.IsTraceForm ρ B m ∧
        (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • b := by
  obtain ⟨n, m, ρ₀, hn, hm, hρ₀, hinj₀, htr₀⟩ :=
    FurtherProofs.CompactFactors.exists_faithful_trace_eq hB
  obtain ⟨u, block, hblock, hind⟩ := FurtherProofs.CompactFactors.exists_unitaryBlocks ρ₀
  let w : G →* Matrix.unitaryGroup (Fin n) ℂ := (MulAut.conj u).toMonoidHom.comp ρ₀
  have hw : Continuous w := (continuous_const.mul hρ₀).mul continuous_const
  obtain ⟨V, e, hV, hVind⟩ :=
    exists_doubling hι hw ((MulAut.conj u).injective.comp hinj₀) hblock hind
  let ρ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ :=
    ((double e : _ →* _).comp ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp w)).codRestrict _
      fun g ↦ double_mem e (w g)
  have hc (g : G) (i j : Fin V.n) : (ρ g).1 i j = (ι g).ofConv (V.c i j) := by
    have h := congrFun (congrFun (hV g) (e.symm i)) (e.symm j)
    simp only [Matrix.of_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  let f : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin V.n) (Fin V.n) ℂ :=
    (double e).toLinearMap.toContinuousLinearMap
  have hρ : Continuous ρ := (f.continuous.comp (continuous_subtype_val.comp hw)).subtype_mk _
  have hform : ThetaMetric.IsTraceForm ρ B (2 * m) := by
    have hu : (u⁻¹).1 * u.1 = (1 : Matrix (Fin n) (Fin n) ℂ) :=
      congrArg Subtype.val (inv_mul_cancel u)
    have h := repDeriv_eq (E := E) (φ := (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ₀)
      (continuous_subtype_val.comp hρ₀) (f ∘L ContinuousLinearMap.mulLeftRight ℝ _ u.1 (u⁻¹).1)
      (ψ := (Matrix.specialUnitaryGroup (Fin V.n) ℂ).subtype.comp ρ) fun g ↦ by
        have h₁ : (ρ g).1 = double e (w g) := rfl
        have h₂ : (w g).1 = u.1 * (ρ₀ g).1 * (u⁻¹).1 := rfl
        simp only [MonoidHom.comp_apply, Submonoid.subtype_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mulLeftRight_apply]
        rw [h₁, h₂]
        rfl
    have key (M M' : Matrix (Fin n) (Fin n) ℂ) :
        (double e (u.1 * M * (u⁻¹).1) * double e (u.1 * M' * (u⁻¹).1)).trace =
          (M * M').trace + star (M * M').trace := by
      rw [← map_mul, trace_double, show u.1 * M * (u⁻¹).1 * (u.1 * M' * (u⁻¹).1) =
        u.1 * (M * ((u⁻¹).1 * u.1) * M') * (u⁻¹).1 by simp only [mul_assoc], hu, mul_one,
        Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul]
    have hD (Z : E) :
        LieGroup.repDeriv ((Matrix.specialUnitaryGroup (Fin V.n) ℂ).subtype.comp ρ) Z =
        double e (u.1 * LieGroup.repDeriv (E := E)
          ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ₀) Z * (u⁻¹).1) := congrArg (· Z) h
    intro X Y
    refine (congrArg Matrix.trace (congrArg₂ (· * ·) (hD X) (hD Y))).trans ?_
    refine (key _ _).trans ((congrArg (fun z : ℂ ↦ z + star z) (htr₀ X Y)).trans ?_)
    push_cast
    simp
    ring
  refine ⟨V, ρ, 2 * m, by omega, ?_, V.isIrreducible hι hδ hρ hc hVind, hc, hρ, ?_, hform,
    traceForm_eq hδ hspan hb hρ hc hform⟩
  · have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  · intro g g' h
    refine (MulAut.conj u).injective.comp hinj₀ (Subtype.ext ?_)
    have h' := (Matrix.reindexAlgEquiv ℂ ℂ e).injective (congrArg Subtype.val h)
    exact (Matrix.fromBlocks_inj.1 h').1

end BundleQuotient
