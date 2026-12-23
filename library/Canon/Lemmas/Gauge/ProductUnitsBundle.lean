/-
The product of a manifold with a group of units, and its product connection.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.TrivialUnitsBundle

/-!
# The product bundle of a group of units over a manifold

For a complete normed algebra `R` and a manifold `M`, with boundary or without, the product
`M × Rˣ` is a smooth principal bundle and the Maurer–Cartan form `g⁻¹ dg` of the second factor is a
connection on it. The product of a smooth map of manifolds with the identity of the units pulls
this connection back.

## Main results

* `PrincipalBundle.isSmooth_productUnits`
* `PrincipalBundle.isConnection_productUnitsForm`
* `PrincipalBundle.prodMap_pullback_productUnitsForm`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

attribute [local instance] rightMulAction

variable (M : Type) [TopologicalSpace M] (R : Type) [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R]

/-- The product bundle `M × Rˣ`. -/
abbrev productUnits : PrincipalBundle.{0} Rˣ M :=
  { E := M × Rˣ
    mulAction := rightMulAction M Rˣ
    continuousSMul := @ContinuousSMul.mk _ _ (rightMulAction M Rˣ).toSMul _ _
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst)))
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (M × Rˣ)).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl⟩ }

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The product bundle is smooth. -/
theorem isSmooth_productUnits :
    (productUnits M R).IsSmooth IM 𝓘(ℝ, R) (IM.prod 𝓘(ℝ, R)) :=
  ⟨contMDiff_fst, fun _ =>
    ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (M × Rˣ)).toOpenPartialHomeomorph
       baseSet := univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl,
      (show ContMDiff (IM.prod 𝓘(ℝ, R)) (IM.prod 𝓘(ℝ, R)) ∞
        (fun q : M × Rˣ => q) from contMDiff_id).contMDiffOn,
      (show ContMDiff (IM.prod 𝓘(ℝ, R)) (IM.prod 𝓘(ℝ, R)) ∞
        (fun q : M × Rˣ => q) from contMDiff_id).contMDiffOn⟩,
    show ContMDiff ((IM.prod 𝓘(ℝ, R)).prod 𝓘(ℝ, R)) (IM.prod 𝓘(ℝ, R)) ∞
      (fun x : (M × Rˣ) × Rˣ => (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

/-- The Maurer–Cartan form `g⁻¹ dg` of the second factor. -/
def productUnitsForm (q : (productUnits M R).E) :
    TangentSpace (IM.prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ :=
  (ContinuousLinearMap.mul ℝ R ((q.2⁻¹ : Rˣ) : R)).comp (ContinuousLinearMap.snd ℝ EM R)

variable {M R}

omit [IsManifold IM ∞ M] in
/-- The value of the form. -/
theorem productUnitsForm_apply (q : (productUnits M R).E) (v : EM × R) :
    @id R (productUnitsForm M R IM q v) = ((q.2⁻¹ : Rˣ) : R) * v.2 :=
  rfl

omit [IsManifold IM ∞ M] in
/-- The form does not vanish on vertical vectors. -/
theorem productUnitsForm_ne_zero [Nontrivial R] (q : (productUnits M R).E) :
    productUnitsForm M R IM q ≠ 0 := fun h => by
  have h1 := (productUnitsForm_apply IM q ((0, (q.2 : R)) : EM × R)).symm.trans
    (congrArg (fun L => @id R (L ((0, (q.2 : R)) : EM × R))) h)
  exact one_ne_zero (α := R) ((Units.inv_mul q.2).symm.trans h1)

/-- The form is a connection. -/
theorem isConnection_productUnitsForm :
    (productUnits M R).IsConnection 𝓘(ℝ, R) (IM.prod 𝓘(ℝ, R)) (isSmooth_productUnits M R IM)
      (productUnitsForm M R IM) := by
  refine ⟨?_, fun g q v => ?_, fun q ξ => ?_⟩
  · have h2 : ContMDiff (IM.prod 𝓘(ℝ, R)).tangent (𝓘(ℝ, R).prod 𝓘(ℝ, R)) ∞
        fun t : TangentBundle (IM.prod 𝓘(ℝ, R)) (M × Rˣ) =>
          ((t.1.2, (mfderiv (IM.prod 𝓘(ℝ, R)) 𝓘(ℝ, R) Prod.snd t.1 t.2 : R)) : Rˣ × R) :=
      (Manifold.contMDiff_tangentBundle_toProd (I := 𝓘(ℝ, R)) (M := Rˣ) (fun _ _ => rfl)
        (fun x => Units.chartAt_source)).comp (contMDiff_snd.contMDiff_tangentMap le_rfl)
    have hi : ContMDiff (IM.prod 𝓘(ℝ, R)).tangent 𝓘(ℝ, R) ∞
        fun t : TangentBundle (IM.prod 𝓘(ℝ, R)) (M × Rˣ) => ((t.1.2⁻¹ : Rˣ) : R) :=
      Units.contMDiff_val.comp (contMDiff_fst.comp h2).inv
    refine ((contMDiff_iff_contDiff.2 (contDiff_fst.mul contDiff_snd :
      ContDiff ℝ ∞ fun y : R × R => y.1 * y.2)).comp
        (hi.prodMk_space (contMDiff_snd.comp h2))).congr fun t => ?_
    show @id R (productUnitsForm M R IM t.1 t.2) = ((t.1.2⁻¹ : Rˣ) : R) *
      @id R (mfderiv (IM.prod 𝓘(ℝ, R)) 𝓘(ℝ, R) Prod.snd t.1 t.2)
    erw [mfderiv_snd]
    rfl
  · have h2 := (hasMFDerivAt_fst (I := IM) (I' := 𝓘(ℝ, R)) q).prodMk
      ((Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) 1 g q.2).comp q
        (hasMFDerivAt_snd (I := IM) (I' := 𝓘(ℝ, R)) q))
    rw [show (fun p : (productUnits M R).E => op g • p) =
      fun p : (productUnits M R).E => (p.1, 1 * p.2 * g) from
      funext fun p => Prod.ext rfl (congrArg (· * g) (one_mul p.2).symm)]
    erw [h2.mfderiv]
    refine Eq.trans ?_ (LieGroup.adjoint_units_apply g⁻¹ _).symm
    let w : EM × R := v
    show (((q.2 * g)⁻¹ : Rˣ) : R) * (((1 : Rˣ) : R) * (w.2 * (g : R))) =
      ((g⁻¹ : Rˣ) : R) * (((q.2⁻¹ : Rˣ) : R) * w.2) * (((g⁻¹)⁻¹ : Rˣ) : R)
    simp [mul_assoc]
  · have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, R)) (I' := IM) q.1 (1 : Rˣ)).prodMk
      (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) q.2 1 1)
    rw [show (fun a : Rˣ => op a • q) = fun a : Rˣ => (q.1, q.2 * a * 1) from
      funext fun a => Prod.ext rfl (mul_one _).symm]
    erw [h2.mfderiv]
    show ((q.2⁻¹ : Rˣ) : R) * ((q.2 : R) * (@id R ξ * ((1 : Rˣ) : R))) = @id R ξ
    rw [Units.val_one, mul_one, Units.inv_mul_cancel_left]

variable {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  (IN : ModelWithCorners ℝ EN HN) {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N]

omit [IsManifold IM ∞ M] [IsManifold IN ∞ N] in
/-- The product of a smooth map with the identity of the units is a smooth equivariant map that
pulls the product connection back to the product connection. -/
theorem prodMap_pullback_productUnitsForm {f : M → N} (hf : ContMDiff IM IN ∞ f) :
    let φ : (productUnits M R).E → (productUnits N R).E := Prod.map f id
    ContMDiff (IM.prod 𝓘(ℝ, R)) (IN.prod 𝓘(ℝ, R)) ∞ φ ∧
      (∀ (g : Rˣ) q, φ (op g • q) = op g • φ q) ∧
        ∀ q, productUnitsForm N R IN (φ q) ∘L
          mfderiv (IM.prod 𝓘(ℝ, R)) (IN.prod 𝓘(ℝ, R)) φ q = productUnitsForm M R IM q := by
  refine ⟨hf.prodMap contMDiff_id, fun _ _ => rfl, fun q => ?_⟩
  erw [mfderiv_prodMap (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
  rfl

end PrincipalBundle
