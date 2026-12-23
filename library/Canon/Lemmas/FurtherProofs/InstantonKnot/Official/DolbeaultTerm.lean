/-
The operator `∂̄ + ∂̄*` of a unit vector field on the smooth pairs over a three-manifold.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderDolbeault
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingOperators

/-!
# The operator `∂̄ + ∂̄*` on the slices of a cylinder

A unit vector field `ξ` on a three-manifold makes its cylinder almost complex.  The operator
`∂̄ + ∂̄*` coupled to a connection is, up to the derivative in time, an operator on the pairs of a
section and a 1-form.  It is complex linear, and it differs from the extended Hessian of the
connection by a term of order zero.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_dolbeaultTerm`: the term of order zero.
-/

open Manifold Module InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking Set
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply isSymmetric_complexPart)
open InstantonFloer.Admissible (UnitField restrictPair)
open InstantonWeb.Dolbeault (halfNormal sliceOperator)
open InstantonWeb.FlatModel (smul_zero_end)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- An identity in a vector space. -/
private theorem half_sub_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (b s : V) (f : ℝ) :
    (2 : ℝ)⁻¹ • (b - f • s) = b + (2 : ℝ)⁻¹ • (0 + (f • -s + 0) - b) := by
  module

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} (ξ : UnitField g)

/-- The part of a pair orthogonal to the field is defined at each point. -/
private theorem restrictPair_halfNormal (u : FramePair A) :
    restrictPair (halfNormal g ξ.toFun u) = halfNormal g ξ.toFun (restrictPair u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictPair, halfNormal, hx, smul_zero_end]

variable {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B)

section Hessian

variable (g) in
/-- The extended Hessian of the connection without perturbation, on smooth pairs. -/
private abbrev freeEnd :
    End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :=
  (quaternionBundle (I := I) g ho hA hB).hessian
    (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1

private theorem pairEquiv_freePart (u : pairForms P) :
    pairEquiv (I := I) g ho hA hB ⟨freePart g B u.1, freePart_mem g ho hB u.2⟩ =
      freeEnd g ho hA hB (pairEquiv g ho hA hB u) := by
  have h0 : toForm (I := I) g ho hA (B - B) = 0 := (toForm_sub g ho hA B B).trans (sub_self _)
  refine DFunLike.ext _ _ fun p => Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext ?_ (PiLp.ext fun i => ?_)))
  · have h1 := divergence_toForm_add g ho hA hB hB u.2.2 p
    rw [h0] at h1
    refine Eq.trans ?_ (QuaternionBundle.hessian_fst _ _ _).symm
    refine Eq.trans ?_ h1.symm
    refine Eq.trans ?_ (congrFun (toSection_neg g ho hA (covAdjoint g B u.1.2)) p)
    exact congrArg spinValue (indicator_of_mem (inv_spec (mem_baseChart (I := I) g ho hA p)).1 _)
  · refine Eq.trans ?_ (QuaternionBundle.hessian_snd _ _ _ i).symm
    have h1 : ∀ i x μ ν, covCurl B u.1.2 i x ν μ = -covCurl B u.1.2 i x μ ν := fun i x μ ν => by
      simp only [covCurl]
      abel
    have h2 := covExtDeriv_toForm g ho hA hB hB u.2.2 (i + 1) (i + 2) p
    have h3 := congrFun (covForm_toSection g ho hA hB hB u.2.1) p
    rw [h0] at h2 h3
    refine Eq.trans ?_ (congrArg₂ (· - ·) h2
      (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h3)).symm
    rw [← toForm_starTwo g ho hA h1]
    refine Eq.trans (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (congrFun
      (toForm_indicator g ho hA (starTwo g (covCurl B u.1.2) - covDeriv B u.1.1)) p)) ?_
    rw [toForm_sub]
    rfl

private theorem restrictPair_hessian
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair (Dolbeault.hessian g B ((pairEquiv g ho hA hB).symm z).1) =
      ((pairEquiv g ho hA hB).symm ((quaternionBundle (I := I) g ho hA hB).hessian
        (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1 z)).1 := by
  obtain ⟨u, rfl⟩ := (pairEquiv (I := I) g ho hA hB).surjective z
  rw [← pairEquiv_freePart, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact restrictPair_eq_indicator _

end Hessian

section Normal

variable (g) in
/-- The pair of the same section and the 1-form zero. -/
private def sectionEnd :
    End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) where
  toFun u := .mk _ (fun x => ⟨WithLp.toLp 2 ((u x).1.fst, 0), (u x).2.1, fun _ => zero_mem _⟩)
    (QuaternionBundle.isSmooth_imaginaryPairs.2
      ⟨(QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1,
        (0 : SmoothSection (quaternionBundle (I := I) g ho hA hB).forms).isSmooth⟩)
  map_add' _ _ := DFunLike.ext _ _ fun _ => Subtype.ext
    (WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero _).symm))
  map_smul' _ _ := DFunLike.ext _ _ fun _ => Subtype.ext
    (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _).symm))

private theorem inner_sectionEnd
    (u v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    ⟪sectionEnd g ho hA hB u, v⟫ = ⟪u, sectionEnd g ho hA hB v⟫ := by
  borelize M
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
  show ⟪(u x).1.fst, (v x).1.fst⟫ + ⟪(0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), (v x).1.snd⟫ =
    ⟪(u x).1.fst, (v x).1.fst⟫ + ⟪(u x).1.snd, (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])⟫
  simp

private theorem symm_sectionEnd
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    ((pairEquiv g ho hA hB).symm (sectionEnd g ho hA hB z)).1 =
      (((pairEquiv g ho hA hB).symm z).1.1, 0) := by
  obtain ⟨u, rfl⟩ := (pairEquiv (I := I) g ho hA hB).surjective z
  have h0 : toForm (I := I) g ho hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_sub (I := I) g ho hA (0 : FrameOneForm A) 0
  have h : sectionEnd g ho hA hB (pairEquiv g ho hA hB u) =
      pairEquiv g ho hA hB ⟨(u.1.1, 0), u.2.1, (pairForms P).zero_mem.2⟩ :=
    DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl
      (congrFun h0 x).symm))
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The map `(γ, b) ↦ (0, -b - b(ξ) ξ♭)` of smooth pairs. -/
private def normalEnd :
    End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :=
  sectionEnd g ho hA hB + fieldEnd ho hA ξ hB ∘ₗ sectionEnd g ho hA hB ∘ₗ fieldEnd ho hA ξ hB -
    LinearMap.id

private theorem inner_normalEnd
    (u v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    ⟪normalEnd ξ ho hA hB u, v⟫ = ⟪u, normalEnd ξ ho hA hB v⟫ := by
  have h1 : ⟪fieldEnd ho hA ξ hB (sectionEnd g ho hA hB (fieldEnd ho hA ξ hB u)), v⟫ =
      ⟪u, fieldEnd ho hA ξ hB (sectionEnd g ho hA hB (fieldEnd ho hA ξ hB v))⟫ := by
    rw [inner_fieldEnd, inner_sectionEnd, inner_fieldEnd, neg_neg]
  simp only [normalEnd, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, h1,
    inner_sectionEnd]

private theorem normalEnd_fieldEnd
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    normalEnd ξ ho hA hB (fieldEnd ho hA ξ hB z) =
      -fieldEnd ho hA ξ hB (normalEnd ξ ho hA hB z + (2 : ℝ) • z) := by
  simp only [normalEnd, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_add, map_sub, map_smul, fieldEnd_fieldEnd, map_neg]
  module

private theorem halfNormal_symm
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    halfNormal g ξ.toFun ((pairEquiv g ho hA hB).symm z).1 =
      ((pairEquiv g ho hA hB).symm (z + (2 : ℝ)⁻¹ • normalEnd ξ ho hA hB z)).1 := by
  have h1 : ((pairEquiv g ho hA hB).symm (z + (2 : ℝ)⁻¹ • normalEnd ξ ho hA hB z)).1 =
      ((pairEquiv g ho hA hB).symm z).1 + (2 : ℝ)⁻¹ • ((((pairEquiv g ho hA hB).symm z).1.1, 0) +
        ξ.pairI ((ξ.pairI ((pairEquiv g ho hA hB).symm z).1).1, 0) -
          ((pairEquiv g ho hA hB).symm z).1) := by
    rw [← symm_fieldEnd, ← symm_sectionEnd, ← symm_sectionEnd, ← symm_fieldEnd]
    simp only [normalEnd, map_add, map_smul, map_sub, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    rfl
  rw [h1]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp [halfNormal, UnitField.pairI, smul_zero_end]
  · simp only [halfNormal, UnitField.pairI, UnitField.flat, starTwo, smul_zero_end,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, sub_self, Finset.sum_const_zero]
    exact half_sub_eq _ _ _

end Normal

/-- The term of order zero by which `∂̄ + ∂̄*` differs from the extended Hessian. -/
private def dolbeaultTerm :
    End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :=
  normalEnd ξ ho hA hB ∘ₗ
    (freeEnd g ho hA hB - complexPart (fieldEnd ho hA ξ hB) (freeEnd g ho hA hB))

/-- The adjoint of this term. -/
private def dolbeaultTermAdjoint :
    End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :=
  (freeEnd g ho hA hB - complexPart (fieldEnd ho hA ξ hB) (freeEnd g ho hA hB)) ∘ₗ
    normalEnd ξ ho hA hB

section Order

variable {b c : _}
  (hT : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac
    (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (-(quaternionBundle (I := I) g ho hA hB).hessian
      (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) b c)

private theorem isBoundedTerm_dolbeaultTerm :
    IsBoundedTerm hT.solvableOperator (dolbeaultTerm ξ ho hA hB) := by
  have h1 : IsFunctionLinear (sectionEnd g ho hA hB) := fun φ _ u v hv x =>
    have h : (v x).1.fst = φ x • (u x).1.fst := by rw [hv]; rfl
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h (smul_zero _).symm))
  have h2 := isBoundedTerm_fieldEnd ho hA ξ hB hT
  have h3 := h1.isBoundedTerm hT
  have h4 : IsBoundedTerm hT.solvableOperator (normalEnd ξ ho hA hB) :=
    (h3.add (h2.comp (h3.comp h2))).sub isBoundedTerm_id
  refine (congrArg (IsBoundedTerm hT.solvableOperator) (LinearMap.ext fun u => ?_)).mp
    (h4.comp (isBoundedTerm_neg_hessian ho hA ξ hB hT)).neg
  simp only [dolbeaultTerm, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    complexPart_apply, map_neg, map_sub, map_smul]
  module

include hT in
private theorem inner_dolbeaultTerm
    (u v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    ⟪dolbeaultTerm ξ ho hA hB u, v⟫ = ⟪u, dolbeaultTermAdjoint ξ ho hA hB v⟫ := by
  have h1 : (freeEnd g ho hA hB).IsSymmetric := fun u v =>
    neg_injective (by simpa using hT.solvableOperator.isSymmetric u v)
  exact (inner_normalEnd ξ ho hA hB _ v).trans
    ((h1.sub (isSymmetric_complexPart (inner_fieldEnd ho hA ξ hB) h1)) u _)

end Order

section Slice

/-- The extended Hessian followed by the part orthogonal to the field. -/
private def halfEnd :
    End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :=
  freeEnd g ho hA hB + (2 : ℝ)⁻¹ • normalEnd ξ ho hA hB ∘ₗ freeEnd g ho hA hB

private theorem dolbeaultTerm_sub_apply
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    (dolbeaultTerm ξ ho hA hB - -freeEnd g ho hA hB) z = halfEnd ξ ho hA hB z -
      fieldEnd ho hA ξ hB (halfEnd ξ ho hA hB (fieldEnd ho hA ξ hB z)) := by
  simp only [dolbeaultTerm, halfEnd, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.smul_apply, complexPart_apply, map_sub, map_add, map_smul,
    normalEnd_fieldEnd]
  module

private theorem restrictPair_halfNormal_hessian
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair (halfNormal g ξ.toFun (Dolbeault.hessian g B ((pairEquiv g ho hA hB).symm z).1)) =
      ((pairEquiv g ho hA hB).symm (halfEnd ξ ho hA hB z)).1 :=
  (restrictPair_halfNormal ξ _).trans ((congrArg _ (restrictPair_hessian ho hA hB z)).trans
    (halfNormal_symm ξ ho hA hB _))

private theorem restrictPair_sub_eq {a b : FramePair A}
    {q r : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs}
    (ha : restrictPair a = ((pairEquiv g ho hA hB).symm q).1)
    (hb : restrictPair b = ((pairEquiv g ho hA hB).symm r).1) :
    restrictPair (a - b) = ((pairEquiv g ho hA hB).symm (q - r)).1 := by
  rw [isLinearMap_restrictPair.map_sub, ha, hb, map_sub]
  rfl

private theorem restrictPair_sliceOperator
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair (sliceOperator g ξ.toFun B ((pairEquiv g ho hA hB).symm z).1) =
      ((pairEquiv g ho hA hB).symm ((dolbeaultTerm ξ ho hA hB -
        -(quaternionBundle (I := I) g ho hA hB).hessian
          (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) z)).1 := by
  have h (u : FramePair A) : Dolbeault.fieldI g ξ.toFun u = ξ.pairI u := rfl
  rw [dolbeaultTerm_sub_apply, sliceOperator, h, h]
  refine restrictPair_sub_eq ho hA hB (restrictPair_halfNormal_hessian ξ ho hA hB z) ?_
  rw [restrictPair_pairI, ← symm_fieldEnd, restrictPair_halfNormal_hessian, symm_fieldEnd]

private theorem dolbeaultTerm_sub_fieldEnd
    (z : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    (dolbeaultTerm ξ ho hA hB - -freeEnd g ho hA hB) (fieldEnd ho hA ξ hB z) =
      fieldEnd ho hA ξ hB ((dolbeaultTerm ξ ho hA hB - -freeEnd g ho hA hB) z) := by
  rw [dolbeaultTerm_sub_apply, dolbeaultTerm_sub_apply]
  simp only [map_sub, map_neg, fieldEnd_fieldEnd, sub_neg_eq_add]
  exact add_comm _ _

/-- **The operator `∂̄ + ∂̄*` on smooth pairs** is the sum of the extended Hessian and of a term `R`
of order zero with an adjoint `R'`, and it is complex linear. -/
theorem exists_dolbeaultTerm :
    ∃ (hT : SolvableOperator (-(quaternionBundle (I := I) g ho hA hB).hessian
        (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1))
      (R R' : End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)),
      IsBoundedTerm hT R ∧ (∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) ∧
        (∀ z, restrictPair (sliceOperator g ξ.toFun B ((pairEquiv g ho hA hB).symm z).1) =
          ((pairEquiv g ho hA hB).symm ((R - -(quaternionBundle (I := I) g ho hA hB).hessian
            (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) z)).1) ∧
        ∀ z, (R - -(quaternionBundle (I := I) g ho hA hB).hessian
            (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) (fieldEnd ho hA ξ hB z) =
          fieldEnd ho hA ξ hB ((R - -(quaternionBundle (I := I) g ho hA hB).hessian
            (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) z) :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1
  have hT := isDirac_neg h
  ⟨hT.solvableOperator, _, _, isBoundedTerm_dolbeaultTerm ξ ho hA hB hT,
    inner_dolbeaultTerm ξ ho hA hB hT, restrictPair_sliceOperator ξ ho hA hB,
      dolbeaultTerm_sub_fieldEnd ξ ho hA hB⟩

end Slice

end FurtherProofs.InstantonKnot.Official
