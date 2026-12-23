/-
The kernel of a smooth correction given by sections of forms.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Tuple
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.EquivariantKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.FrameConnection
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairingFrame
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The kernel of a smooth correction

A family of smooth sections of forms with values in the adjoint bundle, indexed by a point of a
chart, a member of the basis and a set of indices, gives an equivariant kernel: read in the frame
of the chart at the first point and in a framing at the second, its components are the two-forms
of the operators with these sections as columns.  The kernel pairs with a form as the pointwise
inner product with the sections, and it is smooth along parallel sections, the diagonal included,
when the sections depend smoothly on the point of the chart.

## Main definitions

* `Gauge.AxelrodSinger.correctionKernel`: the kernel.

## Main results

* `Gauge.AxelrodSinger.kernelPairing_correctionKernel`: its pairing with a form.
* `Gauge.AxelrodSinger.contDiffOn_kernelSectionForm_correctionKernel`: it is smooth.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter MulOpposite Manifold FormCoeff DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

namespace AdjointFrames

variable (F : AdjointFrames Θ B)

omit [T2Space M] in
/-- The form in the other order also gives the coordinates. -/
theorem apply_eq_coordinate (a : Fin (finrank ℝ E)) (v : E) :
    B v (F.basis a) = F.coordinate a v := by
  conv_lhs => rw [← F.basis.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, F.orthonormal,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

omit [T2Space M] in
/-- The coordinates of the inverse adjoint action, by the transposed matrix. -/
theorem coordinate_adjointMap_inv (a : G) (i : Fin (finrank ℝ E)) (ζ : E) :
    F.coordinate i (adjointMap I a⁻¹ ζ) = ∑ j, F.matrix a j i * F.coordinate j ζ := by
  have h : B (F.basis i) (adjointMap I a⁻¹ ζ) = B (adjointMap I a (F.basis i)) ζ := by
    have h1 := F.invariant a (F.basis i) (adjointMap I a⁻¹ ζ)
    refine h1.symm.trans (congrArg (B (adjointMap I a (F.basis i))) ?_)
    show adjointMap I a (adjointMap I a⁻¹ ζ) = ζ
    rw [← adjointMap_mul_apply, mul_inv_cancel, adjointMap_one_apply]
  rw [show F.coordinate i (adjointMap I a⁻¹ ζ) = B (F.basis i) (adjointMap I a⁻¹ ζ) from
    (F.apply_basis_eq i _).symm, h]
  conv_lhs => rw [← F.basis.sum_repr (adjointMap I a (F.basis i))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    F.apply_basis_eq]
  rfl

end AdjointFrames

variable (F : AdjointFrames Θ B)
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (c : M)
  (u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
    (flatCharts g o F.flatFrames).sections)

/-- The operator on coefficients whose columns are the coefficients in the framing at `y` of the
sections of the coordinates of `x`. -/
def correctionOperator (x y : M) (a i : Fin (finrank ℝ E)) :
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3 :=
  ∑ S, (EuclideanSpace.proj (𝕜 := ℝ) S).smulRight (pointCoeff
    (LinearMap.toContinuousLinearMap (τ y).toLinearMap) (flatTuple (u (extChartAt (𝓡 3) c x) a S) y i))

/-- The values of the kernel in the frame of the chart at `x` and the framing at `y`. -/
def correctionValues (x y : M) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  ∑ a, ∑ i, ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((F.coordinate a).smulRight (F.coordinate i))).compContinuousAlternatingMap
    ((pairForm (correctionOperator F τ c u x y a i)).compContinuousLinearMap
      ((((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃)).prodMap
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E₃) (F' := E₃) (τ y).symm.toLinearMap)))

/-- **The kernel of the correction**: the equivariant kernel with these values along `σ` and
`σ'`. -/
def correctionKernel (σ σ' : M → P.E) (p q : P.E) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  equivariantKernel I σ σ' (correctionValues F τ c u) p q

omit [T2Space M] in
/-- The values on a pair of tangent vectors and two vectors of the Lie algebra. -/
theorem correctionValues_apply (x y : M)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    correctionValues F τ c u x y v ξ ζ =
      ∑ a, ∑ i, pairForm (correctionOperator F τ c u x y a i) (fun j =>
        (((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j).1, (τ y).symm (v j).2)) *
          (F.coordinate a ξ * F.coordinate i ζ) := by
  simp only [correctionValues, ContinuousAlternatingMap.sum_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  rfl

variable {σ σ' : M → P.E}

omit [T2Space M] in
/-- **The pairing with a form** is the sum over the basis of the inner products of the sections
with the coordinates of the form, all read in the framing. -/
theorem kernelPairing_correctionKernel (hσ : ∀ x, P.proj (σ x) = x)
    (hσ' : ∀ y, σ' y = F.sec y y) {k : ℕ} (x y : M)
    (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing (correctionKernel F τ c u σ σ') ψ (σ x) (σ' y) ξ v
        (fun j => τ y (EuclideanSpace.single j 1)) =
      ∑ i, ⟪∑ a, ∑ S, (B ξ (F.basis a) *
          vecProd (fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) S) •
            pointCoeff (LinearMap.toContinuousLinearMap (τ y).toLinearMap)
              (flatTuple (u (extChartAt (𝓡 3) c x) a S) y i),
        pointCoeff (x := y) (LinearMap.toContinuousLinearMap (τ y).toLinearMap)
          (Pi.single (M := fun q => E₃ [⋀^Fin q]→L[ℝ] ℝ) (k + 1)
            ((F.coordinate i).compContinuousAlternatingMap (ψ (σ' y))))⟫ := by
  have hp' : ∀ z, P.proj (σ' z) = z := fun z => by
    rw [hσ']
    exact ((F.isParallel z).2.2 z (F.mem z)).1
  have hA : ∀ i w, correctionKernel F τ c u σ σ' (σ x) (σ' y) w ξ (F.basis i) =
      pairForm (∑ a, F.coordinate a ξ • correctionOperator F τ c u x y a i) fun j =>
        (((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (w j).1,
          LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E₃) (F' := E₃) (τ y).symm.toLinearMap (w j).2) := by
    intro i w
    have h := equivariantKernel_apply (I := I) hσ hp' (correctionValues F τ c u) x y 1 1 w ξ
      (F.basis i)
    rw [op_one, one_smul, one_smul] at h
    refine h.trans ?_
    show correctionValues F τ c u x y w (adjointMap I (1 : G) ξ)
      (adjointMap I (1 : G) (F.basis i)) = _
    rw [adjointMap_one_apply, adjointMap_one_apply, correctionValues_apply, map_sum,
      ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      Finset.sum_eq_single i (fun l _ hl => by
        rw [show F.coordinate l (F.basis i) = 0 by
          simp [AdjointFrames.coordinate, Ne.symm hl], mul_zero, mul_zero]) (by simp),
      show F.coordinate i (F.basis i) = 1 by simp [AdjointFrames.coordinate], mul_one, mul_comm]
    rfl
  refine (kernelPairing_eq_sum_inner F.basis
    ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃)
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E₃) (F' := E₃) (τ y).symm.toLinearMap)
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E₃) (F' := E₃) (τ y).toLinearMap)
    (ContinuousLinearMap.ext fun w => (τ y).symm_apply_apply w)
    (fun i => ∑ a, F.coordinate a ξ • correctionOperator F τ c u x y a i) ψ (σ x) (σ' y) ξ v
    hA).trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun a b => ⟪a, b⟫) ?_ ?_
  · simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      correctionOperator, ContinuousLinearMap.smulRight_apply, Finset.smul_sum, smul_smul,
      F.apply_eq_coordinate]
    rfl
  · rw [degreeCoeff_eq_formCoeff]
    refine Eq.trans (congrArg formCoeff (funext fun q => ?_)) (pointCoeff_apply _ _).symm
    rcases eq_or_ne q (k + 1) with rfl | hq
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne (M := fun q => E₃ [⋀^Fin q]→L[ℝ] ℝ) hq,
        Pi.single_eq_of_ne (M := fun q => E₃ [⋀^Fin q]→L[ℝ] ℝ) hq]
      rfl

variable {F τ c u}

omit [T2Space M] in
/-- The frame of a chart at a point and a change of coordinates. -/
theorem inverse_positiveFrameMap_tangentCoordChange {p x : M}
    (hc : x ∈ (extChartAt (𝓡 3) c).source) (hp : x ∈ (extChartAt (𝓡 3) p).source)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (tangentCoordChange (𝓡 3) p x x v) =
      (frameChange g o p c (extChartAt (𝓡 3) p x)).comp
        (positiveFrameInChart g o p (extChartAt (𝓡 3) p x)).inverse v := by
  have hci := isInvertible_positiveFrameInChart (g := g) (o := o)
    ((extChartAt (𝓡 3) c).map_source hc)
  have hpi := isInvertible_positiveFrameInChart (g := g) (o := o)
    ((extChartAt (𝓡 3) p).map_source hp)
  refine (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hc).isInvertible.inverse_apply_eq.2 ?_
  simp only [frameChange, (extChartAt (𝓡 3) p).left_inv hp, ContinuousLinearMap.comp_apply,
    hpi.self_apply_inverse]
  rw [positiveFrameMap_eq hc]
  refine Eq.trans ?_ (congrArg (tangentCoordChange (𝓡 3) c x x)
    (hci.self_apply_inverse (tangentCoordChange (𝓡 3) p c x v)).symm)
  exact (tangentCoordChange_comp ⟨⟨hp, hc⟩, mem_extChartAt_source x⟩).symm

omit [T2Space M] in
/-- Coefficients in the framing are pulled back from those in the frame of a chart. -/
theorem pointCoeff_framing {e y : M} (hy : y ∈ (extChartAt (𝓡 3) e).source)
    (w : FormsAt 3 y) :
    pointCoeff (LinearMap.toContinuousLinearMap (τ y).toLinearMap) w =
      FormCoeff.pull ((positiveFrameInChart g o e (extChartAt (𝓡 3) e y)).inverse.comp
          (framingInChart τ e (extChartAt (𝓡 3) e y)))
        (pointCoeff (positiveFrameMap g o e y) w) := by
  have hi := isInvertible_positiveFrameInChart (g := g) (o := o)
    ((extChartAt (𝓡 3) e).map_source hy)
  have hf : ∀ v, framingInChart τ e (extChartAt (𝓡 3) e y) v =
      tangentCoordChange (𝓡 3) y e y (τ y v) := fun v =>
    congrArg (fun q : M => tangentCoordChange (𝓡 3) q e q ((τ q v : TangentSpace (𝓡 3) q) : E₃))
      ((extChartAt (𝓡 3) e).left_inv hy)
  rw [← pointCoeff_comp]
  refine congrArg (fun L => pointCoeff L w) (ContinuousLinearMap.ext fun v => ?_)
  rw [positiveFrameMap_eq hy]
  show τ y v = tangentCoordChange (𝓡 3) e y y (positiveFrameInChart g o e (extChartAt (𝓡 3) e y)
    ((positiveFrameInChart g o e (extChartAt (𝓡 3) e y)).inverse
      (framingInChart τ e (extChartAt (𝓡 3) e y) v)))
  rw [hi.self_apply_inverse, hf]
  exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y))).symm

omit [T2Space M] in
/-- The coordinates in another chart of the points of a chart are smooth. -/
theorem contDiffAt_coordChange {p d : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) p).target)
    (hd : (extChartAt (𝓡 3) p).symm z ∈ (extChartAt (𝓡 3) d).source) :
    ContDiffAt ℝ ∞ (fun w => extChartAt (𝓡 3) d ((extChartAt (𝓡 3) p).symm w)) z := by
  refine (contDiffOn_ext_coord_change (I := 𝓡 3) (n := ∞) d p).contDiffAt ?_
  rw [PartialEquiv.trans_source]
  exact ((continuousOn_extChartAt_symm (I := 𝓡 3) p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) (isOpen_extChartAt_source d)).mem_nhds ⟨hz, hd⟩

variable [CompactSpace M] {V₀ : Set (EuclideanSpace ℝ (Fin 3))}

omit [FiniteDimensional ℝ E] in
/-- **The components of the sections in the framing, in the frame at `y₀`, are smooth.** -/
theorem contDiffAt_pointCoeff_flatTuple
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hV : IsOpen V₀)
    (hu : ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
      (V₀ ×ˢ (extChartAt (𝓡 3) e.1).target))
    {p₁ p₂ y₀ : M} {z : E₃ × E₃} (h1 : z.1 ∈ (extChartAt (𝓡 3) p₁).target)
    (h2 : z.2 ∈ (extChartAt (𝓡 3) p₂).target)
    (hx : (extChartAt (𝓡 3) p₁).symm z.1 ∈ (extChartAt (𝓡 3) c).source)
    (hxV : extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm z.1) ∈ V₀)
    (hy : (extChartAt (𝓡 3) p₂).symm z.2 ∈ F.dom y₀) (a j : Fin (finrank ℝ E))
    (S : Finset (Fin 3)) :
    ContDiffAt ℝ ∞ (fun z : E₃ × E₃ => pointCoeff
      (LinearMap.toContinuousLinearMap (τ ((extChartAt (𝓡 3) p₂).symm z.2)).toLinearMap)
      (F.flatFrames.act y₀ ((extChartAt (𝓡 3) p₂).symm z.2)
        (flatTuple (u (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm z.1)) a S)
          ((extChartAt (𝓡 3) p₂).symm z.2)) j)) z := by
  set y₁ := (extChartAt (𝓡 3) p₂).symm z.2 with hy₁
  set R := Refined (EuclideanSpace ℝ (Fin 3)) M F.flatFrames.nhds
  -- a chart of the partition around the second point
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_chartPartition (I := 𝓡 3) (Refined.toBase.symm y₁ : R)).trans_ne one_ne_zero)
  have hsrc := (Refined.extChartAt_source e).subset
    (tsupport_chartPartition (I := 𝓡 3) e (subset_tsupport _ hne))
  set e₀ : M := Refined.toBase e with he₀
  have hys : y₁ ∈ (extChartAt (𝓡 3) e₀).source := hsrc.1
  have hyd : y₁ ∈ F.flatFrames.nhds e₀ := hsrc.2
  set m := F.flatFrames.change y₀ y₁ * (F.flatFrames.change e₀ y₁)ᵀ with hm
  set ζ : E₃ × E₃ → E₃ := fun w => extChartAt (𝓡 3) e₀ ((extChartAt (𝓡 3) p₂).symm w.2) with hζ
  have hζs : ContDiffAt ℝ ∞ ζ z :=
    (contDiffAt_coordChange h2 hys).comp z contDiffAt_snd
  have hφs : ContDiffAt ℝ ∞
      (fun w : E₃ × E₃ => extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1)) z :=
    (contDiffAt_coordChange h1 hx).comp z contDiffAt_fst
  have hζt : ζ z ∈ (extChartAt (𝓡 3) e₀).target := (extChartAt (𝓡 3) e₀).map_source hys
  have hζR : ζ z ∈ (extChartAt (𝓡 3) e).target :=
    (extChartAt (𝓡 3) e).map_source ((Refined.extChartAt_source e).symm.subset hsrc :
      (Refined.toBase.symm y₁ : R) ∈ (extChartAt (𝓡 3) e).source)
  have hread : ContDiffAt ℝ ∞ (fun w : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e
      (u (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1)) a S).1 (ζ w)) z :=
    ContDiffAt.comp (g := fun q : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e
        (u q.1 a S).1 q.2)
      (f := fun w : E₃ × E₃ => (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1), ζ w)) z
      ((hu a S ⟨e, he⟩).contDiffAt ((hV.prod (isOpen_extChartAt_target e)).mem_nhds ⟨hxV, hζR⟩))
      (hφs.prodMk hζs)
  have hN : ContDiffAt ℝ ∞ (fun w => FormCoeff.pull
      ((positiveFrameInChart g o e₀ (ζ w)).inverse.comp (framingInChart τ e₀ (ζ w)))) z := by
    have hP : ContDiffAt ℝ ∞ (fun w => positiveFrameInChart g o e₀ (ζ w)) z :=
      ((contDiffOn_positiveFrameInChart e₀).contDiffAt
        ((isOpen_extChartAt_target e₀).mem_nhds hζt)).comp z hζs
    have hPi : ContDiffAt ℝ ∞ (fun w => (positiveFrameInChart g o e₀ (ζ w)).inverse) z :=
      ContDiffAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun w => positiveFrameInChart g o e₀ (ζ w)) z
        (isInvertible_positiveFrameInChart hζt).contDiffAt_map_inverse hP
    exact FormCoeff.contDiff_pull.contDiffAt.comp z
      (hPi.clm_comp ((contDiffAt_framingInChart hτ hζt).comp z hζs))
  have hb : ∀ b, ContDiffAt ℝ ∞ (fun w : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e
      (u (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1)) a S).1 (ζ w) b) z :=
    fun b => (contDiffAt_piLp 2).1 hread b
  have hsum : ContDiffAt ℝ ∞ (fun w : E₃ × E₃ => ∑ b, m j b • FormCoeff.pull
      ((positiveFrameInChart g o e₀ (ζ w)).inverse.comp (framingInChart τ e₀ (ζ w)))
      ((flatCharts g o F.flatFrames).reading e
        (u (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1)) a S).1 (ζ w) b)) z :=
    ContDiffAt.sum fun b _ => (hN.clm_apply (hb b)).const_smul (m j b)
  refine hsum.congr_of_eventuallyEq ?_
  have hyc : Tendsto (fun w : E₃ × E₃ => (extChartAt (𝓡 3) p₂).symm w.2) (𝓝 z) (𝓝 y₁) :=
    ((continuousAt_extChartAt_symm'' h2).tendsto).comp (continuous_snd.tendsto z)
  filter_upwards [hyc.eventually ((F.flatFrames.eventually_mul_transpose hy hyd).and
    ((((F.flatFrames.nhds e₀).isOpen.eventually_mem hyd)).and
      ((isOpen_extChartAt_source (I := 𝓡 3) e₀).eventually_mem hys)))] with w hw
  obtain ⟨hmw, hwd, hws⟩ := hw
  set y := (extChartAt (𝓡 3) p₂).symm w.2 with hyw
  set W := flatTuple (u (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1)) a S) with hW
  have hr : ∀ b, (flatCharts g o F.flatFrames).reading e
      (u (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) p₁).symm w.1)) a S).1 (ζ w) b =
      pointCoeff (positiveFrameMap g o e₀ y) (F.flatFrames.act e₀ y (W y) b) := fun b =>
    congrArg (fun q : M => pointCoeff (positiveFrameMap g o e₀ q)
      (F.flatFrames.act e₀ q (W q) b)) ((extChartAt (𝓡 3) e₀).left_inv hws)
  conv_lhs => rw [← F.flatFrames.unact_act hwd (W y), F.flatFrames.act_unact_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, pointCoeff_framing (g := g) (o := o) hws, hmw, hr b]

/-- **The kernel of the correction is smooth** along a section that agrees with `σ` and a
section of the frames. -/
theorem contDiffOn_kernelSectionForm_correctionKernel
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hσ : ∀ x, P.proj (σ x) = x) (hσ' : ∀ y, σ' y = F.sec y y) (hV : IsOpen V₀)
    (hu : ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
      (V₀ ×ˢ (extChartAt (𝓡 3) e.1).target))
    {U : Set M} {s : M → P.E} (hsσ : ∀ x ∈ U, s x = σ x)
    (hUc : U ⊆ (extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹' V₀) (y₀ : M) (p₀ : M × M) :
    ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm (correctionKernel F τ c u σ σ') s (F.sec y₀)))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' (U ×ˢ F.dom y₀)) := by
  obtain ⟨p₁, p₂⟩ := p₀
  set f₁ := extChartAt (𝓡 3) p₁ with hf₁
  set f₂ := extChartAt (𝓡 3) p₂ with hf₂
  have hmem : ∀ z ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) (p₁, p₂)).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) (p₁, p₂)).symm ⁻¹' (U ×ˢ F.dom y₀),
      z.1 ∈ f₁.target ∧ z.2 ∈ f₂.target ∧ f₁.symm z.1 ∈ U ∧ f₂.symm z.2 ∈ F.dom y₀ := by
    intro z hz
    rw [extChartAt_prod] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have hp' : ∀ z, P.proj (σ' z) = z := fun z => by
    rw [hσ']
    exact ((F.isParallel z).2.2 z (F.mem z)).1
  -- the kernel read in the charts
  set A : E₃ × E₃ → Fin (finrank ℝ E) → Fin (finrank ℝ E) →
      (FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3) := fun z a j =>
    ∑ S, ContinuousLinearMap.smulRightL ℝ (FormCoeff.Coeff 3) (FormCoeff.Coeff 3)
      (EuclideanSpace.proj (𝕜 := ℝ) S)
      (pointCoeff (LinearMap.toContinuousLinearMap (τ (f₂.symm z.2)).toLinearMap)
        (F.flatFrames.act y₀ (f₂.symm z.2)
          (flatTuple (u (extChartAt (𝓡 3) c (f₁.symm z.1)) a S) (f₂.symm z.2)) j)) with hA
  set J : E₃ × E₃ → (E₃ × E₃ →L[ℝ] E₃ × E₃) := fun z => ContinuousLinearMap.prodMapL ℝ E₃ E₃ E₃ E₃
    ((frameChange g o p₁ c z.1).comp (positiveFrameInChart g o p₁ z.1).inverse,
      framingInverse τ p₂ z.2) with hJ
  suffices heq : ∀ z ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) (p₁, p₂)).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) (p₁, p₂)).symm ⁻¹' (U ×ˢ F.dom y₀),
      kernelReading (correctionKernel F τ c u σ σ') s (F.sec y₀) p₁ p₂ z =
        ∑ a, ∑ j, ((ContinuousLinearMap.id ℝ ℝ).smulRight
          ((F.coordinate a).smulRight (F.coordinate j))).compContinuousAlternatingMap
            ((pairForm (A z a j)).compContinuousLinearMap (J z)) by
    refine ContDiffOn.congr ?_ heq
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun j _ => ?_
    refine (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃) ℝ
      (E →L[ℝ] E →L[ℝ] ℝ) (Fin 2) ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((F.coordinate a).smulRight (F.coordinate j)))).contDiff.comp_contDiffOn fun z hz => ?_
    obtain ⟨h1, h2, hxU, hyW⟩ := hmem z hz
    have hA' : ContDiffAt ℝ ∞ (fun z => A z a j) z := ContDiffAt.sum fun S _ =>
      (ContinuousLinearMap.smulRightL ℝ (FormCoeff.Coeff 3) (FormCoeff.Coeff 3)
        (EuclideanSpace.proj (𝕜 := ℝ) S)).contDiff.contDiffAt.comp z
        (contDiffAt_pointCoeff_flatTuple hτ hV hu h1 h2 (hUc hxU).1 (hUc hxU).2 hyW a j S)
    have hJ₁ : ContDiffAt ℝ ∞
        (fun w => (frameChange g o p₁ c w).comp (positiveFrameInChart g o p₁ w).inverse) z.1 := by
      have hO : IsOpen (f₁.target ∩ f₁.symm ⁻¹' (extChartAt (𝓡 3) c).source) :=
        (continuousOn_extChartAt_symm p₁).isOpen_inter_preimage (isOpen_extChartAt_target p₁)
          (isOpen_extChartAt_source c)
      exact ((contDiffOn_frameChange (g := g) (o := o) inter_subset_left fun w hw =>
        hw.2).contDiffAt (hO.mem_nhds ⟨h1, (hUc hxU).1⟩)).clm_comp
          (ContDiffAt.comp (g := ContinuousLinearMap.inverse)
            (f := positiveFrameInChart g o p₁) z.1
            (isInvertible_positiveFrameInChart h1).contDiffAt_map_inverse
            ((contDiffOn_positiveFrameInChart p₁).contDiffAt
              ((isOpen_extChartAt_target p₁).mem_nhds h1)))
    have hJ₂ : ContDiffAt ℝ ∞ (framingInverse τ p₂) z.2 := by
      refine (ContDiffAt.comp (g := ContinuousLinearMap.inverse) (f := framingInChart τ p₂) z.2
        (inverse_framingInChart (τ := τ) h2).1.contDiffAt_map_inverse
        (contDiffAt_framingInChart hτ h2)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target p₂).mem_nhds h2] with w hw
      exact (inverse_framingInChart hw).2.symm
    have hJ' : ContDiffAt ℝ ∞ J z :=
      (ContinuousLinearMap.prodMapL ℝ E₃ E₃ E₃ E₃).contDiff.contDiffAt.comp z
        ((hJ₁.comp z contDiffAt_fst).prodMk (hJ₂.comp z contDiffAt_snd))
    exact (contDiff_alternating_compContinuousLinearMap.contDiffAt.comp z
      ((pairForm.contDiff.contDiffAt.comp z hA').prodMk hJ')).contDiffWithinAt
  intro z hz
  obtain ⟨h1, h2, hxU, hyW⟩ := hmem z hz
  set x := f₁.symm z.1 with hx
  set y := f₂.symm z.2 with hy
  set e := F.element y₀ y with he
  rw [show z = (z.1, z.2) from rfl, kernelReading_apply s (F.sec y₀) h1 h2]
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have ht : F.sec y₀ y = op e⁻¹ • σ' y := by
    rw [hσ', F.sec_eq_smul hyW, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  have hkey : ∀ w, correctionKernel F τ c u σ σ' (s x) (F.sec y₀ y) w ξ ζ =
      correctionValues F τ c u x y w ξ (adjointMap I e⁻¹ ζ) := fun w => by
    have h := equivariantKernel_apply (I := I) hσ hp' (correctionValues F τ c u) x y 1 e⁻¹ w ξ ζ
    rw [op_one, one_smul, ← ht, ← hsσ x hxU] at h
    refine h.trans ?_
    show correctionValues F τ c u x y w (adjointMap I (1 : G) ξ) (adjointMap I e⁻¹ ζ) = _
    rw [adjointMap_one_apply]
  refine (hkey _).trans ?_
  rw [correctionValues_apply]
  simp only [ContinuousAlternatingMap.sum_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
    smul_eq_mul, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hA₁ : ∀ j, A z a j = ∑ i, F.matrix e j i • correctionOperator F τ c u x y a i := fun j => by
    simp only [hA, correctionOperator, Finset.smul_sum]
    rw [Finset.sum_comm (f := fun i S => F.matrix e j i • (EuclideanSpace.proj (𝕜 := ℝ) S).smulRight
      (pointCoeff (LinearMap.toContinuousLinearMap (τ y).toLinearMap)
        (flatTuple (u (extChartAt (𝓡 3) c x) a S) y i)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [FlatFrames.act_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    rfl
  simp only [hA₁, map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.sum_mul,
    F.coordinate_adjointMap_inv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hvec : ∀ l, (((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃)
        (tangentCoordChange (𝓡 3) p₁ x x (v l).1),
      (τ y).symm (tangentCoordChange (𝓡 3) p₂ y y (v l).2)) = J z (v l) := fun l => by
    refine Prod.ext ?_ rfl
    exact (inverse_positiveFrameMap_tangentCoordChange (g := g) (o := o) (hUc hxU).1
      (f₁.map_target h1) _).trans (by rw [f₁.right_inv h1]; rfl)
  simp only [Function.comp_def, ← hvec]
  have hcomm : ∀ X a m b : ℝ, X * (a * (m * b)) = m * X * (a * b) := fun X a m b => by ring
  exact hcomm _ _ _ _

end Gauge.AxelrodSinger

end
