/-
Complex linear operators along paths of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComparedTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTrajectories

/-!
# Complex linear operators along paths of connections

The complex linear part of the linearised equation along a path of connections with limits, over a
closed three-orbifold, is moved to the operator `∂̄ + ∂̄*` of the path at another time.  The terms
of order zero slide, and the operators between the two are complex linear.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsPathBetween`: paths of connections with limits.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.complexTerm`: the terms of order zero.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPathBetween.exists_isSlidingTerm_hessian`: the
  Hessians along such a path.
* `FurtherProofs.Orbifold.SlowOperators.exists_isFamily_complexTerm`: **the operators** are a
  family whose terms depend on two times.
-/

open Filter Module Set UniformSpace
open scoped Manifold NNReal Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (IsBoundedTerm IsPathOperator IsSlidingTerm IsSwitch continuous_of_tendsto
  exists_isSlidingTerm_path isBoundedTerm_id isDirac_neg isSwitch_switchTime switchTime withEnds)

section Abstract

variable {S : Type*}

section Linear

variable [AddCommGroup S] [Module ℝ S] {J D H : End ℝ S}

/-- The difference of a complex linear operator and of another one. -/
private theorem sub_comm_of_comm (h : ∀ u, D (J u) = J (D u)) (u : S) :
    (-H) (J u) - (D - H) (J u) = J ((-H) u - (D - H) u) := by
  simp only [LinearMap.neg_apply, LinearMap.sub_apply, map_neg, map_sub, h]
  abel

private theorem complexHomotopy_comm (hJ : ∀ u, J (J u) = -u) (u : S) :
    complexHomotopy J D 1 (J u) = J (complexHomotopy J D 1 u) := by
  simp only [complexHomotopy, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sub, map_neg, map_smul, hJ]
  module

private theorem smul_add_smul_comm {k k' : End ℝ S}
    (h : ∀ u, (-H) (J u) - k (J u) = J ((-H) u - k u))
    (h' : ∀ u, (-H) (J u) - k' (J u) = J ((-H) u - k' u)) (r : ℝ) (u : S) :
    (-H) (J u) - ((1 - r) • k + r • k') (J u) = J ((-H) u - ((1 - r) • k + r • k') u) := by
  have h1 (w : S) : (-H) w - ((1 - r) • k + r • k') w =
      (1 - r) • ((-H) w - k w) + r • ((-H) w - k' w) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [h1, h1, h, h', map_add, map_smul, map_smul]

end Linear

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Terms between two complex linear operators slide. -/
private theorem exists_isSlidingTerm_complex {T J p P P' : End ℝ S}
    {hT : SpectralFlow.SolvableOperator T} {D D' : EReal → End ℝ S} (hP : P' = P)
    (hD : ∃ B, IsSlidingTerm hT (fun _ q => D q - P') B)
    (hD' : ∃ B, IsSlidingTerm hT (fun _ q => D' q - P') B) (hJ : IsBoundedTerm hT J)
    (hp : IsBoundedTerm hT p) (hR : IsBoundedTerm hT (P + J ∘ₗ P ∘ₗ J)) {θ : EReal → ℝ}
    (hθ : IsSwitch θ) : ∃ K, IsSlidingTerm hT (fun a q => (1 - θ a) •
      (complexHomotopy J (D q) 1 - P') + θ a • (dolbeaultPart J p (D' q) - P')) K := by
  subst hP
  obtain ⟨_, h⟩ := hD
  obtain ⟨_, h'⟩ := hD'
  have hk := hp.add (hJ.comp (hp.comp hJ))
  obtain ⟨_, k₁⟩ := h.exists_smul_comp isBoundedTerm_id isBoundedTerm_id
    (hθ.const_add_mul (1 / 2) (-(1 / 2)))
  obtain ⟨_, k₂⟩ := h.exists_smul_comp hJ hJ (hθ.const_add_mul (-(1 / 2)) (1 / 2))
  obtain ⟨_, k₃⟩ := h'.exists_smul_comp ((isBoundedTerm_id.add hk).smul (1 / 2)) isBoundedTerm_id hθ
  obtain ⟨_, k₄⟩ := h'.exists_smul_comp (((hk.sub isBoundedTerm_id).smul (1 / 2)).comp hJ) hJ hθ
  obtain ⟨_, k₅⟩ := (hR.smul (-(1 / 2))).exists_isSlidingTerm
  obtain ⟨_, k₆⟩ := ((hk.comp hR).smul (1 / 2)).exists_isSlidingTerm
  obtain ⟨_, k₆⟩ := k₆.exists_smul_comp isBoundedTerm_id isBoundedTerm_id hθ
  refine ⟨_, (congrArg (IsSlidingTerm hT · _) (funext fun a => funext fun q =>
    LinearMap.ext fun u => ?_)).mp (((((k₁.add k₂).add k₃).add k₄).add k₅).add k₆)⟩
  simp only [dolbeaultPart, complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub, map_smul]
  module

/-- The complex linear part of a symmetric operator is symmetric. -/
private theorem isSymmetric_complexHomotopy {J D : End ℝ S} (hJ : ∀ u w, ⟪J u, w⟫ = -⟪u, J w⟫)
    (hD : D.IsSymmetric) (r : ℝ) : (complexHomotopy J D r).IsSymmetric := fun u w => by
  have hD' (u w : S) : ⟪D u, w⟫ = ⟪u, D w⟫ := hD u w
  simp [complexHomotopy, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hJ,
    hD']

private theorem inner_smul_add_smul {k k' l l' : End ℝ S} (hk : ∀ u w, ⟪k u, w⟫ = ⟪u, k' w⟫)
    (hl : ∀ u w, ⟪l u, w⟫ = ⟪u, l' w⟫) (r s : ℝ) (u w : S) :
    ⟪(r • k + s • l) u, w⟫ = ⟪u, (r • k' + s • l') w⟫ := by
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hk, hl]

end Abstract

section Path

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The path `a` of connections is bounded with all its derivatives and tends uniformly to the
connections `X` and `Y`. -/
structure QuaternionBundle.IsPathBetween (F : QuaternionBundle T)
    (X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    Prop where
  isConnectionPath : F.IsConnectionPath a
  exists_orderSize_le (m : ℕ) :
    ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤ C
  isConnection_left : F.IsConnection X
  isConnection_right : F.IsConnection Y
  tendsto_left : TendstoUniformly a X atBot
  tendsto_right : TendstoUniformly a Y atTop

namespace QuaternionBundle.IsPathBetween

variable (h : F.IsPathBetween X Y a)
include h

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] in
theorem isConnection_withEnds (q : EReal) : F.IsConnection (withEnds X Y a q) := by
  induction q with
  | bot => exact h.isConnection_left
  | coe t => exact h.isConnectionPath.isConnection t
  | top => exact h.isConnection_right

/-- **The Hessians along a path between two connections** slide. -/
theorem exists_isSlidingTerm_hessian (S : SliceTerm F) {b c}
    (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian F.isConnection_zero.1) b c) :
    ∃ K, IsSlidingTerm hT.solvableOperator
      (fun _ q => S.hessian (h.isConnection_withEnds q) - F.hessian F.isConnection_zero.1) K := by
  have hc := h.isConnection_withEnds
  have h0 := S.exists_isOrderZero_hessian F.isConnection_zero h.isConnectionPath
    h.exists_orderSize_le hT
  have h1 : Continuous fun q => S.limitTerm (hc q) := by
    obtain ⟨β, hβ⟩ := h0
    exact continuous_of_tendsto (β.continuous.congr fun t => DFunLike.coe_injective
      (Completion.ext (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
        fun u => by
          rw [hβ.apply_coe, S.limitTerm_coe, QuaternionBundle.hessian_eq_operator]
          rfl)) (S.tendsto_limitTerm (fun t => hc t) (hc ⊥) h.tendsto_left)
      (S.tendsto_limitTerm (fun t => hc t) (hc ⊤) h.tendsto_right)
  exact exists_isSlidingTerm_path (b := ⟨_, h1⟩) h0 (S.isBoundedTerm_hessian_sub hT (hc ⊥))
    (S.isBoundedTerm_hessian_sub hT (hc ⊤)) fun q u => by
      rw [QuaternionBundle.hessian_eq_operator]
      exact S.limitTerm_coe (hc q) u

end QuaternionBundle.IsPathBetween

end Path

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceDatum.UnitForm.IsSmooth

/-- The complex linear parts of the perturbed Hessians along a path between two connections, moved
to `∂̄ + ∂̄*` at another time, as terms of order zero. -/
def complexTerm (hv : v.IsSmooth) (h : N.bundle.IsPathBetween Y Z a) (p q : EReal) :
    End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  (1 - switchTime p) • (complexHomotopy hv.isComplexField.sections.toLinearMap
      (N.term.hessian (h.isConnection_withEnds q)) 1 -
        N.bundle.hessian N.bundle.isConnection_zero.1) +
    switchTime p • (hv.dolbeaultHessian (h.isConnection_withEnds q).1 -
      N.bundle.hessian N.bundle.isConnection_zero.1)

variable {hv : v.IsSmooth} (h : N.bundle.IsPathBetween Y Z a)

/-- The operators with these terms are complex linear. -/
theorem isComplexTerm_complexTerm (p q : EReal) : hv.IsComplexTerm (hv.complexTerm h p q) :=
  smul_add_smul_comm (J := hv.isComplexField.sections.toLinearMap)
    (sub_comm_of_comm (complexHomotopy_comm hv.sections_sections))
    (sub_comm_of_comm (hv.dolbeaultHessian_comm _)) _

private theorem exists_isSlidingTerm_complexTerm :
    ∃ K, IsSlidingTerm N.solvableOperator (hv.complexTerm h) K := by
  obtain ⟨_, _, h0⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  have hT := isDirac_neg h0
  have h1 (q : EReal) : (0 : SliceTerm N.bundle).hessian (h.isConnection_withEnds q) =
      N.bundle.hessian (h.isConnection_withEnds q).1 := add_zero _
  have h2 := h.exists_isSlidingTerm_hessian 0 hT
  simp only [h1] at h2
  have hJ := hv.isBoundedTerm hT
  exact exists_isSlidingTerm_complex (QuaternionBundle.hessian_eq_operator _)
    (h.exists_isSlidingTerm_hessian N.term hT) h2 hJ.1
    (N.bundle.isFieldTerm_functionPart.isBoundedTerm hT) hJ.2 isSwitch_switchTime

private theorem exists_inner_complexTerm : ∃ k : EReal → EReal → End ℝ (SmoothSection _),
    ∀ p q u w, ⟪hv.complexTerm h p q u, w⟫ = ⟪u, k p q w⟫ := by
  have hJ (u w : SmoothSection N.bundle.imaginaryPairs) :
      ⟪hv.isComplexField.sections u, w⟫ = -⟪u, hv.isComplexField.sections w⟫ := by
    rw [← hv.isComplexField.sections.inner_map_map, hv.sections_sections, inner_neg_left]
  have h0 (q : EReal) := (hv.isBoundedTerm_dolbeaultHessian (h.isConnection_withEnds q).1).2
  exact ⟨_, fun p q => inner_smul_add_smul ((isSymmetric_complexHomotopy hJ
    (SliceTerm.isSymmetric_hessian (h.isConnection_withEnds q)) 1).sub
      (QuaternionBundle.isSymmetric_hessian N.bundle.isConnection_zero.1))
    (h0 q).choose_spec.2 _ _⟩

end SliceDatum.UnitForm.IsSmooth

/-- **The operators** between the complex linear part of the linearised equation and `∂̄ + ∂̄*` are
a family whose terms depend on two times. -/
theorem SlowOperators.exists_isFamily_complexTerm {hv : v.IsSmooth} {X : Type*} [AddCommGroup X]
    [Module ℝ X] (𝒮 : SlowOperators hv X) (h : N.bundle.IsPathBetween Y Z a)
    {D : EReal → EReal → X → X} (hD : ∀ p q, IsPathOperator
      (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t => hv.complexTerm h (t + p) (t + q)) 𝒮.path (D p q)) :
    ∃ k K, 𝒮.IsFamily (hv.complexTerm h) k K D := by
  obtain ⟨K, hK⟩ := SliceDatum.UnitForm.IsSmooth.exists_isSlidingTerm_complexTerm (hv := hv) h
  obtain ⟨k, hk⟩ := SliceDatum.UnitForm.IsSmooth.exists_inner_complexTerm (hv := hv) h
  exact ⟨k, K, hK, hK.adjoint_apply hk, hD⟩

end FurtherProofs.Orbifold
