/-
Operators of Dirac type on a cylinder which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.BoundedBelow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBound

/-!
# Operators on a cylinder

An operator of Dirac type on the cylinder over a closed manifold may have the form `d/dt + D`, with
an operator `D` on the sections over the slice.  If `d/dt + D` is bounded below on paths, for
example if `D` is symmetric and bounded below, then the operator is an isomorphism.

## Main definition

* `FurtherProofs.InstantonKnot.IsCylinderOperator D ρ σ L`: the operator `L` is `d/dt + D`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsJet.coeFn_diracOperator_fieldMulL`: the values of an
  operator of Dirac type.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isInvertible_of_isCylinderOperator`: operators of
  the form `d/dt + D` are isomorphisms.
-/

open scoped ContDiff ENNReal RealInnerProductSpace
open MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion IsLayered)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem norm_le_of_inner_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {a b : X} (h : ⟪a, b⟫ = -‖a‖ ^ 2) : ‖a‖ ≤ ‖b‖ := by
  have h1 := real_inner_le_norm a (-b)
  rw [inner_neg_right, h, norm_neg, neg_neg] at h1
  nlinarith [norm_nonneg a, norm_nonneg b]

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V} {J : F.jets} {w : M → V}
  (hJ : F.IsJet J.1 w)
include hJ

/-- The norm of a smooth section of class `L²_1` as one of class `L²`. -/
private theorem norm_sq_jetValue : ‖F.jetValue J‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂T.volume :=
  PropertyP.norm_sq_eq_integral hJ.fst_ae_eq

/-- **The values of an operator of Dirac type** whose part of order zero is a multiplication and a
further term. -/
theorem MetricBundle.IsJet.coeFn_diracOperator_fieldMulL
    (γ : Fin n → V →L[ℝ] W) {A : M → V →L[ℝ] W} (hA : MemLp A ∞ T.volume)
    (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) :
    F.diracOperator γ (fieldMulL _ A hA + B) J =ᵐ[T.volume] fun x =>
      ∑ i, γ i (F.deriv i w x) + (A x (w x) + B (F.jetValue J) x) := by
  rw [MetricBundle.diracOperator_eq_add, _root_.add_apply]
  filter_upwards [hJ.coeFn_diracOperator γ, hJ.fst_ae_eq, coeFn_fieldMulL hA (F.jetValue J),
    Lp.coeFn_add (F.diracOperator γ 0 J) (fieldMulL _ A hA (F.jetValue J) + B (F.jetValue J)),
    Lp.coeFn_add (fieldMulL _ A hA (F.jetValue J)) (B (F.jetValue J))] with x h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h5, Pi.add_apply, h1, h3]
  exact congrArg (fun q => _ + (A x q + _)) h2

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {F : MetricBundle T.cylinder V} {F' : MetricBundle T.cylinder W} {F₁ : MetricBundle T S}
  {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S} {D D' : End ℝ (SmoothSection F₁)} {c : ℝ}

/-- On the cylinder the operator `L` is `d/dt + D`, where `ρ` and `σ` identify the fibres with those
over the slice. -/
def IsCylinderOperator (D : End ℝ (SmoothSection F₁)) (ρ : V ≃ₗᵢ[ℝ] S) (σ : W ≃ₗᵢ[ℝ] S)
    (L : F.jets →L[ℝ] Lp W 2 T.cylinder.volume) : Prop :=
  ∀ (K : F.jets) (u : ℝ × N → V), F.IsJet K.1 u → HasCompactSupport u →
    ∀ hv : F₁.cylinder.IsSmooth fun p => ρ (u p), ∀ᵐ p ∂T.cylinder.volume,
      σ (L K p) = F₁.cylinder.deriv 0 (fun p => ρ (u p)) p + D (hv.path p.1) p.2

namespace IsCylinderOperator

variable {L : F.jets →L[ℝ] Lp W 2 T.cylinder.volume} (hL : IsCylinderOperator D ρ σ L)
include hL

/-- The inner product with a section in the image of the operator. -/
private theorem inner_eq_integral {K : F'.jets} {w : ℝ × N → W} (hK : F'.IsJet K.1 w)
    {J : F.jets} {u : ℝ × N → V} (hJ : F.IsJet J.1 u) (hu : HasCompactSupport u) {z : ℝ × N → S}
    (hz : F₁.cylinder.IsSmooth z) (huz : (fun p => ρ (u p)) = z) :
    ⟪L J, F'.jetValue K⟫ = ∫ p, ⟪F₁.cylinder.deriv 0 z p + D (hz.path p.1) p.2, σ (w p)⟫
      ∂T.cylinder.volume := by
  subst huz
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hL J u hJ hu hz, hK.fst_ae_eq] with p h1 h2
  rw [← h1, σ.inner_map_map]
  exact congrArg _ h2

variable (hF : IsParallel F F₁.cylinder ρ.toLinearEquiv.toLinearMap) (hD : IsSliceOperator D D' c)
  (hc : 0 ≤ c)
include hF hD hc

omit [FiniteDimensional ℝ W] in
/-- **The lower bound** for smooth sections with compact support. -/
theorem mul_norm_jetValue_le {K : F.jets} {u : ℝ × N → V} (hK : F.IsJet K.1 u)
    (hu : HasCompactSupport u) : c * ‖F.jetValue K‖ ≤ ‖L K‖ := by
  have hv : F₁.cylinder.IsSmooth fun p => ρ (u p) := hF.isSmooth hK.isSmooth
  have h1 := hD.mul_integral_le hv (hu.comp_left (map_zero ρ))
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_jetValue hK, PropertyP.norm_sq_eq_integral (ae_eq_refl (L K))]
  simp only [ρ.norm_map] at h1
  refine h1.trans_eq (integral_congr_ae ?_)
  filter_upwards [hL K u hK hu hv] with p hp
  rw [← hp, σ.norm_map]

variable (hF' : IsParallel F' F₁.cylinder σ.toLinearEquiv.toLinearMap)
  {K : F'.jets} {w : ℝ × N → W} (hK : F'.IsJet K.1 w) (hw : HasCompactSupport w)
include hF' hK hw

/-- The section with which the adjoint is tested. -/
private theorem exists_jet : ∃ J : F.jets, ⟪L J, F'.jetValue K⟫ = -‖F.jetValue J‖ ^ 2 ∧
    c * ‖F'.jetValue K‖ ≤ ‖F.jetValue J‖ := by
  have hv : F₁.cylinder.IsSmooth fun p => σ (w p) := hF'.isSmooth hK.isSmooth
  have hvc : HasCompactSupport fun p => σ (w p) := hw.comp_left (map_zero σ)
  have hz := hv.cylinder_deriv_zero.add (hD.neg_symm.isSmooth hv)
  have hzc := hv.hasCompactSupport_deriv_add hvc (-D')
  have hu : F.IsSmooth _ := hF.symm.isSmooth hz
  have huc := hzc.comp_left (map_zero ρ.symm)
  obtain ⟨J, hJ⟩ := hu.exists_isJet huc
  have h1 : ‖F.jetValue J‖ ^ 2 = _ := (norm_sq_jetValue hJ).trans
    (integral_congr_ae (ae_of_all _ fun p => congrArg (· ^ 2) (ρ.symm.norm_map _)))
  have h2 := hD.neg_symm.mul_integral_le hv hvc
  have h3 := inner_eq_integral hL hK hJ huc hz (funext fun p => ρ.apply_symm_apply _)
  refine ⟨J, (h3.trans (hD.integral_inner hz hv hzc)).trans (congrArg Neg.neg ?_), ?_⟩
  · refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans h1.symm
    exact (congrArg (fun q : S => ⟪_, q⟫) (sub_eq_add_neg _ _)).trans (real_inner_self_eq_norm_sq _)
  · refine (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _) two_ne_zero).1 ?_
    simp only [σ.norm_map] at h2
    exact (mul_pow c _ 2).trans_le ((congrArg (c ^ 2 * ·) (norm_sq_jetValue hK)).trans_le
      (h2.trans_eq h1.symm))

/-- **The lower bound for the adjoint.** -/
theorem mul_norm_jetValue_le_adjoint {L' : F'.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    (hLL' : ∀ J K, ⟪L J, F'.jetValue K⟫ = ⟪F.jetValue J, L' K⟫) : c * ‖F'.jetValue K‖ ≤ ‖L' K‖ := by
  obtain ⟨J, h1, h2⟩ := exists_jet hL hF hD hc hF' hK hw
  exact h2.trans (norm_le_of_inner_eq ((hLL' J K).symm.trans h1))

end IsCylinderOperator

/-- **Operators of the form `d/dt + D` are isomorphisms** if they are bounded below on paths. -/
theorem IsParallelSymbol.isInvertible_of_isCylinderOperator {γ : Fin (n + 1) → V →L[ℝ] W}
    (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ) {R R' : ℝ} (hR : F.IsCurvatureBound R)
    (hR' : F'.IsCurvatureBound R') {τ : ℝ × N → ℝ} (hτ : IsExhaustion T.cylinder.frame τ)
    {B : Lp V 2 T.cylinder.volume →L[ℝ] Lp W 2 T.cylinder.volume} (hB : IsLayered τ B)
    (hF : IsParallel F F₁.cylinder ρ.toLinearEquiv.toLinearMap)
    (hF' : IsParallel F' F₁.cylinder σ.toLinearEquiv.toLinearMap)
    (hL : IsCylinderOperator D ρ σ (F.diracOperator γ B)) (hD : IsSliceOperator D D' c)
    (hc : 0 < c) : (F.diracOperator γ B).IsInvertible := by
  have h1 (K : F.jets) (u : ℝ × N → V) (hK : F.IsJet K.1 u) (hu : HasCompactSupport u) :=
    hL.mul_norm_jetValue_le hF hD hc.le hK hu
  have h2 (K : F'.jets) (u : ℝ × N → W) (hK : F'.IsJet K.1 u) (hu : HasCompactSupport u) :=
    hL.mul_norm_jetValue_le_adjoint hF hD hc.le hF' hK hu hγ.inner_diracOperator
  refine MetricBundle.isInvertible_diracOperator (hγ.isFredholm hγ' hR hτ hR' hB (R := 0)
    (C := c⁻¹) (fun K u hK hu _ => (le_inv_mul_iff₀ hc).2 (h1 K u hK hu)) fun K u hK hu _ =>
      (le_inv_mul_iff₀ hc).2 (h2 K u hK hu)) hc h1 h2

end FurtherProofs.InstantonKnot
