/-
Equations of gauge theory for two bundles over the same four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.TurnedEnds.Basic

/-!
# Equations of two bundles over the same four-manifold

An isomorphism of two bundles carries connections along.  It keeps bounded connections, gauge
equivalence and the equation of anti-self-duality with gauge fixing, for all metrics.  So problems
of gauge theory correspond if their terms and conditions do.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.carry`: the connections which correspond.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.IsImage h P P'`: the terms and the
  conditions of the problems `P` and `P'` correspond.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.IsImage.transfer`: **the problems
  correspond**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn

section Connections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsTurn F U b)
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The connections which correspond. -/
def carry (_ : F'.IsTurn F U b) :
    (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) ≃ (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) where
  toFun A x := formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x
  invFun A x := formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x - b x)
  left_inv A := funext fun x => by
    beta_reduce
    rw [add_sub_cancel_right, formMap_formMap]
    simp
  right_inv A := funext fun x => by
    beta_reduce
    rw [formMap_formMap]
    simp

theorem carry_apply (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    h.carry A x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x := rfl

theorem norm_carry_sub (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    ‖h.carry A x - h.carry B x‖ = ‖A x - B x‖ := by
  rw [carry_apply, carry_apply, add_sub_add_right_eq_sub, ← map_sub, norm_formMap_one]

theorem isGaugeEquivalent_carry :
    F'.IsGaugeEquivalent (h.carry A) (h.carry B) ↔ F.IsGaugeEquivalent A B :=
  h.isBundleMap.isGaugeEquivalent_iff (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
    rfl rfl

variable [FiniteDimensional ℝ E]

theorem isConnection_carry : F'.IsConnection (h.carry A) ↔ F.IsConnection A :=
  h.isBundleMap.isConnection_iff (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive rfl rfl

end Connections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} (h : F'.IsTurn F U b) {A a : M → FormSpace}
include h

/-- Bounded connections correspond. -/
theorem isField_carry : F'.theory.IsField (h.carry A) ↔ F.theory.IsField A := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  refine and_congr h.isConnection_carry ⟨fun ⟨D, hD⟩ => ⟨D + C, fun x => ?_⟩,
    fun ⟨D, hD⟩ => ⟨D + C, fun x => ?_⟩⟩
  · rw [← norm_formMap_one (U x).symm]
    have h1 := norm_sub_le (h.carry A x) (b x)
    rw [h.carry_apply, add_sub_cancel_right] at h1
    exact h1.trans (add_le_add (hD x) (hC x))
  · refine (norm_add_le _ _).trans (add_le_add ?_ (hC x))
    rw [norm_formMap_one]
    exact hD x

omit [FiniteDimensional ℝ E] in
/-- The bundles for another metric. -/
private theorem isBundleMap_stretch (G : T.Stretch) :
    (F'.stretch G).IsBundleMap (F.stretch G) (.refl M) U (fun _ => 1) (G.components b) :=
  h.isBundleMap.stretch G G fun _ _ => (mul_one _).trans (one_mul _).symm

omit [FiniteDimensional ℝ E] in
private theorem components_carry (G : T.Stretch) (A : M → FormSpace) : G.components (h.carry A) =
    fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (G.components A x) + G.components b x :=
  funext fun _ => IsBundleMap.components_eq (j := .refl M) (B := fun _ => 1) (R := fun _ => 1)
    ((mul_one _).trans (one_mul _).symm) A

/-- **The equations correspond.** -/
theorem equation_carry [T2Space M] [I.Boundaryless] (G : T.Stretch) (hA : F.forms.IsSmooth A)
    (x : M) : F'.theory.equation G (h.carry A) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.theory.equation G A x) := by
  have h1 (i m : Fin 4) := (h.isBundleMap_stretch G).curvature_eq (x := x) (fun _ _ => one_mem _)
    trivial (((F.isSmooth_components G).2 hA).isDiffAt x) i m
  ext i : 1
  rw [formMap_one_apply]
  refine Fin.cases (map_zero _).symm (fun i => ?_) i
  show (F'.stretch G).selfDualCurvature (G.components (h.carry A)) i x =
    (U x).symm ((F.stretch G).selfDualCurvature (G.components A) i x)
  rw [h.components_carry]
  have h2 (i m : Fin 4) : (F'.stretch G).curvature (fun x => formMap 1
      ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (G.components A x) + G.components b x) i m x =
        (U x).symm ((F.stretch G).curvature (G.components A) i m x) := by
    refine (h1 i m).trans ?_
    simp [Matrix.one_apply]
  simp only [selfDualCurvature, h2, PropertyP.selfDual, map_add]

/-- **The terms which fix the gauge correspond.** -/
theorem fixing_carry [T2Space M] (G : T.Stretch) (ha : F.forms.IsSmooth a) (x : M) :
    F'.theory.fixing G (h.carry A) (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.theory.fixing G A a x) := by
  have h1 := (h.isBundleMap_stretch G).divergence_eq (x := x) (fun _ _ => one_mem _)
    trivial (((F.isSmooth_components G).2 ha).isDiffAt x)
  have h2 : G.components (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) =
      fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (G.components a x) : FormSpace) :=
    funext fun x => by
      ext i : 1
      simp only [G.components_apply, formMap_one_apply, map_sum, map_smul]
  ext i : 1
  rw [formMap_one_apply]
  refine Fin.cases ?_ (fun i => (map_zero _).symm) i
  show (F'.stretch G).divergence (G.components _) x +
    ∑ k, ⁅G.components (h.carry A) x k, G.components _ x k⁆ = (U x).symm
      ((F.stretch G).divergence (G.components a) x +
        ∑ k, ⁅G.components A x k, G.components a x k⁆)
  rw [h2, h.components_carry]
  refine (congrArg (· + _) h1).trans ?_
  simp only [OpenPartialHomeomorph.refl_apply, id_eq, map_add, map_sum, PiLp.add_apply,
    formMap_one_apply, Ring.lie_def, map_sub, h.symm_mul, add_mul, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

omit h

variable {Λ Φ : Type*}

/-- The problem `P'` is the image of the problem `P`: the metrics are the same, and the terms and
the conditions correspond. -/
structure IsImage (h : F'.IsTurn F U b) (P : Problem F.theory Λ Φ) (P' : Problem F'.theory Λ Φ) :
    Prop where
  metric_eq : P'.metric = P.metric
  term_eq (l : Λ) {A : M → FormSpace} (x : M) : F.IsConnection A → P'.term l (h.carry A) x =
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A x)
  condition_eq (l : Λ) (A : M → FormSpace) : P'.condition l (h.carry A) = P.condition l A

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {h : F'.IsTurn F U b} {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The solutions correspond.** -/
theorem IsImage.equation_carry (hP : h.IsImage P P') (l : Λ) (hA : F.IsConnection A) (x : M) :
    P'.equation (l, h.carry A) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.equation (l, A) x) := by
  have h1 := h.equation_carry (P'.metric l) hA.1 x
  rw [Problem.equation, Problem.equation, h1, hP.term_eq l x hA, map_add, hP.metric_eq]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [I.Boundaryless] in
private theorem IsImage.fixing_carry (hP : h.IsImage P P') (l : Λ) {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsSmooth w) (x : M) : F'.theory.fixing (P'.metric l) (h.carry A)
      (fun x => toForm (h.variation x (w x))) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (F.theory.fixing (P.metric l) A (fun x => toForm (w x)) x) := by
  simp only [h.toForm_variation, hP.metric_eq]
  exact h.fixing_carry (A := A) (P.metric l) (isConnection_toForm hw).1 x

/-- **The problems correspond to each other.** -/
def IsImage.transfer (hP : h.IsImage P P') : P.Transfer P' where
  map := .refl M
  linear x := formEquiv (A := 1) (by simp) (U x).symm
  shift := b
  variation := h.variation
  value _ x := formEquiv (A := 1) (by simp) (U x).symm
  jets := h.exists_jetEquiv.choose
  values _ := h.exists_lpEquiv.choose
  continuous_value _ := continuous_const
  continuous_value_symm _ := continuous_const
  ae_iff _ := .rfl
  linear_inclusion x d := (h.toForm_variation x d).symm
  isJet_iff := h.exists_jetEquiv.choose_spec.1
  coeFn_values _ f := (h.exists_lpEquiv.choose_spec f).mono fun x hx =>
    (congrArg toForm hx).trans (h.toForm_variation x _)
  isField_iff _ := h.isField_carry
  isGaugeEquivalent_iff _ _ := h.isGaugeEquivalent_carry
  condition_eq := hP.condition_eq
  equation_eq l x hA hw := hP.equation_carry l (hA.1.add (isConnection_toForm hw)) x
  fixing_zero {A} l x _ := fixing_zero (P.metric l) A x
  fixing_eq l _ x _ hw := hP.fixing_carry l hw x

end FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn
