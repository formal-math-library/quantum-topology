/-
Equations of gauge theory under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.TurnedStretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormEquiv

/-!
# Equations of gauge theory under equivalences

Let two manifolds with bundles of quaternion algebras be equivalent.  When the equivalence is an
isometry, it keeps the anti-self-dual part of the curvature and the terms which fix the gauge.
Therefore a family of equations on the one manifold and its image on the other have the same
solutions, and the problems linearised at the solutions correspond.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage h P P'`: the problem `P'` is
  the image of the problem `P` under the equivalence `h`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.transfer`: **the problems
  correspond to each other**.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.equation_carry`: the equations
  correspond.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.fixing_carry`: the terms which fix
  the gauge correspond.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Automorphisms and rotations keep the sum of the commutators of the components. -/
theorem sum_lie_formMap {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) {V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ p q, V (p * q) = V p * V q) (a b : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ∑ k, ⁅formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a k, formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b k⁆ =
      V (∑ k, ⁅a k, b k⁆) := by
  have h1 (i l : Fin n) : ∑ k, R k i * R k l = if i = l then 1 else 0 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hR) i) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 (k : Fin n) : ⁅formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a k,
      formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b k⁆ =
        V (∑ i, ∑ l, (R k i * R k l) • ⁅a i, b l⁆) := by
    rw [formMap_apply_eq, formMap_apply_eq, Ring.lie_def, ← hV, ← hV, ← map_sub]
    congr 1
    simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum,
      smul_mul_smul_comm]
    congr 1
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [h2]
  rw [← map_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h1]

/-- The rotations of the values keep the first component. -/
theorem formMap_valueTurn_cons (R : Matrix (Fin 4) (Fin 4) ℝ) (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (p : ℍ[ℝ]) : formMap (valueTurn R) (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (WithLp.toLp 2 (Fin.cons p 0)) =
      WithLp.toLp 2 (Fin.cons (V p) 0) := by
  ext i : 1
  rw [formMap_apply_eq]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact congrArg V (PropertyP.formTurn_valueTurn_zero R _)
  · refine (congrArg V (PropertyP.formTurn_valueTurn_succ R _ i)).trans ?_
    simp

/-- The entries of the rotation of the values. -/
theorem valueTurn_apply {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i l : Fin 4) :
    valueTurn R i l = ∑ k, R k 0 * ∑ m, symbolMatrix k i m * R m l := by
  rw [valueTurn_eq_sum hR]
  simp [Matrix.sum_apply, Matrix.mul_apply]

/-- The change of one-forms depends continuously on the matrix. -/
theorem continuous_formMap {X : Type*} [TopologicalSpace X] {n : ℕ}
    {R : X → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ i l, Continuous fun x => R x i l)
    (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Continuous fun x => formMap (R x) V := by
  refine continuous_clm_apply.2 fun a => ?_
  have h1 : (fun x => formMap (R x) V a) = fun x => WithLp.toLp 2 fun i => ∑ l, R x i l • V (a l) :=
    funext fun x => PiLp.ext fun i => formMap_apply _ _ _ _
  rw [h1]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_finsetSum _ fun l _ => (hR i l).smul continuous_const)

namespace QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  (h : F'.IsEquivalence F j U K) {G' : T'.Stretch} {G : T.Stretch}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hG : ∀ x, G'.toFun x * T'.derivMatrix T j x = R x * G.toFun (j x)) {A a : M → FormSpace}
include hR hG

/-- **The terms which fix the gauge correspond.** -/
theorem fixing_carry (ha : F.forms.IsSmooth a) (x : N) :
    F'.theory.fixing G' (h.carry A)
      (fun x => formMap (T'.derivMatrix T j x) (U x).symm (a (j x))) x =
        formMap (valueTurn (R x)) (U x).symm (F.theory.fixing G A a (j x)) := by
  have h1 := h.isBundleMap.stretch G' G (R := R) fun x _ => hG x
  have h2 : G'.components (h.carry A) = fun x =>
      formMap (R x) (U x).symm (G.components A (j x)) + G'.components h.shift x :=
    funext fun x => IsBundleMap.components_eq (hG x) A
  have h3 : G'.components (fun x => formMap (T'.derivMatrix T j x) (U x).symm (a (j x))) =
      fun x => (formMap (R x) (U x).symm (G.components a (j x)) : FormSpace) := funext fun x => by
    have h4 := IsBundleMap.components_eq (b := 0) (j := j) (U := U) (hG x) a
    have h5 : G'.components (0 : N → FormSpace) x = 0 := by
      ext i : 1
      simp [G'.components_apply]
    simpa [h5] using h4
  have h4 := h1.divergence_eq (fun x _ => hR x) (h.mem_source x)
    (((F.isSmooth_components G).2 ha).isDiffAt (j x))
  ext i : 1
  rw [formMap_apply_eq]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.formTurn_valueTurn_zero (R x) _).symm)
    show (F'.stretch G').divergence (G'.components _) x +
      ∑ k, ⁅G'.components (h.carry A) x k, G'.components _ x k⁆ = (U x).symm _
    have h5 : F.theory.fixing G A a (j x) 0 = (F.stretch G).divergence (G.components a) (j x) +
      ∑ k, ⁅G.components A (j x) k, G.components a (j x) k⁆ := rfl
    have hmul (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [h.map_mul])
    rw [h3, h2, h4, h5, map_add,
      ← sum_lie_formMap (Matrix.mem_specialOrthogonalGroup_iff.1 (hR x)).1 hmul]
    have h6 (p q r : ℍ[ℝ]) : ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    simp only [PiLp.add_apply, h6, Finset.sum_add_distrib]
    abel
  · refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.formTurn_valueTurn_succ (R x) _ i).symm)
    simp

omit hR hG in
/-- **Bounded connections correspond.** -/
theorem isField_carry : F'.theory.IsField (h.carry A) ↔ F.theory.IsField A := by
  have h1 {B : N → FormSpace} (hB : F'.IsConnection B) : ∃ C, ∀ x ∈ K, ‖B x‖ ≤ C := by
    obtain ⟨C, hC⟩ := h.isCompact.exists_bound_of_continuousOn hB.1.continuous_norm.continuousOn
    exact ⟨C, fun x hx => by simpa using hC x hx⟩
  have hj : Continuous j := h.contMDiff.continuous
  have h2 (hA : F.IsConnection A) : ∃ C, ∀ x ∈ K, ‖A (j x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := h.isCompact.exists_bound_of_continuousOn
      (hA.1.continuous_norm.comp hj).continuousOn
    exact ⟨C, fun x hx => by simpa using hC x hx⟩
  refine ⟨fun ⟨hA, C, hC⟩ => ?_, fun ⟨hA, C, hC⟩ => ?_⟩
  · have hA' := h.isConnection_carry.1 hA
    obtain ⟨C', hC'⟩ := h2 hA'
    refine ⟨hA', max C C', fun y => ?_⟩
    rw [← h.apply_symm_apply y]
    by_cases hx : j.symm y ∈ K
    · exact (hC' _ hx).trans (le_max_right _ _)
    · rw [← h.carry_eq (A := A) hx]
      exact (hC _).trans (le_max_left _ _)
  · have hA' := h.isConnection_carry.2 hA
    obtain ⟨C', hC'⟩ := h1 hA'
    refine ⟨hA', max C C', fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hC' _ hx).trans (le_max_right _ _)
    · rw [h.carry_eq hx]
      exact (hC _).trans (le_max_left _ _)

variable [I.Boundaryless] [I'.Boundaryless]

/-- **The equations correspond.** -/
theorem equation_carry (hA : F.forms.IsSmooth A) (x : N) : F'.theory.equation G' (h.carry A) x =
    formMap (valueTurn (R x)) (U x).symm (F.theory.equation G A (j x)) := by
  have h1 := h.isBundleMap.stretch G' G (R := R) fun x _ => hG x
  have h2 : G'.components (h.carry A) = fun x =>
      formMap (R x) (U x).symm (G.components A (j x)) + G'.components h.shift x :=
    funext fun x => IsBundleMap.components_eq (hG x) A
  have h3 (i : Fin 3) := h1.selfDualCurvature_eq (fun x _ => hR x) (h.mem_source x)
    (((F.isSmooth_components G).2 hA).isDiffAt (j x)) i
  ext i : 1
  rw [formMap_apply_eq]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.formTurn_valueTurn_zero (R x) _).symm)
    exact (map_zero _).symm
  · refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.formTurn_valueTurn_succ (R x) _ i).symm)
    exact (congrArg (fun B => (F'.stretch G').selfDualCurvature B i x) h2).trans (h3 i)

end QuaternionBundle.IsEquivalence

namespace QuaternionBundle.IsEquivalence

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {Λ Φ : Type*}

/-- The problem `P'` is the image of the problem `P` under the equivalence.  The equivalence is an
isometry for the metrics of each parameter, and the terms and the conditions correspond. -/
structure IsImage (h : F'.IsEquivalence F j U K) (P : Problem F.theory Λ Φ)
    (P' : Problem F'.theory Λ Φ) : Prop where
  isIsometry (l : Λ) : (T'.stretch (P'.metric l)).IsIsometry (T.stretch (P.metric l)) j
  term_eq (l : Λ) {A : M → FormSpace} (x : N) : F.IsConnection A → P'.term l (h.carry A) x =
    formMap (valueTurn ((P'.metric l).turnAlong (P.metric l) j x)) (U x).symm (P.term l A (j x))
  condition_eq (l : Λ) (A : M → FormSpace) : P'.condition l (h.carry A) = P.condition l A

namespace IsImage

variable {h : F'.IsEquivalence F j U K} {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P')
include hP

/-- The frames of the two metrics correspond up to rotations. -/
theorem turnAlong_mem (l : Λ) (x : N) : (P'.metric l).turnAlong (P.metric l) j x ∈
    Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  (h.isBundleMap.stretch (P'.metric l) (P.metric l) (R := (P'.metric l).turnAlong (P.metric l) j)
    fun x _ => ((P'.metric l).turnAlong_mul (P.metric l) j x).symm).mem_specialOrthogonalGroup
      (hP.isIsometry l) (h.mem_source x)

private theorem isUnit_det_valueTurn (l : Λ) (x : N) :
    IsUnit (valueTurn ((P'.metric l).turnAlong (P.metric l) j x)).det :=
  (Matrix.isUnit_iff_isUnit_det _).1
    (IsUnit.of_mul_eq_one _ (valueTurn_mul_transpose (hP.turnAlong_mem l x)))

/-- The rotations of the values depend continuously on the parameter. -/
private theorem continuous_valueTurn [TopologicalSpace Λ]
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) (x : N) :
    Continuous fun l => valueTurn ((P'.metric l).turnAlong (P.metric l) j x) := by
  have h1 : Continuous fun l => ((P.metric l).toFun (j x))⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((hc (j x)).matrix_det.inv₀ fun l => ((P.metric l).det_pos _).ne').smul
      (hc (j x)).matrix_adjugate
  have h2 : Continuous fun l => (P'.metric l).turnAlong (P.metric l) j x :=
    ((hc' x).matrix_mul continuous_const).matrix_mul h1
  simp only [valueTurn_eq_sum (hP.turnAlong_mem _ x)]
  exact continuous_finsetSum _ fun k _ => (h2.matrix_elem k 0).smul
    (continuous_const.matrix_mul h2)

end IsImage

end Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {Λ Φ : Type*}

namespace IsImage

variable {h : F'.IsEquivalence F j U K} {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P')
include hP

omit [T2Space M] in
/-- The square integrable values which correspond. -/
private theorem exists_values (l : Λ) :
    ∃ e : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume,
      ∀ f : Lp (ImaginaryForm 4) 2 T.volume, ∀ᵐ x ∂T'.volume, toForm (e f x) =
        formMap (valueTurn ((P'.metric l).turnAlong (P.metric l) j x)) (U x).symm
          (toForm (f (j x))) := by
  refine h.exists_lpEquiv (R := fun x => valueTurn ((P'.metric l).turnAlong (P.metric l) j x))
    (fun x => (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2
      (valueTurn_mul_transpose (hP.turnAlong_mem l x))) fun i m => ?_
  have hR (i m : Fin 4) :
      StronglyMeasurable fun x => (P'.metric l).turnAlong (P.metric l) j x i m := by
    simp only [MetricFrame.Stretch.turnAlong, Matrix.mul_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun p _ => (Finset.stronglyMeasurable_fun_sum _
      fun q _ => ((P'.metric l).stronglyMeasurable_apply i q).mul
        (h.stronglyMeasurable_derivMatrix q p)).mul
          (((P.metric l).inv.stronglyMeasurable_apply p m).comp_measurable
            h.contMDiff.continuous.measurable)
  simp only [valueTurn_apply (hP.turnAlong_mem l _)]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hR k 0).mul
    (Finset.stronglyMeasurable_fun_sum _ fun m _ => stronglyMeasurable_const.mul (hR m _))

variable [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]

/-- **The problems correspond to each other.** -/
def transfer (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) : P.Transfer P' where
  map := ⟨j, j.symm, h.symm_apply_apply, h.apply_symm_apply⟩
  linear x := formEquiv (h.det_derivMatrix_pos x).ne'.isUnit (U x).symm
  shift := h.shift
  variation := h.variation
  value l x := formEquiv (hP.isUnit_det_valueTurn l x) (U x).symm
  jets := h.exists_jetEquiv.choose
  values l := (hP.exists_values l).choose
  continuous_value x :=
    continuous_formMap (fun i m => (hP.continuous_valueTurn hc hc' x).matrix_elem i m) _
  continuous_value_symm x := by
    refine (continuous_formMap
      (R := fun l => (valueTurn ((P'.metric l).turnAlong (P.metric l) j x))ᵀ)
      (fun i m => (hP.continuous_valueTurn hc hc' x).matrix_elem m i) (U x)).congr fun l => ?_
    rw [← Matrix.inv_eq_right_inv (valueTurn_mul_transpose (hP.turnAlong_mem l x))]
    rfl
  ae_iff := h.ae_iff
  linear_inclusion x d := (h.toForm_variation x d).symm
  isJet_iff := h.exists_jetEquiv.choose_spec
  coeFn_values l f := (hP.exists_values l).choose_spec f
  isField_iff A := h.isField_carry
  isGaugeEquivalent_iff _ _ := h.isGaugeEquivalent_carry
  condition_eq := hP.condition_eq
  equation_eq {A w} l x hA hw := by
    have h1 := h.equation_carry (hP.turnAlong_mem l)
      (fun x => ((P'.metric l).turnAlong_mul (P.metric l) j x).symm)
      (hA.1.add (isConnection_toForm hw)).1 x
    exact (congrArg₂ (· + ·) h1 (hP.term_eq l x (hA.1.add (isConnection_toForm hw)))).trans
      (map_add _ _ _).symm
  fixing_zero {A} l x _ := fixing_zero (P.metric l) A x
  fixing_eq {A w} l l' x hA hw := by
    have h1 := h.fixing_carry (A := A) (hP.turnAlong_mem l)
      (fun x => ((P'.metric l).turnAlong_mul (P.metric l) j x).symm) (isConnection_toForm hw).1 x
    have h2 : (fun x => toForm (h.variation x (w (j x)))) = fun x =>
        (formMap (T'.derivMatrix T j x) (U x).symm (toForm (w (j x))) : FormSpace) :=
      funext fun x => h.toForm_variation x _
    refine (congrArg (fun a => F'.theory.fixing (P'.metric l) (h.carry A) a x) h2).trans
      (h1.trans ?_)
    exact (formMap_valueTurn_cons _ _ _).trans (formMap_valueTurn_cons _ _ _).symm

end IsImage

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
