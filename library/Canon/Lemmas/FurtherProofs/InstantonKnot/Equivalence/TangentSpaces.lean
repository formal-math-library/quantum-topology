/-
Tangent spaces of spaces of solutions under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameRotation

/-!
# Tangent spaces under equivalences

A problem and its image under an equivalence of bundles have the same solutions, and the linearised
problems correspond.  Therefore the tangent spaces correspond, with their inner products.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.sections`: the smooth one-forms of
  class `L²_1` which correspond.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.directions`: the directions which
  correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.product_eq`: inner products.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.mem_tangentSpace_iff`: **the
  tangent spaces correspond**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.exists_frameAt_eq`: their
  chosen bases correspond up to rotations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence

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
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K)

/-- The smooth forms which correspond. -/
def sections : F.imaginaryForms.smoothSections ≃ₗ[ℝ] F'.imaginaryForms.smoothSections where
  toFun w := ⟨fun x => h.variation x (w.1 (j x)), _,
    (h.exists_jetEquiv.choose_spec _ _).2 (MetricBundle.isJet_smoothJet w)⟩
  invFun w := ⟨fun y => (h.variation (j.symm y)).symm (w.1 (j.symm y)),
    h.exists_jetEquiv.choose.symm (F'.imaginaryForms.smoothJet w), by
      refine (h.exists_jetEquiv.choose_spec _ _).1 ?_
      have h1 := MetricBundle.isJet_smoothJet w
      rw [h.exists_jetEquiv.choose.apply_symm_apply]
      refine (congrArg (F'.imaginaryForms.IsJet _) (funext fun x => ?_)).mp h1
      rw [h.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]⟩
  map_add' w v := Subtype.ext (funext fun x => (h.variation x).map_add (w.1 (j x)) (v.1 (j x)))
  map_smul' c w := Subtype.ext (funext fun x => (h.variation x).map_smul c (w.1 (j x)))
  left_inv w := Subtype.ext (funext fun y => by
    show (h.variation (j.symm y)).symm (h.variation (j.symm y) (w.1 (j (j.symm y)))) = w.1 y
    rw [ContinuousLinearEquiv.symm_apply_apply, h.apply_symm_apply])
  right_inv w := Subtype.ext (funext fun x => by
    show h.variation x ((h.variation (j.symm (j x))).symm (w.1 (j.symm (j x)))) = w.1 x
    rw [h.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply])

theorem smoothJet_sections (w : F.imaginaryForms.smoothSections) :
    F'.imaginaryForms.smoothJet (h.sections w) =
      h.exists_jetEquiv.choose (F.imaginaryForms.smoothJet w) :=
  Subtype.ext ((MetricBundle.isJet_smoothJet (h.sections w)).eq
    ((h.exists_jetEquiv.choose_spec _ _).2 (MetricBundle.isJet_smoothJet w) :))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
/-- Rotations of the frames and isomorphisms of the fibres keep inner products. -/
private theorem inner_formMap {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a b : FormSpace) :
    ⟪formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a, formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b⟫ = ⟪a, b⟫ := by
  have h1 (a : FormSpace) : ‖formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a‖ = ‖a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [formMap_apply_eq, LinearIsometryEquiv.norm_map]
    exact PropertyP.sum_norm_sum_smul_sq hR a
  exact (⟨(formMap R (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).toLinearMap, h1⟩ :
    FormSpace →ₗᵢ[ℝ] FormSpace).inner_map_map a b

/-- Isomorphisms of the first components keep zero. -/
private theorem mk_eq_zero_iff {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] (e : X ≃L[ℝ] Y) (w : X × Z) :
    (e w.1, w.2) = 0 ↔ w = 0 := by
  rw [Prod.mk_eq_zero, e.map_eq_zero_iff, Prod.ext_iff]
  rfl

variable {h} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **Inner products correspond.** -/
theorem IsImage.product_eq (hP : h.IsImage P P') (l v v' : Λ) (a b : M → FormSpace) :
    P'.product l (v, fun x => formMap (T'.derivMatrix T j x) (U x).symm (a (j x)))
      (v', fun x => formMap (T'.derivMatrix T j x) (U x).symm (b (j x))) =
        P.product l (v, a) (v', b) := by
  have h1 (a : M → FormSpace) (x : N) : (P'.metric l).components
      (fun x => (formMap (T'.derivMatrix T j x) (U x).symm (a (j x)) : FormSpace)) x =
        formMap ((P'.metric l).turnAlong (P.metric l) j x) (U x).symm
          ((P.metric l).components a (j x)) := by
    have h4 := IsBundleMap.components_eq (b := 0) (j := j) (U := U)
      ((P'.metric l).turnAlong_mul (P.metric l) j x).symm a
    have h5 : (P'.metric l).components (0 : N → FormSpace) x = 0 := by
      ext i : 1
      simp [(P'.metric l).components_apply]
    simpa [h5] using h4
  refine congrArg (⟪toEuclidean v, toEuclidean v'⟫ + ·) ?_
  have h2 := (hP.isIsometry l).setIntegral_image (s := univ) (by rw [h.source_eq])
    fun y => ⟪(P.metric l).components a y, (P.metric l).components b y⟫
  have h3 : j '' univ = univ := eq_univ_of_forall fun y => ⟨_, mem_univ _, h.apply_symm_apply y⟩
  rw [h3, setIntegral_univ, setIntegral_univ] at h2
  refine Eq.trans ?_ h2.symm
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [h1, h1]
  exact inner_formMap (Matrix.mem_specialOrthogonalGroup_iff.1 (hP.turnAlong_mem l x)).1 _ _ _

variable (h) (Λ) in
omit [FiniteDimensional ℝ Λ] in
/-- The directions which correspond. -/
def directions : (Λ × F.imaginaryForms.smoothSections) ≃ₗ[ℝ] Λ × F'.imaginaryForms.smoothSections :=
  (LinearEquiv.refl ℝ Λ).prodCongr h.sections

omit [FiniteDimensional ℝ Λ] in
theorem direction_directions (y : Λ × F.imaginaryForms.smoothSections) :
    Problem.direction (h.directions Λ y) = (y.1, fun x =>
      formMap (T'.derivMatrix T j x) (U x).symm ((Problem.direction y).2 (j x))) :=
  Prod.ext rfl (funext fun x => h.toForm_variation x _)

section Frames

variable (hP : h.IsImage P P') (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {l : Λ} {A : M → FormSpace}
  (hA : P.IsSolution (l, A))
include hP hc hc' hA

omit [FiniteDimensional ℝ Λ] in
/-- **The linearised problems correspond.** -/
theorem IsImage.linearization_carry (v : Λ) (J : F.imaginaryForms.jets) :
    P'.linearization (l, h.carry A) (v, (hP.transfer hc hc').jets J) =
      ((hP.transfer hc hc').values l (P.linearization (l, A) (v, J)).1,
        (P.linearization (l, A) (v, J)).2) := by
  have key (e : P.Isomorphism P') (h0 : e.pairs (l, A) = (l, h.carry A)) :
      P'.linearization (l, h.carry A) (v, e.jets J) =
        (e.values l (P.linearization (l, A) (v, J)).1, (P.linearization (l, A) (v, J)).2) := by
    rw [← h0, e.linearization_pairs hA]
    exact e.operators_apply l _ v J
  exact key (hP.transfer hc hc').isomorphism rfl

omit [FiniteDimensional ℝ Λ] in
/-- **The tangent spaces correspond.** -/
theorem IsImage.mem_tangentSpace_iff (y : Λ × F.imaginaryForms.smoothSections) :
    h.directions Λ y ∈ P'.tangentSpace (l, h.carry A) ↔ y ∈ P.tangentSpace (l, A) := by
  have h1 := (congrArg (fun J => P'.linearization (l, h.carry A) (y.1, J))
    (smoothJet_sections h y.2)).trans (hP.linearization_carry hc hc' hA y.1 _)
  exact (Eq.congr_left h1).trans (mk_eq_zero_iff ((hP.transfer hc hc').values l)
    (P.linearization (l, A) (y.1, F.imaginaryForms.smoothJet y.2)))

/-- **Orthonormal bases of the tangent spaces correspond.** -/
theorem IsImage.isFrameAt_iff {k : ℕ} {b : Fin k → Λ × F.imaginaryForms.smoothSections} :
    P'.IsFrameAt (l, h.carry A) (fun i => h.directions Λ (b i)) ↔ P.IsFrameAt (l, A) b := by
  have h1 : P'.tangentSpace (l, h.carry A) =
      (P.tangentSpace (l, A)).map (h.directions Λ).toLinearMap := by
    refine Submodule.ext fun y => ⟨fun hy => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := (h.directions Λ).surjective y
      exact ⟨y, (hP.mem_tangentSpace_iff hc hc' hA y).1 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hP.mem_tangentSpace_iff hc hc' hA y).2 hy
  have h2 : Submodule.span ℝ (range fun i => h.directions Λ (b i)) =
      (Submodule.span ℝ (range b)).map (h.directions Λ).toLinearMap := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  have h3 (y y' : Λ × F.imaginaryForms.smoothSections) : P'.product l
      (Problem.direction (h.directions Λ y)) (Problem.direction (h.directions Λ y')) =
        P.product l (Problem.direction y) (Problem.direction y') := by
    rw [direction_directions, direction_directions]
    exact hP.product_eq l _ _ _ _
  refine ⟨fun hb => ⟨?_, fun i m => (h3 _ _).symm.trans (hb.product_eq i m)⟩,
    fun hb => ⟨?_, fun i m => (h3 _ _).trans (hb.product_eq i m)⟩⟩
  · exact Submodule.map_injective_of_injective (h.directions Λ).injective
      (h2.symm.trans (hb.span_eq.trans h1))
  · rw [h2, hb.span_eq, h1]

/-- **The chosen bases of the tangent spaces** correspond up to a rotation. -/
theorem IsImage.exists_frameAt_eq (k : ℕ) {L : Set M} (hL : IsCompact L)
    (hG : ∀ x ∉ L, (P.metric l).toFun x = 1) :
    ∃ (e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × F.imaginaryForms.smoothSections)
      (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) = P.frameAt (l, A) k i) ∧ ∀ i,
          h.directions Λ (e (R (EuclideanSpace.basisFun (Fin k) ℝ i))) =
            P'.frameAt (l, h.carry A) k i := by
  by_cases h0 : ∃ b : Fin k → Λ × F.imaginaryForms.smoothSections, P.IsFrameAt (l, A) b
  · have h1 : ∃ b : Fin k → Λ × F'.imaginaryForms.smoothSections,
        P'.IsFrameAt (l, h.carry A) b :=
      h0.imp' _ fun b hb => (hP.isFrameAt_iff hc hc' hA).2 hb
    have h2 : P.IsFrameAt (l, A) (P.frameAt (l, A) k) := by
      rw [Problem.frameAt, dif_pos h0]
      exact h0.choose_spec
    have h3 : P'.IsFrameAt (l, h.carry A) (P'.frameAt (l, h.carry A) k) := by
      rw [Problem.frameAt, dif_pos h1]
      exact h1.choose_spec
    have h4 (i : Fin k) := (h.directions Λ).apply_symm_apply (P'.frameAt (l, h.carry A) k i)
    obtain ⟨e, R, he, hR⟩ := h2.exists_isometry
      ((hP.isFrameAt_iff hc hc' hA (b := fun i => (h.directions Λ).symm
        (P'.frameAt (l, h.carry A) k i))).1 ((funext h4).symm ▸ h3)) hL hG
    exact ⟨e, R, he, fun i => (congrArg _ (hR i)).trans (h4 i)⟩
  · have h1 : ¬∃ b : Fin k → Λ × F'.imaginaryForms.smoothSections,
        P'.IsFrameAt (l, h.carry A) b := fun ⟨b, hb⟩ => h0 ⟨fun i => (h.directions Λ).symm (b i),
      (hP.isFrameAt_iff hc hc' hA).1 (by simpa using hb)⟩
    refine ⟨0, .refl ℝ _, fun i => ?_, fun i => ?_⟩
    · rw [Problem.frameAt, dif_neg h0]
      rfl
    · rw [Problem.frameAt, dif_neg h1]
      exact map_zero _

end Frames

end FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence
