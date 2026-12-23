/-
Families of equations with respect to the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Models
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl

/-!
# Families of equations in other frames

A bundle of quaternion algebras over a manifold with frames is the same bundle for the frames of
another metric, which is changed on a compact set.  So the identity is an equivalence of the two,
and a family of metrics and perturbations has an image, the same family in the other frames.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.stretch`: **the family in the frames of another metric**.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isEquivalence_stretch`: the identity is an
  equivalence.
* `FurtherProofs.InstantonKnot.Family.isImage_stretch`: **the problems correspond**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {K : Set M}

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) {G : T.Stretch}

private theorem derivMatrix_refl (x : M) :
    (T.stretch G).derivMatrix T (OpenPartialHomeomorph.refl M) x = G.toFun x := by
  refine T.eq_of_sum_smul_frame_eq (x := x) fun i => ?_
  refine (MetricFrame.mfderiv_frame_eq_sum (T.stretch G) T _ x i).symm.trans ?_
  show mfderiv I I id x (∑ l, G.toFun x i l • T.frame l x) = _
  rw [mfderiv_id]
  rfl

variable [T2Space M] (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **The identity is an equivalence** between the bundles with the frames of two metrics. -/
theorem isEquivalence_stretch :
    (F.stretch G).IsEquivalence F (.refl M) (fun _ => .refl ℝ ℍ[ℝ]) K where
  source_eq := rfl
  target_eq := rfl
  isPositive := ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ =>
    ⟨G.toFun x, G.det_pos x, fun i => by
      show mfderiv I I id x (∑ l, G.toFun x i l • T.frame l x) = _
      rw [mfderiv_id]
      rfl⟩⟩
  map_mul _ _ _ := rfl
  isCovered := fun k l x hx hk hl =>
    F.toMetricBundle.isIdentification_refl.isCovered k l x hx hk hl
  isCompact := hK
  isIdentification := .of_forall fun x hx => by
    have hU := hK.isClosed.isOpen_compl
    refine ⟨.ofSet Kᶜ hU, interior_subset hx.2, .of_forall fun _ => rfl, ?_⟩
    exact (F.isIdentification_stretch hU h).symm
  lift_eq _ := rfl

/-- Connections have their components along the frames of the other metric. -/
theorem carry_stretch (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (F.isEquivalence_stretch hK h).carry A = G.components A := by
  have h0 := F.isEquivalence_stretch hK h
  have h1 (x : M) : h0.shift x = 0 := PiLp.ext fun i =>
    eq_zero_of_forall_lie (h0.isBundleMap.re_eq_zero x i) fun v => by
      set k := T.index x
      set φ : M → ℍ[ℝ] := fun y => (F.turn k y).symm (F.turn k x v)
      have h1 : F.IsDiffAt φ x := ((MetricBundle.isSmoothAt_iff (T.mem_source_index x)).2
        ((contMDiffAt_const (c := F.turn k x v)).congr_of_eventuallyEq
          (.of_forall fun y => (F.turn k y).apply_symm_apply _))).eventually_isDiffAt.self_of_nhds
      have h2 := h0.isBundleMap.deriv_comp i (h0.mem_source x) h1
      have h3 : φ x = v := (F.turn k x).symm_apply_apply v
      rw [derivMatrix_refl] at h2
      exact h3 ▸ sub_eq_self.1 (h2.symm.trans (F.deriv_stretch G i φ x))
  funext x
  rw [h0.carry_apply, h1, add_zero, derivMatrix_refl]
  exact PiLp.ext fun i => (formMap_apply _ _ _ _).trans (G.components_apply A x i).symm

end QuaternionBundle

namespace Family

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] (P : Family F Λ) {G : T.Stretch} (hK : IsCompact K)
  (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **The family in the frames of the metric `G`.** -/
def stretch : Family (F.stretch G) Λ where
  metric l := G.relative (P.metric l)
  isSmoothFamily_metric := P.isSmoothFamily_metric.relative G
  core := P.core ∪ K
  isCompact_core := P.isCompact_core.union hK
  metric_eq_one l x hx := G.relative_toFun_eq_one _
    ((P.metric_eq_one l fun h => hx (.inl h)).trans (h x fun h => hx (.inr h)).symm)
  fixedTerm := P.fixedTerm.stretch hK h
  Index := P.Index
  localTerm m := (P.localTerm m).stretch hK h
  hasCompactDomain m := (P.hasCompactDomain m).stretch hK h
  support_subset m := (P.support_subset m).trans subset_union_left
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient
  isSeparated l x := (P.isSeparated l x).imp_left fun h => h.mono fun z hz =>
    congrArg (· * (G.toFun z.2)⁻¹) hz

/-- The terms are the same. -/
theorem term_stretch (l : Λ) (A : M → FormSpace) :
    (P.stretch hK h).term l (G.components A) = P.term l A := by
  funext x
  have h1 (Q : Perturbation F) : (Q.stretch hK h).toFun (G.components A) x = Q.toFun A x :=
    congrFun (Q.stretch_toFun hK h A) x
  exact congrArg₂ (· + ·) (h1 _) (Finset.sum_congr rfl fun m _ => congrArg _ (h1 _))

/-- The problem of the family is the given one in the frames of the metric `G`. -/
theorem problem_stretch (c : Λ → (M → FormSpace) → Φ) :
    ((P.stretch hK h).problem fun l A => c l (G.inv.components A)) = (P.problem c).rebase G := rfl

/-- The frames of the metrics of the two families are the same. -/
theorem turnAlong_stretch (l : Λ) (x : M) : ((P.stretch hK h).metric l).turnAlong (P.metric l)
    (OpenPartialHomeomorph.refl M) x = 1 := by
  show (G.relative (P.metric l)).turnAlong (P.metric l) (OpenPartialHomeomorph.refl M) x = 1
  rw [MetricFrame.Stretch.turnAlong, QuaternionBundle.derivMatrix_refl, G.relative_toFun_mul]
  exact Matrix.mul_nonsing_inv _ ((P.metric l).det_pos x).ne'.isUnit

/-- The values of the two families correspond. -/
theorem formMap_valueTurn_stretch (l : Λ) (x : M) (a : FormSpace) :
    formMap (valueTurn (((P.stretch hK h).metric l).turnAlong (P.metric l)
      (OpenPartialHomeomorph.refl M) x)) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm a = a := by
  have h1 : valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    rw [valueTurn_eq_sum (one_mem _)]
    simp [Matrix.one_apply, symbolMatrix]
  rw [P.turnAlong_stretch, h1]
  exact congrArg (fun L : _ →L[ℝ] _ => L a) formMap_one_id

/-- **The problems correspond.** -/
theorem isImage_stretch {c c' : Λ → (M → FormSpace) → Φ}
    (hc : ∀ l A, c' l (G.components A) = c l A) :
    (F.isEquivalence_stretch hK h).IsImage (P.problem c) ((P.stretch hK h).problem c') where
  isIsometry l :=
    (F.toMetricBundle.isIdentification_relative G (P.metric l)).toIsIdentification.isIsometry
  term_eq l A x _ := by
    rw [QuaternionBundle.carry_stretch F hK h]
    exact (congrFun (P.term_stretch hK h l A) x).trans
      (P.formMap_valueTurn_stretch hK h l x (P.term l A x)).symm
  condition_eq l A := by
    rw [QuaternionBundle.carry_stretch F hK h]
    exact hc l A

end Family

end FurtherProofs.InstantonKnot
