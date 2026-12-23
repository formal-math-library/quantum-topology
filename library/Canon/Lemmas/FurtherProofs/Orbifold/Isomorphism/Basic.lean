/-
Isomorphic connections on two bundles over the same orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap

/-!
# Isomorphic connections

Two bundles of quaternion algebras over the same orbifold may be isomorphic by isomorphisms of the
fibres which need not lift to the group of the quaternions of norm one.  Far out on the ends they do
so: there they are the conjugations by a smooth section.  The connections which correspond under
such isomorphisms are isomorphic.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsInner F V U`: off a compact set the isomorphisms `U`
  are conjugations over `V`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsIsomorphic F' F V A' A`: isomorphic connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_ofSet`: conjugations by a smooth section
  over an open set are maps of bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.IsIsomorphic.refl`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsIsomorphic.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsIsomorphic.trans`: an equivalence relation.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGaugeEquivalent.isIsomorphic`: gauge equivalent
  connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T T' T'' : MetricFrame I X n}

/-- Off a compact set the isomorphisms `U` of the fibres are over `V` the conjugations by a smooth
section of norm one. -/
def IsInner (F : QuaternionBundle T) (V : Set X) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ K, IsCompact K ∧ ∃ g : X → ℍ[ℝ], ∀ x ∈ V \ K,
    F.IsSmoothAt g x ∧ ‖g x‖ = 1 ∧ ∀ p, (U x).symm p = (g x)⁻¹ * p * g x

/-- **Isomorphic connections**: the connection `A` of the bundle `F` is carried to the connection
`A'` of the bundle `F'` by isomorphisms of the fibres.  Off a compact set they are over `V` the
conjugations by a smooth section of norm one. -/
def IsIsomorphic (F' : QuaternionBundle T') (F : QuaternionBundle T) (V : Set X)
    (A' A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ U b, F'.IsBundleMap F (.refl X) U (fun _ => 1) b ∧ F'.IsInner V U ∧
    A' = fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {V : Set X} {A A' A'' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Maps of bundles for which the frames correspond keep the orientation. -/
theorem IsBundleMap.isPositive {j : OpenPartialHomeomorph X X}
    (h : F'.IsBundleMap F j U (fun _ => 1) b) :
    T'.IsPositive T j := MetricFrame.isPositive_of_det_pos fun x hx => by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact ⟨e, he.toIsLift, by simp [he.derivMatrix_eq]⟩

variable [I.Boundaryless]

/-- **Conjugations by a smooth section** of norm one are maps of bundles over an open set. -/
theorem isBundleMap_ofSet {O : Set X} (hO : IsOpen O) {u : X → ℍ[ℝ]}
    (hu : ∀ x ∈ O, F.IsSmoothAt u x) (hn : ∀ x, ‖u x‖ = 1)
    (hU : ∀ x p, (U x).symm p = (u x)⁻¹ * p * u x) :
    F.IsBundleMap F (.ofSet O hO) U (fun _ => 1) (O.indicator (F.gaugeTransform u 0)) := by
  have h0 (x : X) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hn])
  have hmul (x : X) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q := (U x).symm.injective <| by
    have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q := by
      simp [hU, mul_assoc, h0]
    rw [h1, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have hre (x : X) (i : Fin n) : (O.indicator (F.gaugeTransform u 0) x i).re = 0 := by
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
      exact (isConnection_zero.isSmoothAt_gaugeTransform
        (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ⟨hu y hy, hn y⟩)).2 i
    · simp [hx]
  refine ⟨fun {x} hx => ⟨_, fun y => U (proj y), fun _ => 1,
    fun y => O.indicator (F.gaugeTransform u 0) (proj y), isLift_ofSet hO hx, ?_,
      fun _ _ => ⟨rfl, rfl, rfl⟩⟩, hmul, hre⟩
  have hs {y : Cover I X} (hy : proj y ∈ O) : F.cover.IsSmoothAt (u ∘ proj) y :=
    MetricBundle.isSmoothAt_proj.1 (hu _ hy)
  refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun {y} i _ => ?_,
    fun y => hmul (proj y), InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => ?_,
    fun y => hre (proj y), fun {y φ} i hy hφ => ?_⟩
  · show mfderiv I I id y (T.cover.frame i y) = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l •
      T.cover.frame l y
    rw [mfderiv_id]
    simp [Matrix.one_apply]
  · refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
      (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
        (InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := F.onCover) (hs hy) (h0 _)) hφ)
          (hs hy)).congr_of_eventuallyEq (.of_forall fun z => hU _ _)
  · replace hy : proj y ∈ O := hy
    set ψ : Cover I X → ℍ[ℝ] := fun w => (U (proj w)).symm (φ w)
    have hψ : F.onCover.IsDiffAt ψ y := by
      refine (congrArg (F.onCover.IsDiffAt · y) (funext fun w => hU (proj w) (φ w))).mpr ?_
      exact InstantonKnot.QuaternionBundle.isDiffAt_mul (InstantonKnot.QuaternionBundle.isDiffAt_mul
        (InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := F.onCover) (hs hy) (h0 _)).isDiffAt hφ)
          (hs hy).isDiffAt
    have h1 : (fun w => (u ∘ proj) w * ψ w) = fun w => φ w * (u ∘ proj) w := funext fun w => by
      simp [ψ, hU, mul_assoc, h0]
    have h2 := (InstantonKnot.QuaternionBundle.deriv_mul (i := i) (hs hy).isDiffAt hψ).symm.trans
      ((congrArg (F.onCover.deriv i · y) h1).trans
        (InstantonKnot.QuaternionBundle.deriv_mul hφ (hs hy).isDiffAt))
    have h3 : ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • F.onCover.deriv l φ y =
        F.onCover.deriv i φ y := by simp [Matrix.one_apply]
    have h4 : O.indicator (F.gaugeTransform u 0) (proj y) i =
        (u (proj y))⁻¹ * F.onCover.deriv i (u ∘ proj) y := by
      rw [indicator_of_mem hy, gaugeTransform_proj (hu _ hy).isDiffAt,
        InstantonKnot.QuaternionBundle.gaugeTransform_apply]
      simp
    refine mul_left_cancel₀ (h0 (proj y)) ((eq_sub_of_add_eq' h2).trans ?_)
    show _ = u (proj y) * ((U (proj y)).symm (∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l •
      F.onCover.deriv l φ y) -
        ⁅O.indicator (F.gaugeTransform u 0) (proj y) i, (U (proj y)).symm (φ y)⁆)
    have h5 : ψ y = (u (proj y))⁻¹ * φ y * u (proj y) := hU _ _
    rw [h3, h4, hU, hU, Ring.lie_def, h5]
    simp only [mul_sub, mul_assoc, mul_inv_cancel_left₀ (h0 (proj y)), Function.comp_apply]
    abel

/-- Off a compact set a composite is the conjugation by a smooth section. -/
private theorem IsInner.trans {U' : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F''.IsBundleMap F' (.refl X) U' (fun _ => 1) b') (hU' : F''.IsInner V U')
    (hU : F'.IsInner V U) : F''.IsInner V fun x => (U' x).trans (U x) := by
  obtain ⟨K', hK', g', hg'⟩ := hU'
  obtain ⟨K, hK, g, hg⟩ := hU
  refine ⟨K' ∪ K, hK'.union hK, fun x => g' x * (U' x).symm (g x), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg' x ⟨hx.1, fun h => hx.2 (.inl h)⟩
  obtain ⟨h4, h5, h6⟩ := hg x ⟨hx.1, fun h => hx.2 (.inr h)⟩
  have h7 : g' x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
  refine ⟨isSmoothAt_mul h1 (h.isSmoothAt_comp (x := x) trivial h4), by simp [h2, h5], fun p => ?_⟩
  show (U' x).symm ((U x).symm p) = (g' x * (U' x).symm (g x))⁻¹ * p * (g' x * (U' x).symm (g x))
  rw [h6, h3, h3]
  simp [mul_assoc, h7]

namespace IsIsomorphic

variable (V) in
/-- **Gauge equivalent connections** are isomorphic. -/
theorem _root_.FurtherProofs.Orbifold.QuaternionBundle.IsGaugeEquivalent.isIsomorphic
    (h : F.IsGaugeEquivalent A A') : F.IsIsomorphic F V A' A := by
  obtain ⟨u, hu, rfl⟩ := h
  choose U hU using fun x => exists_forall_eq_mul_mul_inv (hu.2 x)
  have h0 (x : X) := ne_zero_of_mem_gaugeGroup hu x
  have hU' (x : X) (p : ℍ[ℝ]) : (U x).symm p = (u x)⁻¹ * p * u x := by
    rw [LinearIsometryEquiv.symm_apply_eq, hU]
    simp [mul_assoc, h0]
  refine ⟨U, _, isBundleMap_of_mem_gaugeGroup hu hU', ⟨∅, isCompact_empty, u, fun x _ =>
    ⟨hu.1.isSmoothAt x, hu.2 x, hU' x⟩⟩, funext fun x => PiLp.ext fun i => ?_⟩
  rw [PiLp.add_apply, formMap_one_apply]
  simp [gaugeTransform_apply, hU']

variable (F V A) in
theorem refl : F.IsIsomorphic F V A A := (IsGaugeEquivalent.refl A).isIsomorphic V

theorem symm (h : F'.IsIsomorphic F V A' A) : F.IsIsomorphic F' V A A' := by
  obtain ⟨U, b, h, ⟨K, hK, g, hg⟩, rfl⟩ := h
  have h1 := h.symm h.isPositive
  simp only [inv_one] at h1
  refine ⟨_, _, h1, ⟨K, hK, fun x => U x (g x)⁻¹, fun x hx => ?_⟩, funext fun x => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := hg x hx
    have h5 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [h3])
    have h6 : U x (g x)⁻¹ = (g x)⁻¹ := by simp [← LinearIsometryEquiv.eq_symm_apply, h4, h5]
    refine ⟨h1.isSmoothAt_comp (x := x) trivial (isSmoothAt_inv h2 h5), by simp [h3], fun p => ?_⟩
    show U x p = (U x (g x)⁻¹)⁻¹ * p * U x (g x)⁻¹
    rw [h6, ← LinearIsometryEquiv.eq_symm_apply, h4]
    simp [mul_assoc, h5]
  · show A x = formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) +
        -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x)
    rw [map_add, add_neg_cancel_right, formMap_formMap]
    simp

theorem trans (h' : F''.IsIsomorphic F' V A'' A') (h : F'.IsIsomorphic F V A' A) :
    F''.IsIsomorphic F V A'' A := by
  obtain ⟨U', b', h1, h2, rfl⟩ := h'
  obtain ⟨U, b, h3, h4, rfl⟩ := h
  have h5 := h1.trans h3
  rw [OpenPartialHomeomorph.refl_trans] at h5
  simp only [mul_one] at h5
  refine ⟨_, _, h5, h2.trans h1 h4, funext fun x => ?_⟩
  show formMap 1 ((U' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) + b' x =
      formMap 1 (((U' x).trans (U x)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) +
        (b' x + formMap 1 ((U' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x))
  rw [map_add, formMap_formMap, add_assoc, add_comm (b' x), mul_one]
  rfl

/-- Connections are isomorphic to connections only. -/
theorem isConnection_iff (h : F'.IsIsomorphic F V A' A) :
    F'.IsConnection A' ↔ F.IsConnection A := by
  obtain ⟨U, b, h, -, rfl⟩ := h
  exact h.isConnection_iff h.isPositive rfl rfl

end IsIsomorphic

end FurtherProofs.Orbifold.QuaternionBundle
