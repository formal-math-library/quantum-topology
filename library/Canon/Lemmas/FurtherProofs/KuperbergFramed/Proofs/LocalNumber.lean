/-
The number of a change of frame carried by a ball.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.StandardFraming.Existence
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LocalChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingNumber

/-!
# The number of a change of frame carried by a ball

A continuous map of three-space into the positive endomorphisms, one off a compact set, has a
number: carried by any oriented parametrisation to a closed three-manifold it moves the Pontryagin
numbers of all framings by this amount.

## Main results

* `FurtherProofs.KuperbergFramed.exists_hasLocalNumber`,
  `FurtherProofs.KuperbergFramed.HasLocalNumber.unique`: every such map has one number.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.pushChange`: the Pontryagin number of the
  changed framing.
* `FurtherProofs.KuperbergFramed.HasLocalNumber.congr`,
  `FurtherProofs.KuperbergFramed.HasLocalNumber.mul`: the number of joined maps and of products.
-/

open Set Filter Module Manifold Manifold3.KKT Metric MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Two maps of three-space are joined by positive maps which are one off a compact subset
of `U`. -/
def LocallyHomotopic (U : Set VecThree) (B B' : VecThree → EndThree) : Prop :=
  ∃ (k : unitInterval × VecThree → EndThree) (K : Set VecThree), IsCompact K ∧ K ⊆ U ∧
    Continuous k ∧ (∀ q, 0 < (k q).det) ∧ (∀ t, ∀ w ∉ K, k (t, w) = 1) ∧
    (∀ w, k (0, w) = B w) ∧ ∀ w, k (1, w) = B' w

/-- The number of a smooth map: a multiple of the integral of its three-form. -/
def smoothNumber (B : VecThree → EndThree) : ℝ :=
  -(1 / (24 * Real.pi ^ 2)) * ∫ w, cubeTraceForm B w fun i => EuclideanSpace.single i 1

/-- The number of a map which is joined to a smooth map. -/
def HasLocalNumber (B : VecThree → EndThree) (c : ℝ) : Prop :=
  ∃ B', ContDiff ℝ ∞ B' ∧ LocallyHomotopic univ B B' ∧ c = smoothNumber B'

variable {U V K : Set VecThree} {B B' : VecThree → EndThree} {c c' : ℝ}

/-- A homotopy in a smaller set is one in a larger set. -/
theorem LocallyHomotopic.mono (h : LocallyHomotopic U B B') (hUV : U ⊆ V) :
    LocallyHomotopic V B B' := by
  obtain ⟨k, K, hK, hKU, h⟩ := h
  exact ⟨k, K, hK, hKU.trans hUV, h⟩

/-- **A map which is one off a compact subset of an open set is joined to a smooth one in this
set.** -/
theorem exists_smooth_locallyHomotopic (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hB : Continuous B) (hdet : ∀ w, 0 < (B w).det) (h1 : ∀ w ∉ K, B w = 1) :
    ∃ B', ContDiff ℝ ∞ B' ∧ LocallyHomotopic U B B' := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  have hr : ∀ w, B w ∈ insert 1 (B '' K) := fun w => by
    by_cases hw : w ∈ K
    · exact mem_insert_of_mem _ ⟨w, hw, rfl⟩
    · exact h1 w hw ▸ mem_insert _ _
  obtain ⟨B', hB', hS, hseg⟩ := exists_smooth_segment (M := VecThree) hB
    ((hK.image hB).insert 1) hr (by
      rintro A (rfl | ⟨w, -, rfl⟩)
      · exact one_mem_positiveMinors.2.2
      · exact hdet w) (S := (interior K')ᶜ) (U := Kᶜ) isOpen_interior.isClosed_compl
    (hK.isClosed.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hKK'))
    ((contMDiffOn_const (c := (1 : EndThree))).congr fun w hw => h1 w hw)
  refine ⟨B', hB'.contDiff, fun q => (1 - (q.1 : ℝ)) • B q.2 + (q.1 : ℝ) • B' q.2, K', hK', hK'U,
    continuous_segment hB hB'.continuous, fun q => hseg q.1 q.2, fun t w hw => ?_,
    fun w => (segment_ends _ _).1, fun w => (segment_ends _ _).2⟩
  have hw' : w ∈ (interior K')ᶜ := fun h => hw (interior_subset h)
  have hw1 : B w = 1 := h1 w fun h => hw' (hKK' h)
  have hw2 : B' w = 1 := (hS hw').trans hw1
  simp only [hw1, hw2]
  exact Convex.combo_self (sub_add_cancel 1 (t : ℝ)) _

section Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {e : VecThree → M}

/-- **Joined maps are carried to changes which give homotopic framings.** -/
theorem framingHomotopic_pushChange (hF : IsFraming o F) (hU : IsOpen U)
    (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e U) (hi : InjOn e U)
    (h : LocallyHomotopic U B B') :
    FramingHomotopic o (frameMul F (pushChange e U B)) (frameMul F (pushChange e U B')) := by
  obtain ⟨k, K, hK, hKU, hk, hdet, h1, h0, h1'⟩ := h
  have h2 := framingHomotopic_frameMul hF (continuous_pushChange_family hU he hi hK hKU hk h1)
    fun q => pushChange_induction (P := fun X => 0 < X.det) one_mem_positiveMinors.2.2
      (fun w => hdet (q.1, w)) q.2
  obtain rfl : (fun w => k (0, w)) = B := funext h0
  obtain rfl : (fun w => k (1, w)) = B' := funext h1'
  exact h2

variable [CompactSpace M]

/-- The number of a framing changed by a smooth map carried by a parametrisation. -/
theorem HasFramingNumber.pushChange_smooth {p : ℝ} (hp : HasFramingNumber o F p) (hU : IsOpen U)
    (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e U) (hi : InjOn e U)
    (ho : ∀ w ∈ U, (Orientation.euclidean 3).PreservesAt o e w) (hB : ContDiff ℝ ∞ B)
    (hdet : ∀ w, 0 < (B w).det) (hK : IsCompact K) (hKU : K ⊆ U) (h1 : ∀ w ∉ K, B w = 1) :
    HasFramingNumber o (frameMul F (pushChange e U B)) (p + smoothNumber B) := by
  have h2 := hp.change (contMDiff_pushChange hU he hi hK hKU hB h1)
    (pushChange_induction (P := fun X => 0 < X.det) one_mem_positiveMinors.2.2 hdet)
  rw [integral_cubeTraceForm_pushChange hU he hi hK hKU ho hB
    (fun w => bijective_of_det_pos (hdet w)) h1] at h2
  rwa [smoothNumber, neg_mul, ← sub_eq_add_neg]

/-- The number of a framing changed by a map which is joined to a smooth one in the parametrised
set. -/
theorem HasFramingNumber.pushChange_of_locallyHomotopic {p : ℝ} (hp : HasFramingNumber o F p)
    (hU : IsOpen U) (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e U) (hi : InjOn e U)
    (ho : ∀ w ∈ U, (Orientation.euclidean 3).PreservesAt o e w) (hB' : ContDiff ℝ ∞ B')
    (h : LocallyHomotopic U B B') :
    HasFramingNumber o (frameMul F (pushChange e U B)) (p + smoothNumber B') := by
  obtain ⟨k, K, hK, hKU, hk, hdet, h1, -, h1'⟩ := id h
  exact (hp.pushChange_smooth hU he hi ho hB' (fun w => h1' w ▸ hdet _) hK hKU
    fun w hw => (h1' w).symm.trans (h1 1 w hw)).congr
    (framingHomotopic_pushChange hp.isFraming hU he hi h).symm

end Manifold

/-- The three-sphere has a framing with a number, and an oriented parametrisation of an open set
by three-space. -/
theorem exists_hasFramingNumber_chart :
    ∃ (F : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (p : ℝ)
      (e : VecThree → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      HasFramingNumber (sphereOrientation 3) F p ∧ IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e univ ∧
        Function.Injective e ∧
          ∀ w, (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) e w := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere 3
  obtain ⟨x₀⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  obtain ⟨e, he, hi, -, -, ho⟩ := exists_endChart_subset (-sphereOrientation 3) isOpen_univ
    (mem_univ x₀)
  have hneg : - -sphereOrientation 3 = sphereOrientation 3 :=
    Manifold.Orientation.ext fun x => neg_neg ((sphereOrientation 3).toFun x)
  rw [hneg] at ho
  obtain ⟨p, hp⟩ := exists_hasFramingNumber isFraming_quatFrame
  exact ⟨_, p, e, hp, fun w => he w, hi, ho⟩

/-- **A map has at most one number.** -/
theorem HasLocalNumber.unique (hc : HasLocalNumber B c) (hc' : HasLocalNumber B c') : c = c' := by
  obtain ⟨F, p, e, hp, he, hi, ho⟩ := exists_hasFramingNumber_chart
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨e 0⟩
  obtain ⟨B₁, hB₁, h₁, rfl⟩ := hc
  obtain ⟨B₂, hB₂, h₂, rfl⟩ := hc'
  exact add_left_cancel ((hp.pushChange_of_locallyHomotopic isOpen_univ he hi.injOn
    (fun w _ => ho w) hB₁ h₁).unique (hp.pushChange_of_locallyHomotopic isOpen_univ he hi.injOn
    (fun w _ => ho w) hB₂ h₂))

/-- **A positive continuous map which is one off a compact set has a number.** -/
theorem exists_hasLocalNumber (hK : IsCompact K) (hB : Continuous B) (hdet : ∀ w, 0 < (B w).det)
    (h1 : ∀ w ∉ K, B w = 1) : ∃ c, HasLocalNumber B c := by
  obtain ⟨B', hB', h⟩ := exists_smooth_locallyHomotopic isOpen_univ hK (subset_univ K) hB hdet h1
  exact ⟨_, B', hB', h, rfl⟩

/-- **The Pontryagin number of a framing changed in a parametrised open set.** -/
theorem HasFramingNumber.pushChange {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {F : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p : ℝ}
    (hp : HasFramingNumber o F p) {e : VecThree → M} (hU : IsOpen U)
    (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e U) (hi : InjOn e U)
    (ho : ∀ w ∈ U, (Orientation.euclidean 3).PreservesAt o e w) (hK : IsCompact K) (hKU : K ⊆ U)
    (hB : Continuous B) (hdet : ∀ w, 0 < (B w).det) (h1 : ∀ w ∉ K, B w = 1)
    (hc : HasLocalNumber B c) : HasFramingNumber o (frameMul F (pushChange e U B)) (p + c) := by
  obtain ⟨B', hB', h⟩ := exists_smooth_locallyHomotopic hU hK hKU hB hdet h1
  rw [hc.unique ⟨B', hB', h.mono (subset_univ U), rfl⟩]
  exact hp.pushChange_of_locallyHomotopic hU he hi ho hB' h

/-- **Joined maps have the same number.** -/
theorem HasLocalNumber.congr (hc : HasLocalNumber B c) (h : LocallyHomotopic univ B B') :
    HasLocalNumber B' c := by
  obtain ⟨F, p, e, hp, he, hi, ho⟩ := exists_hasFramingNumber_chart
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨e 0⟩
  obtain ⟨k, K, hK, -, hk, hdet, h1, h0, h1'⟩ := id h
  obtain rfl : (fun w => k (0, w)) = B := funext h0
  obtain rfl : (fun w => k (1, w)) = B' := funext h1'
  have hpos : ∀ t, ∀ w, 0 < (k (t, w)).det := fun t w => hdet _
  obtain ⟨c', hc'⟩ := exists_hasLocalNumber hK (hk.comp (Continuous.prodMk_right 1)) (hpos 1) (h1 1)
  have h2 := hp.pushChange isOpen_univ he hi.injOn (fun w _ => ho w) hK (subset_univ K)
    (hk.comp (Continuous.prodMk_right 0)) (hpos 0) (h1 0) hc
  have h3 := hp.pushChange isOpen_univ he hi.injOn (fun w _ => ho w) hK (subset_univ K)
    (hk.comp (Continuous.prodMk_right 1)) (hpos 1) (h1 1) hc'
  have h4 := h2.congr (framingHomotopic_pushChange hp.isFraming isOpen_univ he hi.injOn h)
  exact add_left_cancel (h4.unique h3) ▸ hc'

/-- **The number of a product** is the sum of the numbers. -/
theorem HasLocalNumber.mul (hK : IsCompact K) (hB : Continuous B) (hdet : ∀ w, 0 < (B w).det)
    (h1 : ∀ w ∉ K, B w = 1) (hB' : Continuous B') (hdet' : ∀ w, 0 < (B' w).det)
    (h1' : ∀ w ∉ K, B' w = 1) (hc : HasLocalNumber B c) (hc' : HasLocalNumber B' c') :
    HasLocalNumber (fun w => B w * B' w) (c + c') := by
  obtain ⟨F, p, e, hp, he, hi, ho⟩ := exists_hasFramingNumber_chart
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨e 0⟩
  have hdet2 : ∀ w, 0 < (B w * B' w).det := fun w => by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul, map_mul]
    exact mul_pos (hdet w) (hdet' w)
  have h12 : ∀ w ∉ K, B w * B' w = 1 := fun w hw => by rw [h1 w hw, h1' w hw, one_mul]
  obtain ⟨c₂, hc₂⟩ := exists_hasLocalNumber hK (hB.mul hB') hdet2 h12
  have h2 := (hp.pushChange isOpen_univ he hi.injOn (fun w _ => ho w) hK (subset_univ K) hB hdet h1
    hc).pushChange isOpen_univ he hi.injOn (fun w _ => ho w) hK (subset_univ K) hB' hdet' h1' hc'
  have h3 := hp.pushChange isOpen_univ he hi.injOn (fun w _ => ho w) hK (subset_univ K)
    (hB.mul hB') hdet2 h12 hc₂
  have hb : ∀ {A : VecThree → EndThree}, (∀ w, 0 < (A w).det) →
      ∀ x, Function.Bijective (pushChange e univ A x) := fun hA =>
    pushChange_induction (P := fun X => Function.Bijective X) Function.bijective_id
      fun w => bijective_of_det_pos (hA w)
  rw [frameMul_frameMul (hb hdet) (hb hdet'), ← pushChange_mul hi.injOn] at h2
  have h4 := h2.unique h3
  rwa [show c + c' = c₂ by linarith]

end FurtherProofs.KuperbergFramed

end
