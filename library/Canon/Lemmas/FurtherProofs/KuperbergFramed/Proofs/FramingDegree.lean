/-
The numbers of framings which differ by a map to the unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BallPower

/-!
# Framings which differ by a map to the unit quaternions

The Pontryagin numbers of two framings of a closed connected oriented three-manifold which differ
by a map to the unit quaternions differ by four times an integer, the degree of the map. If it is
zero, then the framings are homotopic.

## Main results

* `FurtherProofs.KuperbergFramed.HasFramingNumber.rotor_zpow`: the number of a framing changed by
  a power of the map of degree one.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.exists_int`: the integer.
-/

open Set Filter Module Manifold Manifold3.KKT Metric Function
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p p' : ℝ}

/-- The number of the rotation of degree one is four. -/
theorem smoothNumber_twistRotation : smoothNumber twistRotation = 4 := by
  rw [smoothNumber, integral_cubeTraceForm_twistRotation]
  field_simp
  norm_num

/-- Unit quaternions are not zero. -/
theorem coe_sphere_ne_zero (a : sphere (0 : ℍ[ℝ]) 1) : (a : ℍ[ℝ]) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_eq_of_mem_sphere]; exact one_ne_zero)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Conjugation by one leaves the frame. -/
theorem frameMul_rotor_one : (frameMul F fun _ => rotor 1) = F :=
  funext fun _ => frameMul_eq_self rotor_one

variable {e : VecThree → M} {c : C(M, sphere (0 : ℍ[ℝ]) 1)}

/-- **The number of a framing changed by the map of degree one** is larger by four. -/
theorem HasFramingNumber.rotor_twist (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hi : Injective e)
    (ho : ∀ w, (Orientation.euclidean 3).PreservesAt o e w)
    (hc : ∀ w, (c (e w) : ℍ[ℝ]) = -twistQuaternion w) (hc' : ∀ x ∉ range e, c x = 1)
    (hp : HasFramingNumber o F p) :
    HasFramingNumber o (frameMul F fun x => rotor (c x)) (p + 4) := by
  have h := hp.pushChange_smooth isOpen_univ (fun w => he w) hi.injOn (fun w _ => ho w)
    contDiff_twistRotation (fun w => one_pos.trans_eq (det_twistRotation w).symm)
    (isCompact_closedBall 0 1) (subset_univ _)
    fun w hw => twistRotation_eq_one (not_le.1 (mt mem_closedBall_zero_iff.2 hw)).le
  rw [smoothNumber_twistRotation] at h
  convert h using 2
  funext x
  by_cases hx : x ∈ range e
  · obtain ⟨w, rfl⟩ := hx
    rw [pushChange_apply hi.injOn (mem_univ w), hc, rotor_neg, twistRotation_eq_rotor]
  · rw [hc' x hx, Metric.unitSphere.coe_one, rotor_one, pushChange_eq_one (K := univ) hi.injOn
      (fun w _ hw => (hw (mem_univ w)).elim) (by rwa [image_univ])]

/-- **The number of a framing changed by a power of the map of degree one.** -/
theorem HasFramingNumber.rotor_zpow [ConnectedSpace M] (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hi : Injective e) (ho : ∀ w, (Orientation.euclidean 3).PreservesAt o e w)
    (hc : ∀ w, (c (e w) : ℍ[ℝ]) = -twistQuaternion w) (hc' : ∀ x ∉ range e, c x = 1)
    (hp : HasFramingNumber o F p) (n : ℤ) :
    HasFramingNumber o (frameMul F fun x => rotor ((c ^ n) x)) (p + 4 * n) := by
  have hdet : ∀ a : sphere (0 : ℍ[ℝ]) 1, 0 < (rotor a).det := fun a =>
    det_rotor_pos (coe_sphere_ne_zero a)
  have hadd : ∀ n : ℤ, frameMul (frameMul F fun x => rotor ((c ^ n) x)) (fun x => rotor (c x)) =
      frameMul F fun x => rotor ((c ^ (n + 1)) x) :=
    fun n => by
      rw [frameMul_frameMul (fun x => bijective_of_det_pos (hdet _))
        fun x => bijective_of_det_pos (hdet _)]
      congr 1
      funext x
      rw [← rotor_mul, zpow_add_one]
      rfl
  induction n using Int.induction_on with
  | zero => simpa [frameMul_rotor_one] using hp
  | succ n ih =>
    have := ih.rotor_twist he hi ho hc hc'
    rw [hadd] at this
    convert this using 1
    push_cast
    ring
  | pred n ih =>
    obtain ⟨p₁, hp₁⟩ := exists_hasFramingNumber (isFraming_frameMul
      (g := fun x => rotor ((c ^ (-(n : ℤ) - 1)) x)) hp.isFraming
      (continuous_rotor.comp (continuous_subtype_val.comp (c ^ (-(n : ℤ) - 1)).continuous))
      fun x => hdet _)
    have h := hp₁.rotor_twist he hi ho hc hc'
    rw [hadd, sub_add_cancel] at h
    convert hp₁ using 1
    have := h.unique ih
    push_cast at this ⊢
    linarith

/-- **Framings which differ by a map to the unit quaternions** have numbers which differ by four
times an integer. If it is zero, then they are homotopic. -/
theorem HasFramingNumber.exists_int [ConnectedSpace M] {q : M → ℍ[ℝ]} (hq : Continuous q)
    (hq1 : ∀ x, Quaternion.normSq (q x) = 1) (hp : HasFramingNumber o F p)
    (hp' : HasFramingNumber o (frameMul F fun x => rotor (q x)) p') :
    ∃ n : ℤ, p' = p + 4 * n ∧
      (n = 0 → FramingHomotopic o F (frameMul F fun x => rotor (q x))) := by
  have hs : ∀ x, q x ∈ sphere (0 : ℍ[ℝ]) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, pow_two,
      ← Quaternion.normSq_eq_norm_mul_self, hq1]
  obtain ⟨e, c, he, hi, ho, hc, hc', h0⟩ := exists_forall_homotopic_zpow_twist o
  obtain ⟨n, ⟨K⟩⟩ := h0 ⟨fun x => ⟨q x, hs x⟩, hq.subtype_mk hs⟩
  have h := framingHomotopic_frameMul hp.isFraming (k := fun z => rotor (K z))
    (continuous_rotor.comp (continuous_subtype_val.comp K.continuous))
    fun z => det_rotor_pos (coe_sphere_ne_zero _)
  simp only [K.apply_zero, K.apply_one, ContinuousMap.coe_mk] at h
  refine ⟨n, (hp'.congr h).unique (hp.rotor_zpow he hi ho hc hc' n), ?_⟩
  rintro rfl
  simpa [frameMul_rotor_one] using h.symm

end FurtherProofs.KuperbergFramed

end
