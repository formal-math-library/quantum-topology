/-
Two-forms of an orbifold in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.SplitCircles.Coordinates
import Canon.Lemmas.FurtherProofs.SplitCircles.Descent
import Canon.Lemmas.FurtherProofs.SplitCircles.Irreducible
import Canon.Lemmas.FurtherProofs.SplitCircles.Isolated

/-!
# Two-forms in split coordinates

A two-form of an orbifold with values in the bundle is determined by its components in split
coordinates, for the first angle between zero and a whole turn.  So flat connections with real
holonomies through the discs are critical for the perturbations by these holonomies.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.eq_of_pullArea_eq`: two-forms at a
  point.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.eq_of_pullArea_eq`: two-forms of an orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.isCritical_of_flat`: critical connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs

/-- The transport for the form zero. -/
theorem SplitCircles.angleTransport_zero (x : ℝ × ℝ) (t : ℝ) :
    SplitCircles.angleTransport 0 x t = 1 := by
  have h := PropertyP.IsImaginaryPath.zero.eq_transport_mul (u := fun _ => 1)
    (fun s => (hasDerivAt_const s (1 : ℍ[ℝ])).congr_deriv (by simp)) t
  rw [mul_one] at h
  exact h.symm

/-- The form zero in coordinates. -/
theorem InstantonKnot.MetricFrame.pullForm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : MetricFrame I N n)
    (q : V → N) (U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : T.pullForm q U 0 = 0 :=
  funext fun p => ContinuousLinearMap.ext fun _ => (U p).map_eq_zero_iff.2
    ((T.value_apply _ _ _).trans (Finset.sum_eq_zero fun _ _ => smul_zero _))

/-- Two-forms at a point of a flat sheet are determined by their components in coordinates. -/
theorem InstantonKnot.QuaternionBundle.IsFlatSheet.eq_of_pullArea_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {s : Set (ℝ × ℝ × ℝ)}
    {q : ℝ × ℝ × ℝ → N} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsFlatSheet s q U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ s) {b c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h0 : ∀ v, T.pullArea q U b p (1, 0) (0, v) = T.pullArea q U c p (1, 0) (0, v))
    (h1 : T.pullArea q U b p (0, 1, 0) (0, 0, 1) = T.pullArea q U c p (0, 1, 0) (0, 0, 1)) :
    b (q p) = c (q p) := by
  let k (i : Fin 3) : ℝ × ℝ × ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (T.coeff i (q p) ∘ₗ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p).toLinearMap)
  let B : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
    ∑ i, (k (i + 1)).smulRight ((k (i + 2)).smulRight (U p (b (q p) i - c (q p) i)))
  have hB (v w : ℝ × ℝ × ℝ) : B v w - B w v = ∑ i,
      (k (i + 1) v * k (i + 2) w - k (i + 2) v * k (i + 1) w) • U p (b (q p) i - c (q p) i) := by
    simp only [B, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  have h2 (v w : ℝ × ℝ × ℝ) :
      B v w - B w v = T.pullArea q U b p v w - T.pullArea q U c p v w := by
    rw [hB, MetricFrame.pullArea, MetricFrame.pullArea, ← map_sub, ← Finset.sum_sub_distrib,
      map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_sub, map_smul]; rfl
  have h3 (v w : ℝ × ℝ × ℝ) := SplitCircles.sub_flip_apply (B := B) (q := 0)
    (fun v => by rw [h2, h0, sub_self]) (by rw [h2, h1, sub_self]) v w
  have hk {v : ℝ × ℝ × ℝ} {j : Fin 3} (hv : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p v = T.frame j (q p))
      (l : Fin 3) : k l v = if j = l then 1 else 0 := by
    have h3 := T.value_frame (V := ℝ) (WithLp.toLp 2 (Pi.single l 1)) (q p) j
    rw [← hv, MetricFrame.value_apply] at h3
    simp only [Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h3
    exact h3
  refine PiLp.ext fun i => sub_eq_zero.1 ((U p).map_eq_zero_iff.1 ?_)
  obtain ⟨v, hv⟩ := (h.bijective_mfderiv hp).2 (T.frame (i + 1) (q p))
  obtain ⟨w, hw⟩ := (h.bijective_mfderiv hp).2 (T.frame (i + 2) (q p))
  have h4 := (hB v w).symm.trans (h3 v w)
  simp only [hk hv, hk hw, smul_zero] at h4
  revert h4
  fin_cases i <;> simp [Fin.sum_univ_three]

namespace Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {D : Set (ℝ × ℝ)} {q : ℝ × ℝ × ℝ → RegularPart I X}
  {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsSplit D q U) (hD : IsOpen D)
  (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
include h hD hD'

/-- **Two-forms of an orbifold are determined by their components** in split coordinates. -/
theorem QuaternionBundle.IsSplit.eq_of_pullArea_eq {b c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : F.IsConnection b) (hc : F.IsConnection c)
    (h0 : ∀ p ∈ slab, (∀ v, T.onRegular.pullArea q U (b ∘ val) p (1, 0) (0, v) =
        T.onRegular.pullArea q U (c ∘ val) p (1, 0) (0, v)) ∧
      T.onRegular.pullArea q U (b ∘ val) p (0, 1, 0) (0, 0, 1) =
        T.onRegular.pullArea q U (c ∘ val) p (0, 1, 0) (0, 0, 1)) : b = c := by
  have h1 (p) (hp : p ∈ slab) : b (val (q p)) = c (val (q p)) :=
    h.toIsFlatSheet.eq_of_pullArea_eq (b := b ∘ val) (c := c ∘ val) (.inl hp) (h0 p hp).1
      (h0 p hp).2
  have h2 := h.isConnection hD hD' (hb.sub hc)
  have h3 (x : RegularPart I X) : b (val x) = c (val x) := by
    obtain ⟨p, hp, rfl⟩ := h.exists_eq x
    refine PiLp.ext fun i => sub_eq_zero.1 ((U p).map_eq_zero_iff.1 ?_)
    obtain ⟨v, hv⟩ := h.exists_pullForm_eq hp i
    refine (hv ((b - c) ∘ val)).symm.trans ((h2.isTwisted v).eq_zero hD (fun p hp => ?_) hp)
    refine (U p).map_eq_zero_iff.2 ((T.onRegular.value_apply _ _ _).trans
      (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_))
    exact congrArg (· i) (sub_eq_zero.2 (h1 p hp))
  refine (isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_
  exact InstantonKnot.MetricBundle.IsSmooth.eq_of_dense hb.1 hc.1 dense_regular fun y hy =>
    h3 (RegularPart.below y hy)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
  {ψ : ℝ × ℝ → ℝ}

/-- **Flat connections are critical** if their holonomies through the discs are real. -/
theorem QuaternionBundle.IsSplit.isCritical_of_flat (hS : S.IsDiscTerm q U ψ)
    {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (h0 : ∀ p ∈ slab, ∀ v w, SplitCircles.curvature (T.onRegular.pullForm q U (A ∘ val)) p v w = 0)
    (h1 : ∀ x, ψ x ≠ 0 →
      (angleTransport (T.onRegular.pullForm q U (A ∘ val)) x (2 * Real.pi)).im = 0) :
    S.IsCritical A := by
  have hz (p v w : ℝ × ℝ × ℝ) : T.onRegular.pullArea q U ((0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘
      val) p v w = 0 := by
    simp [InstantonKnot.MetricFrame.pullArea]
  have h2 : F.starCurvature A = 0 := by
    refine h.eq_of_pullArea_eq hD hD' (QuaternionBundle.isConnection_starCurvature hA)
      QuaternionBundle.isConnection_zero fun p hp => ?_
    have h3 (v w : ℝ × ℝ × ℝ) : T.onRegular.pullArea q U (F.starCurvature A ∘ val) p v w = 0 := by
      rw [← h0 p hp v w, h.toIsFlatSheet.curvature_pullForm hA.comp_val (.inl hp)]
      refine congrArg (fun b => T.onRegular.pullArea q U b p v w) (funext fun x => PiLp.ext fun i =>
        (QuaternionBundle.curvature_comp_val hA _ _ x).symm)
    simp only [h3, hz, implies_true, and_self]
  have h3 : S.toFun A = 0 := by
    refine h.eq_of_pullArea_eq hD hD' (S.isConnection hA) QuaternionBundle.isConnection_zero
      fun p hp => ⟨fun v => ((hS A hA p.1 hp.1 p.2).1 v).trans (hz _ _ _).symm,
        (hS A hA p.1 hp.1 p.2).2.trans ?_⟩
    rw [hz, neg_eq_zero, smul_eq_zero, or_iff_not_imp_left]
    intro hψ
    rw [← Quaternion.re_add_im (angleTransport _ _ (2 * Real.pi)), h1 _ hψ, add_zero,
      ← Quaternion.coe_commutes, mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_mul,
      Quaternion.im_coe]
  refine ⟨hA, fun i x => ?_⟩
  rw [h3]
  exact (add_zero _).trans (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (congrFun h2 x))

/-- **The connection of the coordinates is critical.** -/
theorem QuaternionBundle.IsSplit.isCritical_zero (hS : S.IsDiscTerm q U ψ) : S.IsCritical 0 := by
  have h0 : T.onRegular.pullForm q U ((0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘ val) = 0 :=
    T.onRegular.pullForm_zero q U
  refine h.isCritical_of_flat hD hD' hS QuaternionBundle.isConnection_zero (fun p _ v w => ?_)
    fun x _ => ?_
  · rw [h0]
    simp [SplitCircles.curvature]
  · rw [h0, angleTransport_zero]
    rfl

end Orbifold

end FurtherProofs
