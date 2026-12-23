/-
Pairs of connections on the halves of a long neck with the same limits on the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GaugeLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Jumps

/-!
# Matched pairs

Let two connections on the halves of a long neck have gauge equivalent limits on the neck.  Then
they have transforms with the same limits, and up to gauge transformations of the halves with the
same limits there is one such pair for each choice of signs on the necks, modulo the signs which are
products of locally constant signs on the halves.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HaveMatchedPairs`: the pairs belong to the
  signs.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.exists_sign`: gauge
  transformations which carry a connection to the same connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.CanBeJoined.haveMatchedPairs`: the pairs.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Stabilizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]} {σ : M → ℤˣ}

private theorem eventuallyEq_sign (hσ : IsLocallyConstant σ) (u : M → ℍ[ℝ]) (x : M) :
    (fun y => σ y • u y) =ᶠ[𝓝 x] u ∨ (fun y => σ y • u y) =ᶠ[𝓝 x] -u := by
  refine (Int.units_eq_one_or (σ x)).imp (fun h => ?_) fun h => ?_ <;>
  filter_upwards [(IsLocallyConstant.iff_eventually_eq σ).1 hσ x] with y hy <;> simp [hy, h]

/-- Gauge transformations with locally constant signs. -/
theorem sign_smul_mem_gaugeGroup (hσ : IsLocallyConstant σ) (hu : u ∈ F.gaugeGroup) :
    (fun x => σ x • u x) ∈ F.gaugeGroup := by
  refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => ?_⟩
  · exact (eventuallyEq_sign hσ u x).elim (hu.1.isSmoothAt x).congr_of_eventuallyEq
      ((neg_mem_gaugeGroup hu).1.isSmoothAt x).congr_of_eventuallyEq
  · rcases Int.units_eq_one_or (σ x) with h | h <;> simp [h, hu.2 x]

/-- Locally constant signs have no effect on connections. -/
theorem gaugeTransform_sign_smul (hσ : IsLocallyConstant σ) (hu : u ∈ F.gaugeGroup) :
    F.gaugeTransform (fun x => σ x • u x) A = F.gaugeTransform u A := funext fun x => by
  have h (v : M → ℍ[ℝ]) (hv : (fun y => σ y • u y) =ᶠ[𝓝 x] v) :
      F.gaugeTransform (fun x => σ x • u x) A x = F.gaugeTransform v A x := PiLp.ext fun i => by
    have h1 : σ x • u x = v x := hv.self_of_nhds
    rw [gaugeTransform_apply, gaugeTransform_apply, MetricBundle.deriv_congr_of_eventuallyEq hv, h1]
  exact (eventuallyEq_sign hσ u x).elim (h u) fun hv =>
    (h _ hv).trans (gaugeTransform_neg (hu.1.isDiffAt x) A)

/-- The transform by a quotient. -/
private theorem gaugeTransform_inv_mul {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (hu : u ∈ F.gaugeGroup) : F.gaugeTransform ((fun x => (g x)⁻¹) * u) (F.gaugeTransform g A) =
      F.gaugeTransform u A := by
  have h : (g * fun x => (g x)⁻¹) = 1 :=
    funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hg x)
  rw [← gaugeTransform_mul hg (mul_mem (inv_mem_gaugeGroup hg) hu), ← mul_assoc, h, one_mul]

/-- The real part of a gauge transformation which fixes a connection is constant on each component,
up to the sign. -/
private theorem abs_re_eq (hu : u ∈ F.gaugeGroup) (hA : F.gaugeTransform u A = A) {x y : M}
    (hy : y ∈ connectedComponent x) : |(u x).re| = |(u y).re| := by
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have h1 (z : M) (i : Fin n) : F.deriv i u z = u z * A z i - A z i * u z := by
    have h2 := congrArg (u z * ·) (congrFun (congrArg (·.ofLp) (congrFun hA z)) i)
    simp only [gaugeTransform_apply, mul_add, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu z),
      mul_assoc] at h2
    exact eq_sub_of_add_eq' h2
  refine MetricBundle.norm_eq_of_deriv_eq_zero (F := MetricBundle.trivial T ℝ)
    (f := fun z => (u z).re) (O := connectedComponent x) isOpen_connectedComponent
    isPreconnected_connectedComponent (fun z _ => ?_) (fun z _ i => ?_) mem_connectedComponent hy
  · simpa [Quaternion.inner_def] using F.isParallel_re.isDiffAt (hu.1.isDiffAt z)
  · rw [MetricBundle.deriv_trivial, ← re_deriv (hu.1.isDiffAt z), h1, Quaternion.re_sub]
    simp only [Quaternion.re_mul]
    ring

/-- A quaternion of norm one whose real part has absolute value one. -/
private theorem eq_one_or_of_abs_re {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h : |q.re| = 1) :
    q = 1 ∧ q.re = 1 ∨ q = -1 ∧ q.re = -1 := by
  have h1 := PropertyP.sq_re_add_sq_norm_im q
  rw [hq, ← sq_abs, h, add_eq_left, sq_eq_zero_iff, norm_eq_zero] at h1
  have h2 := q.re_add_im
  rw [h1, add_zero] at h2
  rcases eq_or_eq_neg_of_abs_eq h with h3 | h3
  · exact .inl ⟨by rw [← h2, h3, Quaternion.coe_one], h3⟩
  · exact .inr ⟨by rw [← h2, h3, Quaternion.coe_neg, Quaternion.coe_one], h3⟩

end Stabilizer

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {A : M → FormSpace} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {u v : M → ℍ[ℝ]}

omit [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- The points over one point of a slice. -/
private theorem isPreconnected_ray (W : F.Ends N ε) (k : κ) (y : (N k).Slice) :
    IsPreconnected ((fun t => (W.endAt k).map (t, y)) '' {t | 0 < ε k * t}) :=
  ((convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) 0).isPreconnected).image _
    ((W.endAt k).map.continuousOn.comp (by fun_prop) fun _ ht =>
      ((W.endAt k).mem_source_map _).2 ht)

/-- **Gauge transformations which carry a connection to the same connection** differ by locally
constant signs, if the limits of the connection have gaps and each component has an end. -/
theorem QuaternionBundle.Ends.IsAsymptotic.exists_sign [∀ k, ConnectedSpace (N k).Slice]
    (h : W.IsAsymptotic A B) (hA : F.IsConnection A) (hB : ∀ k, ∃ C, (N k).bundle.HasGap (B k) C)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W.endAt k).map.target)
    (hu : u ∈ F.gaugeGroup) (hv : v ∈ F.gaugeGroup)
    (huv : F.gaugeTransform u A = F.gaugeTransform v A) :
    ∃ σ : M → ℤˣ, IsLocallyConstant σ ∧ u = fun x => σ x • v x := by
  set w : M → ℍ[ℝ] := u * fun x => (v x)⁻¹ with hw
  have hwg : w ∈ F.gaugeGroup := mul_mem hu (inv_mem_gaugeGroup hv)
  have hwA : F.gaugeTransform w A = A := by
    rw [hw, gaugeTransform_mul hu (inv_mem_gaugeGroup hv), huv,
      ← gaugeTransform_mul hv (inv_mem_gaugeGroup hv)]
    convert F.gaugeTransform_one A using 2
    exact funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hv x)
  have h1 (x : M) : |(w x).re| = 1 := by
    obtain ⟨y, hy, k, hyk⟩ := hM x
    obtain ⟨C, hC⟩ := hB k
    obtain ⟨z, hz, hzB, hwz⟩ := h.exists_gaugeLimit (k := k) hA hwg (hwA.symm ▸ h) hC
    have hz1 : |(z ((W.endAt k).map.symm y).2).re| = 1 := by
      rcases hC.eq_or_eq_neg (h.isConnection hA k) hz (one_mem _)
        (hzB.trans ((N k).bundle.gaugeTransform_one (B k)).symm) with rfl | rfl <;> simp
    have hy' : y ∈ (fun t => (W.endAt k).map (t, ((W.endAt k).map.symm y).2)) ''
        {t | 0 < ε k * t} := ⟨((W.endAt k).map.symm y).1,
      ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hyk),
      (W.endAt k).map.right_inv hyk⟩
    refine le_antisymm ((PropertyP.abs_re_le_norm _).trans_eq (hwg.2 x))
      (le_of_forall_pos_le_add fun δ hδ => ?_)
    obtain ⟨c, hc⟩ := hwz δ hδ
    have ht : ε k * (ε k * (max c 0 + 1)) = max c 0 + 1 := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
    have h2 := hc (ε k * (max c 0 + 1)) ((W.endAt k).map.symm y).2
      (((le_max_left c 0).trans_lt (lt_add_one _)).trans_eq ht.symm)
    have h3 := (PropertyP.abs_re_le_norm _).trans h2
    rw [Quaternion.re_sub, abs_sub_comm] at h3
    have h4 := abs_re_eq hwg hwA (connectedComponent_eq hy ▸
      (isPreconnected_ray W k _).subset_connectedComponent hy'
        ⟨_, ((le_max_right c 0).trans_lt (lt_add_one _)).trans_eq ht.symm, rfl⟩)
    linarith [abs_sub_abs_le_abs_sub (z ((W.endAt k).map.symm y).2).re
      (w ((W.endAt k).map (ε k * (max c 0 + 1), ((W.endAt k).map.symm y).2))).re]
  have h2 (x : M) : ContinuousAt (fun y => (w y).re) x := by
    simpa [Quaternion.inner_def] using (MetricBundle.isSmoothAt_trivial.1
      (F.isParallel_re.isSmoothAt (hwg.1.isSmoothAt x))).continuousAt
  refine ⟨fun x => if 0 < (w x).re then 1 else -1, (IsLocallyConstant.iff_eventually_eq _).2
    fun x => ?_, funext fun x => ?_⟩
  · rcases eq_one_or_of_abs_re (hwg.2 x) (h1 x) with ⟨-, h3⟩ | ⟨-, h3⟩
    · filter_upwards [(h2 x).eventually_const_lt (h3.symm ▸ zero_lt_one : 0 < (w x).re)]
        with y hy
      simp [hy, h3]
    · filter_upwards [(h2 x).eventually_lt_const (h3.symm ▸ neg_one_lt_zero : (w x).re < 0)]
        with y hy
      simp [hy.not_gt, h3]
  · have h4 : u x = w x * v x := (inv_mul_cancel_right₀ (ne_zero_of_mem_gaugeGroup hv x) _).symm
    rcases eq_one_or_of_abs_re (hwg.2 x) (h1 x) with ⟨h3, h5⟩ | ⟨h3, h5⟩ <;>
    simp [h4, h3]

end Ends

section Pairs

variable {D V V' v G G' u w : ℍ[ℝ]} {ζ ζ' σ τ : ℤˣ} {δ : ℝ}

private theorem norm_units_smul (σ : ℤˣ) (q : ℍ[ℝ]) : ‖σ • q‖ = ‖q‖ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- A sign is determined by its product with a quaternion, up to an error. -/
private theorem units_eq_of_norm_le (hV : ‖V‖ = 1) (h : ‖σ • V - τ • V‖ ≤ 1) : σ = τ := by
  have h2 : ‖V + V‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, hV]
    norm_num
  have h3 : ‖-V - V‖ = 2 := by rw [← neg_add', norm_neg, h2]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
  · rfl
  · norm_num [h2] at h
  · norm_num [h3] at h
  · rfl

/-- The signs at a neck, from the limits of gauge transformations which carry a pair to another. -/
private theorem inv_mul_eq_of_mul_eq (hD : D ≠ 0) (hV : ‖V‖ = 1) (hV' : ‖V'‖ = 1)
    (h : ζ • (D * V) * G = σ • ζ' • (D * V')) (h' : V * G' = τ • V') (hG : ‖G - G'‖ ≤ 1) :
    ζ⁻¹ * ζ' = σ * τ := by
  have h1 : V * G = (ζ * (σ * ζ')) • V' := mul_left_cancel₀ hD <| by
    rw [mul_smul_comm, mul_smul, mul_smul, ← h, smul_mul_assoc, smul_smul, Int.units_mul_self,
      one_smul, mul_assoc]
  have h2 := units_eq_of_norm_le hV' (σ := ζ * (σ * ζ')) (τ := τ) <| by
    rwa [← h1, ← h', ← mul_sub, norm_mul, hV, one_mul]
  rw [← h2, Int.units_inv_eq_self, mul_left_comm σ, mul_left_comm σ σ, ← mul_assoc σ σ,
    Int.units_mul_self, one_mul]

/-- Gauge transformations with the same limits at a neck, from the signs there. -/
private theorem norm_inv_mul_sub_le (hD : ‖D‖ = 1) (hV : ‖V‖ = 1) (h : ζ'⁻¹ * ζ = σ * τ)
    (hu : ‖u - ζ' • (D * v)‖ ≤ δ / 2) (hw : ‖w - v‖ ≤ δ / 2) :
    ‖(ζ • (D * V))⁻¹ * σ • u - V⁻¹ * τ • w‖ ≤ δ := by
  have h1 : (ζ • (D * V))⁻¹ * σ • ζ' • (D * v) = V⁻¹ * τ • v := by
    have h2 : τ = σ * (ζ' * ζ) := by
      rw [← Int.units_inv_eq_self ζ', h, ← mul_assoc, Int.units_mul_self, one_mul]
    have h3 : (ζ • (D * V))⁻¹ = ζ • (V⁻¹ * D⁻¹) := by
      rw [← mul_inv_rev]
      rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp [inv_neg]
    rw [h3, h2, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
      mul_assoc V⁻¹, inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (hD ▸ one_ne_zero))]
    congr 1
    ac_rfl
  have h2 : (ζ • (D * V))⁻¹ * σ • u - V⁻¹ * τ • w =
      (ζ • (D * V))⁻¹ * σ • (u - ζ' • (D * v)) - V⁻¹ * τ • (w - v) := by
    rw [smul_sub, smul_sub, mul_sub, mul_sub, h1]
    abel
  rw [h2]
  refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_halves δ))
  · rwa [norm_mul, norm_inv, norm_units_smul, norm_units_smul, norm_mul, hD, hV, one_mul, inv_one,
      one_mul]
  · rwa [norm_mul, norm_inv, norm_units_smul, hV, inv_one, one_mul]

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {a : L → FormSpace} {b : R → FormSpace}
  {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {B' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (W' W'' a b) in
/-- The pairs of transforms of `a` and `b` with the same limits on the neck belong to the signs at
the necks, modulo the signs which are products of locally constant signs on the halves. -/
def QuaternionBundle.Ends.HaveMatchedPairs : Prop :=
  ∃ θ : (η → ℤˣ) ⧸ W'.neckSigns W'' → (L → FormSpace) × (R → FormSpace),
    (∀ q, F'.IsGaugeEquivalent a (θ q).1 ∧ F''.IsGaugeEquivalent b (θ q).2 ∧
      W'.AreMatched W'' (θ q).1 (θ q).2) ∧
    (∀ q q', W'.IsJointlyEquivalent W'' (θ q) (θ q') → q = q') ∧
    ∀ p : (L → FormSpace) × (R → FormSpace), F'.IsGaugeEquivalent a p.1 →
      F''.IsGaugeEquivalent b p.2 → W'.AreMatched W'' p.1 p.2 →
        ∃ q, W'.IsJointlyEquivalent W'' (θ q) p

/-- **Matched pairs.**  If the limits of two connections on the halves of a neck are gauge
equivalent, and the connections can be joined, then the pairs of transforms with the same limits
belong to the signs at the necks. -/
theorem QuaternionBundle.Ends.CanBeJoined.haveMatchedPairs
    [∀ k, ConnectedSpace (Sum.elim K N k).Slice] [∀ k, ConnectedSpace (Sum.elim K N' k).Slice]
    (h : W'.CanBeJoined W'' a b)
    (hL : ∀ x : L, ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W'.endAt k).map.target)
    (hR : ∀ x : R, ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W''.endAt k).map.target)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b) (hB : W'.IsAsymptotic a B)
    (hB' : W''.IsAsymptotic b B') (hC : ∀ k, ∃ C, (Sum.elim K N k).bundle.HasGap (B k) C)
    (hC' : ∀ k, ∃ C, (Sum.elim K N' k).bundle.HasGap (B' k) C)
    (hBB' : ∀ k, (K k).bundle.IsGaugeEquivalent (B (.inl k)) (B' (.inl k))) :
    W'.HaveMatchedPairs W'' a b := by
  choose d hd hdB using hBB'
  choose g hg g' hg' v v' c hv hv' hgv hgv' hvv' using fun ζ : η → ℤˣ =>
    h a b B B' (.refl a) (.refl b) hB hB' (fun k y => ζ k • d k y)
      (fun k => sign_smul_mem_gaugeGroup (.const _) (hd k)) fun k =>
        (gaugeTransform_sign_smul (.const _) (hd k)).trans (hdB k)
  have hgd (ζ : η → ℤˣ) (k : η) (t : ℝ) (y : (K k).Slice) (ht : c ζ < t) :
      g ζ ((W'.endAt (.inl k)).map (t, y)) = ζ k • (d k y * v' ζ (.inl k) y) :=
    (hgv ζ (.inl k) t y (ht.trans_eq (one_mul t).symm)).trans
      ((hvv' ζ k y).trans (smul_mul_assoc _ _ _))
  have hgd' (ζ : η → ℤˣ) (k : η) (t : ℝ) (y : (K k).Slice) (ht : c ζ < -t) :
      g' ζ ((W''.endAt (.inl k)).map (t, y)) = v' ζ (.inl k) y :=
    hgv' ζ (.inl k) t y (ht.trans_eq (neg_one_mul t).symm)
  have hsign {σ : L → ℤˣ} (hσ : IsLocallyConstant σ) (k : η) (y : (K k).Slice) {t t' : ℝ}
      (ht : 0 < t) (ht' : 0 < t') :
      σ ((W'.endAt (.inl k)).map (t, y)) = σ ((W'.endAt (.inl k)).map (t', y)) :=
    hσ.apply_eq_of_isPreconnected (isPreconnected_ray W' (.inl k) y)
      ⟨t, ht.trans_eq (one_mul t).symm, rfl⟩ ⟨t', ht'.trans_eq (one_mul t').symm, rfl⟩
  have hsign' {σ : R → ℤˣ} (hσ : IsLocallyConstant σ) (k : η) (y : (K k).Slice) {t t' : ℝ}
      (ht : 0 < t) (ht' : 0 < t') :
      σ ((W''.endAt (.inl k)).map (-t, y)) = σ ((W''.endAt (.inl k)).map (-t', y)) :=
    hσ.apply_eq_of_isPreconnected (isPreconnected_ray W'' (.inl k) y)
      ⟨-t, ht.trans_eq (neg_mul_neg 1 t ▸ (one_mul t).symm), rfl⟩
      ⟨-t', ht'.trans_eq (neg_mul_neg 1 t' ▸ (one_mul t').symm), rfl⟩
  refine ⟨fun q => (F'.gaugeTransform (g q.out) a, F''.gaugeTransform (g' q.out) b), fun q =>
    ⟨⟨_, hg _, rfl⟩, ⟨_, hg' _, rfl⟩, _, _, hB.gaugeTransform (hg _) (hv _) (hgv _),
      hB'.gaugeTransform (hg' _) (hv' _) (hgv' _), fun k => ?_⟩, fun q q' h => ?_,
    fun p h1 h2 h3 => ?_⟩
  · have h1 := sign_smul_mem_gaugeGroup (.const (q.out k)) (hd k)
    refine (congrArg (fun w => (K k).bundle.gaugeTransform w (B (.inl k)))
      (funext (hvv' q.out k))).trans ((gaugeTransform_mul h1 (hv' q.out (.inl k)) _).trans
        (congrArg _ ?_))
    exact (gaugeTransform_sign_smul (.const _) (hd k)).trans (hdB k)
  · obtain ⟨G, hG, G', hG', hGG', h1, h2⟩ := h
    obtain ⟨σ, hσ, h3⟩ := hB.exists_sign ha hC hL (mul_mem (hg q.out) hG) (hg q'.out)
      ((gaugeTransform_mul (hg _) hG a).trans h1)
    obtain ⟨τ, hτ, h4⟩ := hB'.exists_sign hb hC' hR (mul_mem (hg' q.out) hG') (hg' q'.out)
      ((gaugeTransform_mul (hg' _) hG' b).trans h2)
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨σ, hσ, τ, hτ, fun k t y ht => ?_⟩
    obtain ⟨c₀, hc₀⟩ := hGG' 1 one_pos
    obtain ⟨t₀, ht₀⟩ := exists_gt (max (max (c q.out) (c q'.out)) (max c₀ 0))
    simp only [max_lt_iff] at ht₀
    have h5 := congrFun h3 ((W'.endAt (.inl k)).map (t₀, y))
    have h6 := congrFun h4 ((W''.endAt (.inl k)).map (-t₀, y))
    rw [Pi.mul_apply, hgd _ k t₀ y ht₀.1.1, hgd _ k t₀ y ht₀.1.2] at h5
    rw [Pi.mul_apply, hgd' _ k (-t₀) y (by simpa using ht₀.1.1),
      hgd' _ k (-t₀) y (by simpa using ht₀.1.2)] at h6
    rw [hsign hσ k y ht ht₀.2.2, hsign' hτ k y ht ht₀.2.2]
    exact inv_mul_eq_of_mul_eq (ne_zero_of_mem_gaugeGroup (hd k) y) ((hv' _ (.inl k)).2 y)
      ((hv' _ (.inl k)).2 y) h5 h6 (hc₀ k t₀ (-t₀) y ht₀.2.1 (by simpa using ht₀.2.1))
  · obtain ⟨a', b'⟩ := p
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨w, hw, rfl⟩ := h2
    obtain ⟨B₁, B₁', hB₁, hB₁', hBB₁⟩ := h3
    have hK (k : η) : ConnectedSpace (K k).Slice :=
      ‹∀ k, ConnectedSpace (Sum.elim K N k).Slice› (.inl k)
    choose C hC₁ using hC
    choose v₀ hv₀ ς hς hς' using fun k => hB.exists_neckLimit (k := k) hB' ha hb (hd k) (hdB k)
      (hC₁ (.inl k)) hu hw hB₁ hB₁' (hBB₁ k)
    set q : (η → ℤˣ) ⧸ W'.neckSigns W'' := QuotientGroup.mk ς
    obtain ⟨σ, hσ, τ, hτ, h4⟩ := QuotientGroup.eq.1 q.out_eq'.symm
    refine ⟨q, _, mul_mem (inv_mem_gaugeGroup (hg _)) (sign_smul_mem_gaugeGroup hσ hu), _,
      mul_mem (inv_mem_gaugeGroup (hg' _)) (sign_smul_mem_gaugeGroup hτ hw), fun δ hδ => ?_,
      (gaugeTransform_inv_mul (hg _) (sign_smul_mem_gaugeGroup hσ hu)).trans
        (gaugeTransform_sign_smul hσ hu),
      (gaugeTransform_inv_mul (hg' _) (sign_smul_mem_gaugeGroup hτ hw)).trans
        (gaugeTransform_sign_smul hτ hw)⟩
    choose c₁ hc₁ using fun k => hς k (δ / 2) (half_pos hδ)
    choose c₂ hc₂ using fun k => hς' k (δ / 2) (half_pos hδ)
    obtain ⟨c₃, hc₃⟩ := (finite_range fun k => max (c₁ k) (c₂ k)).bddAbove
    refine ⟨max (max c₃ 0) (c q.out), fun k t t' y ht ht' => ?_⟩
    simp only [max_lt_iff] at ht ht'
    have h5 := max_le_iff.1 (hc₃ ⟨k, rfl⟩)
    rw [Pi.mul_apply, Pi.mul_apply, hgd _ k t y ht.2, hgd' _ k t' y ht'.2]
    refine norm_inv_mul_sub_le ((hd k).2 y) ((hv' _ (.inl k)).2 y) ?_
      (hc₁ k t y (h5.1.trans_lt ht.1.1)) (hc₂ k t' y (h5.2.trans_lt ht'.1.1))
    rw [← neg_neg t', ← hsign' hτ k y ht.1.2 ht'.1.2]
    exact h4 k t y ht.1.2

end Pairs

end FurtherProofs.InstantonKnot
