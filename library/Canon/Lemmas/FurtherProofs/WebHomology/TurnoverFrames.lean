/-
Frames of bundles over the regular part of the product of the line and the two-sphere with three
cone points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ConvexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Product
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverCones

/-!
# Frames over the regular part

Bundles of quaternion algebras over the product of an interval and the two-sphere with three cone
points have frames over two convex cones, which cover the regular part.  These differ by unit
quaternions over three convex corners of the first cone.  So the first frame can be changed such
that it continues the second one.

## Main definition

* `FurtherProofs.WebHomology.Turnover.IsConeFrame`: frames over a cone.

## Main results

* `FurtherProofs.WebHomology.Turnover.exists_isConeFrame`: frames over convex cones.
* `FurtherProofs.WebHomology.Turnover.exists_frame`: frames over the regular part.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Metric Manifold Filter Module

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open TightWeb Orbifold Orbifold.OrbifoldSpace

/-- A general constant can be joined to given functions without zeros by segments which avoid the
origin. -/
private theorem exists_forall_add_smul_ne_zero {P W ι : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Finite ι] (hPW : finrank ℝ P < finrank ℝ W) {U : ι → Set P}
    (hU : ∀ i, IsOpen (U i)) {a : ι → P → W} {σ : ι → P → ℝ} (ha : ∀ i, ContDiffOn ℝ 1 (a i) (U i))
    (hσ : ∀ i, ContDiffOn ℝ 1 (σ i) (U i)) (h0 : ∀ i, ∀ y ∈ U i, a i y ≠ 0) :
    ∃ c ≠ 0, ∀ i, ∀ y ∈ U i, c + σ i y • (a i y - c) ≠ 0 := by
  let f (i : ι) (y : P) : W := (σ i y / (σ i y - 1)) • a i y
  have h1 (i) : dimH (f i '' {y ∈ U i | σ i y ≠ 1}) ≤ finrank ℝ P := by
    refine (dimH_image_le_of_locally_lipschitzOn fun y hy => ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank P))
    have hy' := (hU i).mem_nhds hy.1
    have hs := (hσ i).contDiffAt hy'
    obtain ⟨K, t, ht, hK⟩ := ((hs.div (hs.sub contDiffAt_const) (sub_ne_zero.2 hy.2)).smul
      ((ha i).contDiffAt hy')).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  have h2 : Dense (⋃ i, f i '' {y ∈ U i | σ i y ≠ 1})ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    have := Finite.to_countable (α := ι)
    rw [dimH_iUnion]
    exact (iSup_le h1).trans_lt (by exact_mod_cast hPW)
  have : Nontrivial W := finrank_pos_iff.1 hPW.pos
  obtain ⟨c, hc0, hc⟩ := h2.inter_open_nonempty {0}ᶜ isOpen_compl_singleton (exists_ne 0)
  refine ⟨c, hc0, fun i y hy h => ?_⟩
  by_cases h3 : σ i y = 1
  · exact h0 i y hy (by simpa [h3] using h)
  · refine hc (mem_iUnion.2 ⟨i, y, ⟨hy, h3⟩, ?_⟩)
    have h4 : (σ i y - 1) • c = σ i y • a i y := by
      rw [sub_smul, one_smul, ← sub_eq_zero, ← neg_eq_zero, ← h, smul_sub]
      abel
    show (σ i y / (σ i y - 1)) • a i y = c
    rw [div_eq_inv_mul, mul_smul, ← h4, inv_smul_smul₀ (sub_ne_zero.2 h3)]

/-- The points of the upper cone with a negative coordinate. -/
def corner (k : Fin 3) : Set Space := upperCone ∩ {y | y k < 0}

theorem isOpen_corner (k : Fin 3) : IsOpen (corner k) :=
  isOpen_upperCone.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem nonneg_of_mem_corner {i k : Fin 3} {y : Space} (hy : y ∈ corner k) (hi : i ≠ k) :
    0 ≤ y i := by
  have h1 := halfTurn_mem_lowerCone hy.1 hy.2 i
  rw [halfTurn_apply, if_neg hi] at h1
  linarith

/-- The depth of a point in a corner. -/
private def depth (k : Fin 3) (y : Space) : ℝ := -y k * ∑ i, (∑ j, y j - y i)⁻¹

private theorem contDiffOn_depth (k : Fin 3) : ContDiffOn ℝ ∞ (depth k) upperCone :=
  ContDiffOn.mul (by fun_prop) (ContDiffOn.sum fun i _ => ContDiffOn.inv (by fun_prop)
    fun _ hy => (sub_pos.2 (hy i)).ne')

private theorem depth_nonpos {k : Fin 3} {y : Space} (hy : y ∈ upperCone) (hk : 0 ≤ y k) :
    depth k y ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hk)
    (Finset.sum_nonneg fun i _ => inv_nonneg.2 (sub_pos.2 (hy i)).le)

private theorem two_le_depth {i k : Fin 3} {y : Space} (hy : y ∈ corner k)
    (hi : 2 * (∑ j, y j - y i) < -y k) : 2 ≤ depth k y := by
  have h (i) : 0 < ∑ j, y j - y i := sub_pos.2 (hy.1 i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i =>
    (∑ j, y j - y i)⁻¹) (fun i _ => (inv_pos.2 (h i)).le) (Finset.mem_univ i)) (neg_pos.2 hy.2).le)
  rw [← div_eq_mul_inv, le_div_iff₀ (h i)]
  exact hi.le

variable {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover) 3} {F : QuaternionBundle T}
  {C : Set Space} {U V : Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Space → ℍ[ℝ]}

/-- The maps `U y` are a frame of the bundle over the image of the cone `C`. -/
structure IsConeFrame (F : QuaternionBundle T) (C : Set Space) (U : Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop where
  map_mul (y : Space) (p q : ℍ[ℝ]) : U y (p * q) = U y p * U y q
  isSmoothAt_iff {y : Space} : y ∈ C → ∀ {f : ℝ × Turnover → ℍ[ℝ]}, F.IsSmoothAt f (place y) ↔
    ContDiffAt ℝ ∞ (fun z => (U z).symm (f (place z))) y

/-- **Frames over convex cones.** -/
theorem exists_isConeFrame (F : QuaternionBundle T) (hC : IsOpen C) (hc : Convex ℝ C)
    (h0 : 0 ∉ C) : ∃ U, IsConeFrame F C U := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e (i : Fin 3) (x : Space) : TangentSpace 𝓘(ℝ, Space) x := b i
  have hb : IsLocalFrameOn 𝓘(ℝ, Space) Space ∞ e univ :=
    ⟨fun _ => b.toBasis.linearIndependent, fun _ => b.toBasis.span_eq.ge, fun i =>
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩
  let j : OpenPartialHomeomorph Space (Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover)) :=
    polar.restrOpen C hC
  have hj : ContMDiffOn 𝓘(ℝ, Space) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j j.source :=
    contMDiffOn_polar.mono inter_subset_left
  have hj' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Space) ∞ j.symm j.target :=
    contMDiffOn_polar_symm.mono inter_subset_left
  have hjs : j.source = C := inter_eq_right.2 fun y hy h => h0 (h ▸ hy)
  have hK : IsCompact (Icc (-2) 2 ×ˢ univ : Set (ℝ × sphere (0 : Space) 1)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨U, hU, hUc⟩ := F.onCover.exists_isCovered_trivial hj hj' (hjs ▸ hc)
    (K := (Icc (-2) 2 ×ˢ univ : Set (ℝ × sphere (0 : Space) 1))) hK
    (fun p hp => ⟨Ioo_subset_Icc_self hp.1.1, mem_univ _⟩) (.ofFrame hb)
  refine ⟨U, hU, fun {y} hy f => (MetricBundle.isSmoothAt_proj (y := j y)).trans
    ⟨fun h => contMDiffAt_iff_contDiffAt.1 ?_, fun h => ?_⟩⟩
  · refine (InstantonKnot.MetricBundle.isSmoothAt_trivial.1 ((hUc.symm hj').isSmoothAt
      (f := f ∘ proj) (y := y) (by simpa using hj) (hjs ▸ hy :) h)).congr_of_eventuallyEq ?_
    filter_upwards [hC.mem_nhds hy] with z hz
    show _ = (U (j.symm (j z))).symm _
    rw [j.left_inv (hjs ▸ hz :)]
    rfl
  · have h1 := hUc.isSmoothAt hj' (j.map_source (hjs ▸ hy)) (f := fun z => (U z).symm (f (place z)))
      (InstantonKnot.MetricBundle.isSmoothAt_trivial.2 (by
        rw [j.left_inv (hjs ▸ hy)]
        exact h.contMDiffAt))
    refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq h1 ?_
    filter_upwards [j.open_target.mem_nhds (j.map_source (hjs ▸ hy))] with w hw
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (f ∘ proj) (j.right_inv hw).symm

/-- The frames over the two cones differ by unit quaternions over the corners. -/
private theorem exists_turn (hU : IsConeFrame F upperCone U) (hV : IsConeFrame F lowerCone V)
    (k : Fin 3) : ∃ a : Space → ℍ[ℝ], ContDiffOn ℝ ∞ a (corner k) ∧ ∀ y ∈ corner k, ‖a y‖ = 1 ∧
      ∀ q, (U y).symm (V (halfTurn k y) q) = a y * q * (a y)⁻¹ := by
  refine InstantonKnot.exists_conj_of_map_mul (isOpen_corner k)
    (convex_upperCone.inter (convex_halfSpace_apply k))
    (τ := fun y => (V (halfTurn k y)).trans (U y).symm)
    (fun y p q => (U y).injective (by simp [hU.map_mul, hV.map_mul])) fun q y hy => ?_
  classical
  -- the section which is constant for the frame over the lower cone
  let f (x : ℝ × Turnover) : ℍ[ℝ] := if h : ∃ z ∈ lowerCone, place z = x then V h.choose q else 0
  have hf {z : Space} (hz : z ∈ lowerCone) : f (place z) = V z q := by
    have h : ∃ z' ∈ lowerCone, place z' = place z := ⟨z, hz, rfl⟩
    simp only [f, dif_pos h]
    rw [injOn_place_lowerCone h.choose_spec.1 hz h.choose_spec.2]
  have h1 {y : Space} (hy : y ∈ corner k) : halfTurn k y ∈ lowerCone :=
    halfTurn_mem_lowerCone hy.1 hy.2
  have h2 {y : Space} (hy : y ∈ corner k) : place (halfTurn k y) = place y :=
    place_halfTurn (ne_of_mem_of_not_mem hy.1 zero_notMem_upperCone) k
  have h3 : F.IsSmoothAt f (place (halfTurn k y)) := by
    refine (hV.isSmoothAt_iff (h1 hy)).2 (contDiffAt_const (c := q).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_lowerCone.mem_nhds (h1 hy)] with z hz
    rw [hf hz, LinearIsometryEquiv.symm_apply_apply]
  rw [h2 hy] at h3
  refine (((hU.isSmoothAt_iff hy.1).1 h3).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_corner k).mem_nhds hy] with z hz
  rw [← h2 hz, hf (h1 hz)]
  rfl

/-- The quaternions by which the frame over the upper cone is changed. -/
private theorem exists_factor (hU : IsConeFrame F upperCone U) (hV : IsConeFrame F lowerCone V) :
    ∃ b : Space → ℍ[ℝ], ContDiffOn ℝ ∞ b upperCone ∧ (∀ y ∈ upperCone, b y ≠ 0) ∧
      ∀ k, ∀ y ∈ corner k, ∀ i, 2 * (∑ j, y j - y i) < -y k →
        ∀ q, (U y).symm (V (halfTurn k y) q) = b y * q * (b y)⁻¹ := by
  choose a ha ha1 using exists_turn hU hV
  let σ (k : Fin 3) (y : Space) : ℝ := Real.smoothTransition (depth k y - 1)
  have hσ (k) : ContDiffOn ℝ ∞ (σ k) upperCone :=
    Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_depth k).sub contDiffOn_const)
  obtain ⟨c, hc0, hc⟩ := exists_forall_add_smul_ne_zero (P := Space) (W := ℍ[ℝ])
    (by simp [Quaternion.finrank_eq_four]) isOpen_corner (a := a) (σ := σ)
    (fun k => (ha k).of_le (by simp))
    (fun k => ((hσ k).mono inter_subset_left).of_le (by simp)) fun k y hy =>
      norm_ne_zero_iff.1 (by simp [ha1 k y hy])
  have h0 {k : Fin 3} {y : Space} (hy : depth k y ≤ 1) : σ k y • (a k y - c) = 0 := by
    rw [show σ k y = 0 from Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hy), zero_smul]
  have h1 {k : Fin 3} {y : Space} (hy : y ∈ corner k) :
      c + ∑ i, σ i y • (a i y - c) = c + σ k y • (a k y - c) := by
    rw [Finset.sum_eq_single k (fun i _ hi => h0 ((depth_nonpos hy.1
      (nonneg_of_mem_corner hy hi)).trans zero_le_one)) (by simp)]
  refine ⟨fun y => c + ∑ k, σ k y • (a k y - c), contDiffOn_const.add (.sum fun k _ y hy =>
    ContDiffAt.contDiffWithinAt ?_), fun y hy => ?_, fun k y hy i hi q => ?_⟩
  · have hy' := isOpen_upperCone.mem_nhds hy
    obtain hk | hk := lt_or_ge (y k) 0
    · exact ((hσ k).contDiffAt hy').smul
        (((ha k).contDiffAt ((isOpen_corner k).mem_nhds ⟨hy, hk⟩)).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [((contDiffOn_depth k).continuousOn.continuousAt hy').eventually_lt
        continuousAt_const ((depth_nonpos hy hk).trans_lt zero_lt_one)] with z hz
      exact h0 hz.le
  · by_cases h : ∃ k, y k < 0
    · obtain ⟨k, hk⟩ := h
      exact (h1 ⟨hy, hk⟩).trans_ne (hc k y ⟨hy, hk⟩)
    · push Not at h
      simpa [h0 ((depth_nonpos hy (h _)).trans zero_le_one)] using hc0
  · have h3 : σ k y = 1 := Real.smoothTransition.one_of_one_le (by linarith [two_le_depth hy hi])
    beta_reduce
    rw [h1 hy, h3, one_smul, add_sub_cancel]
    exact (ha1 k y hy).2 q

/-- The frame at one point: the changed one over the upper cone, and otherwise that over the lower
cone. -/
private theorem exists_quaternion (hU : IsConeFrame F upperCone U) (hV : IsConeFrame F lowerCone V)
    (hb : ∀ y ∈ upperCone, b y ≠ 0) (x : ℝ × Turnover) : ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧
      (∀ y ∈ upperCone, place y = x → ∀ q, (U y).symm (p * q * p⁻¹) = b y * q * (b y)⁻¹) ∧
      ((∀ y ∈ upperCone, place y ≠ x) → ∀ z ∈ lowerCone, place z = x → ∀ q,
        (V z).symm (p * q * p⁻¹) = q) := by
  have h1 {W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : ∀ p q, W (p * q) = W p * W q) :
      ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∀ q, W q = p * q * p⁻¹ := by
    obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
      (τ := fun _ => W) (fun _ => hW) fun p => contDiffOn_const
    exact ⟨u 0, hu 0 (mem_univ _)⟩
  by_cases h : ∃ y ∈ upperCone, place y = x
  · obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨u, hu, hUu⟩ := h1 (hU.map_mul y)
    have h2 : ‖b y‖ ≠ 0 := norm_ne_zero_iff.2 (hb y hy)
    refine ⟨u * (‖b y‖⁻¹ • b y), ?_, fun y' hy' h q => ?_, fun h => absurd rfl (h y hy)⟩
    · rw [norm_mul, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2, one_mul]
    · rw [injOn_place_upperCone hy' hy h, LinearIsometryEquiv.symm_apply_eq, hUu, mul_inv_rev,
        smul_inv₀]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ (inv_ne_zero h2), one_smul]
  · push Not at h
    by_cases h' : ∃ z ∈ lowerCone, place z = x
    · obtain ⟨z, hz, rfl⟩ := h'
      obtain ⟨u, hu, hVu⟩ := h1 (hV.map_mul z)
      refine ⟨u, hu, fun y hy hyx => absurd hyx (h y hy), fun _ z' hz' h q => ?_⟩
      rw [injOn_place_lowerCone hz' hz h, LinearIsometryEquiv.symm_apply_eq, hVu]
    · exact ⟨1, norm_one, fun y hy hyx => absurd hyx (h y hy), fun _ z hz hzx =>
        absurd ⟨z, hz, hzx⟩ h'⟩

/-- **Frames over the regular part.** -/
theorem exists_frame (F : QuaternionBundle T) : ∃ p : ℝ × Turnover → ℍ[ℝ], (∀ x, ‖p x‖ = 1) ∧
    ∀ y, (∀ k, halfTurn k y ≠ y) → ∀ q, F.IsSmoothAt (fun x => p x * q * (p x)⁻¹) (place y) := by
  obtain ⟨U, hU⟩ := exists_isConeFrame F isOpen_upperCone convex_upperCone zero_notMem_upperCone
  obtain ⟨V, hV⟩ := exists_isConeFrame F isOpen_lowerCone convex_lowerCone zero_notMem_lowerCone
  obtain ⟨b, hb, hb0, hbV⟩ := exists_factor hU hV
  choose p hp hpU hpV using exists_quaternion hU hV hb0
  have h1 {y : Space} (hy : y ∈ upperCone) (q : ℍ[ℝ]) :
      F.IsSmoothAt (fun x => p x * q * (p x)⁻¹) (place y) := by
    have h2 := hb.contDiffAt (isOpen_upperCone.mem_nhds hy)
    have h3 : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] => q⁻¹) (b y) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (Units.mk0 (b y) (hb0 y hy))
    refine (hU.isSmoothAt_iff hy).2 (((h2.mul (contDiffAt_const (c := q))).mul
      (h3.comp y h2)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_upperCone.mem_nhds hy] with z hz using hpU _ z hz rfl q
  refine ⟨p, hp, fun y hy q => ?_⟩
  obtain ⟨z, hzy, hz⟩ := exists_mem_cone hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy 0 (by simpa using halfTurn_smul 0 0 (0 : Space))
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz.elim zero_notMem_upperCone zero_notMem_lowerCone
  rw [(place_eq_iff hy0 hz0).2 hzy]
  by_cases h : ∃ w ∈ upperCone, place w = place z
  · obtain ⟨w, hw, hwz⟩ := h
    exact hwz ▸ h1 hw q
  push Not at h
  replace hz : z ∈ lowerCone := hz.resolve_left fun hz => h z hz rfl
  refine (hV.isSmoothAt_iff hz).2 (contDiffAt_const (c := q).congr_of_eventuallyEq ?_)
  -- near the point the changed frame agrees with that over the lower cone
  have h2 (k : Fin 3) : ∀ᶠ w in 𝓝 z, ∃ i, 2 * (∑ j, halfTurn k w j - halfTurn k w i) <
      -halfTurn k w k := by
    have h3 : halfTurn k z ∉ upperCone := fun h3 => h _ h3 (place_halfTurn hz0 k)
    simp only [upperCone, mem_ofPred_eq, not_forall, not_lt] at h3
    obtain ⟨i, hi⟩ := h3
    have h4 (j) : Continuous fun w => halfTurn k w j :=
      (PiLp.continuous_apply 2 _ j).comp (contDiff_halfTurn k).continuous
    refine (((continuous_const.mul ((continuous_finsetSum _ fun j _ => h4 j).sub
      (h4 i))).continuousAt).eventually_lt (h4 k).neg.continuousAt ?_).mono fun w hw => ⟨i, hw⟩
    have h5 : halfTurn k z k < 0 := by
      rw [halfTurn_apply, if_pos rfl]
      exact hz k
    show 2 * (∑ j, halfTurn k z j - halfTurn k z i) < -halfTurn k z k
    linarith
  filter_upwards [eventually_all.2 h2, isOpen_lowerCone.mem_nhds hz] with w hw hwC
  by_cases h3 : ∃ y ∈ upperCone, place y = place w
  · obtain ⟨y, hy, hyw⟩ := h3
    obtain rfl | ⟨k, rfl⟩ := (place_eq_iff (ne_of_mem_of_not_mem hy zero_notMem_upperCone)
      (ne_of_mem_of_not_mem hwC zero_notMem_lowerCone)).1 hyw
    · exact absurd (halfTurn_mem_lowerCone hy (hwC 0)) (halfTurn_notMem_lowerCone hwC 0)
    · obtain ⟨i, hi⟩ := hw k
      rw [halfTurn_halfTurn] at hi
      rw [LinearIsometryEquiv.symm_apply_eq]
      exact (U y).symm.injective ((hpU _ y hy hyw q).trans
        (hbV k y ⟨hy, by simpa [halfTurn_apply] using hwC k⟩ i hi q).symm)
  · push Not at h3
    exact hpV _ h3 w hwC rfl q

end FurtherProofs.WebHomology.Turnover
