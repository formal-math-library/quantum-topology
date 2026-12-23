/-
The field of a birth used for the nodes on its two sides.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs

/-!
# A linearisable field in the model of a birth

Half the gradient in the first coordinate and the linear field in the others raises the function
with the pair and is linear in simple coordinates at both new points.  Outside a product of discs
it is turned into the unit field of the first coordinate, along which the regular function rises
as well, so that orbits leave the region along lines.

## Main definitions

* `BirthModel.axisField s`: the linearisable field.
* `BirthModel.flowField s`: the field turned into the constant one outside a product of discs.

## Main results

* `BirthModel.fderiv_height_flowField_pos`, `BirthModel.fderiv_flat_flowField_pos`.
* `HandleCalculus.IsBirth.exists_flowField`: a pseudo-gradient with this reading in the chart.
-/

noncomputable section

open Set Filter Metric Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

variable {n : ℕ} {s : Fin n → ℝ} {p : Space n}

/-- The field `((p₀² - 1) / 2, sᵢ pᵢ)`. -/
def axisField (s : Fin n → ℝ) (p : Space n) : Space n :=
  WithLp.toLp 2 (Fin.cons ((p 0 ^ 2 - 1) / 2) fun i => s i * p i.succ)

/-- A cut-off in a square: `1` up to `47`, `0` from `55`. -/
def squareCutoff (x : ℝ) : ℝ := smoothTransition ((3025 - x) / 816)

/-- The cut-off of the product of the three discs: the first coordinate, the coordinates of
negative and those of positive sign. -/
def blockCutoff (s : Fin n → ℝ) (p : Space n) : ℝ :=
  squareCutoff (p 0 ^ 2) * squareCutoff ((transSq p - transForm s p) / 2) *
    squareCutoff ((transSq p + transForm s p) / 2)

/-- The field `axisField` inside the product of discs and the first unit vector outside. -/
def flowField (s : Fin n → ℝ) (p : Space n) : Space n :=
  blockCutoff s p • axisField s p + (1 - blockCutoff s p) • basisVector 0

@[simp]
theorem axisField_apply_zero (s : Fin n → ℝ) (p : Space n) :
    axisField s p 0 = (p 0 ^ 2 - 1) / 2 := by
  simp [axisField]

@[simp]
theorem axisField_apply_succ (s : Fin n → ℝ) (p : Space n) (i : Fin n) :
    axisField s p i.succ = s i * p i.succ := by
  simp [axisField]

theorem flowField_apply_succ (s : Fin n → ℝ) (p : Space n) (i : Fin n) :
    flowField s p i.succ = blockCutoff s p * (s i * p i.succ) := by
  simp [flowField]

theorem contDiff_axisField (s : Fin n → ℝ) : ContDiff ℝ ∞ (axisField s) := by
  refine contDiff_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [axisField] <;> fun_prop

theorem contDiff_squareCutoff : ContDiff ℝ ∞ squareCutoff := by
  unfold squareCutoff
  exact smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem contDiff_blockCutoff (s : Fin n → ℝ) : ContDiff ℝ ∞ (blockCutoff s) := by
  have h1 := contDiff_transForm s
  have h2 : ContDiff ℝ ∞ (transSq (n := n)) := by unfold transSq; fun_prop
  have h3 := contDiff_squareCutoff
  exact ((h3.comp (by fun_prop)).mul (h3.comp (by fun_prop))).mul (h3.comp (by fun_prop))

theorem contDiff_flowField (s : Fin n → ℝ) : ContDiff ℝ ∞ (flowField s) :=
  ((contDiff_blockCutoff s).smul (contDiff_axisField s)).add
    ((contDiff_const.sub (contDiff_blockCutoff s)).smul contDiff_const)

theorem squareCutoff_mem_Icc (x : ℝ) : squareCutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem squareCutoff_eq_one {x : ℝ} (hx : x ≤ 2209) : squareCutoff x = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem squareCutoff_eq_zero {x : ℝ} (hx : 3025 ≤ x) : squareCutoff x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem blockCutoff_mem_Icc (s : Fin n → ℝ) (p : Space n) :
    blockCutoff s p ∈ Icc (0 : ℝ) 1 := by
  have h := fun x => squareCutoff_mem_Icc x
  exact ⟨mul_nonneg (mul_nonneg (h _).1 (h _).1) (h _).1,
    mul_le_one₀ (mul_le_one₀ (h _).2 (h _).1 (h _).2) (h _).1 (h _).2⟩

theorem blockCutoff_eq_one (hs : ∀ i, s i ^ 2 = 1) (hp : ‖p‖ ≤ 47) : blockCutoff s p = 1 := by
  have hn := norm_sq_eq p
  have hp2 : ‖p‖ ^ 2 ≤ 2209 := by nlinarith [norm_nonneg p]
  have := abs_le.1 (abs_transForm_le hs p)
  rw [blockCutoff, squareCutoff_eq_one (by linarith [transSq_nonneg p]),
    squareCutoff_eq_one (by nlinarith), squareCutoff_eq_one (by nlinarith)]
  ring

/-- In the ball of radius `47` the field is the linearisable one. -/
theorem flowField_eq_axisField (hs : ∀ i, s i ^ 2 = 1) (hp : ‖p‖ ≤ 47) :
    flowField s p = axisField s p := by
  simp [flowField, blockCutoff_eq_one hs hp]

theorem axisField_axisPoint (s : Fin n → ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    axisField s (axisPoint n u) = 0 := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [hu]

/-- The field raises the function with the pair away from the two points. -/
theorem fderiv_height_axisField_pos (hs : ∀ i, s i ^ 2 = 1) (hp : p ≠ axisPoint n 1)
    (hp' : p ≠ axisPoint n (-1)) : 0 < fderiv ℝ (height s 0) p (axisField s p) := by
  set w : Space n := WithLp.toLp 2 (Fin.cons 0 fun i => s i * p i.succ) with hw
  have hsum : axisField s p = (2⁻¹ : ℝ) • field s p + (2⁻¹ : ℝ) • w := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [w] <;> ring
  have ht : transFormD s p w = 2 * transSq p := by
    rw [transFormD_apply, transSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [w, Fin.cons_succ]
      linear_combination 2 * p i.succ ^ 2 * hs i
  have hQ := transSq_nonneg p
  have hwd : fderiv ℝ (height s 0) p w =
      2 * transSq p - 2 * (p 0 * fderiv ℝ cutoff p w) := by
    rw [(hasFDerivAt_height s 0 p).fderiv]
    simp [ht, show w 0 = 0 by simp [w]]
    ring
  have hb : |p 0 * fderiv ℝ cutoff p w| ≤ transSq p := by
    by_cases hflat : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2
    · simp [fderiv_cutoff_eq_zero hflat, hQ]
    push Not at hflat
    have hu : |p 0| ≤ 46 := abs_le_of_sq_le_sq (by nlinarith [norm_sq_eq p]) (by norm_num)
    have hN : HasFDerivAt (fun q : Space n => 2 - ‖q‖ ^ 2 / 1024)
        (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
      refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
        (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
      ext q; simp; ring
    have hd := ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
      (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
    have e : inner ℝ p w = transForm s p := by
      simp [PiLp.inner_apply, Fin.sum_univ_succ, transForm, w]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD0 : 0 ≤ deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) :=
      smoothTransition.monotone.deriv_nonneg
    have hD := Canon.deriv_smoothTransition_le_two (2 - ‖p‖ ^ 2 / 1024)
    rw [show fderiv ℝ cutoff p = _ from hd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, e, abs_mul]
    rw [abs_of_nonneg hD0, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 1024)]
    calc |p 0| * (deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) * (2 / 1024 * |transForm s p|))
        ≤ 46 * (2 * (2 / 1024 * transSq p)) := by
          gcongr
          exact abs_transForm_le hs p
      _ ≤ transSq p := by linarith
  have hpos := fderiv_height_field_pos hs (left_mem_Icc.2 zero_le_one) hp hp'
  rw [hsum, map_add, map_smul, map_smul, hwd, smul_eq_mul, smul_eq_mul]
  linarith [(abs_le.1 hb).2]

/-- Outside the ball of radius `46` the two functions have one derivative. -/
theorem fderiv_flat_eq_height (s : Fin n → ℝ) (hp : 46 ≤ ‖p‖) :
    fderiv ℝ (flat s) p = fderiv ℝ (height s 0) p := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [((continuous_norm.pow 2).tendsto p).eventually
    (eventually_gt_nhds (show (2048 : ℝ) < ‖p‖ ^ 2 by nlinarith))] with q hq
  exact (height_zero_eq_flat s hq.le).symm

theorem ne_axisPoint_of_le_norm (hp : 46 ≤ ‖p‖) {u : ℝ} (hu : u ^ 2 = 1) :
    p ≠ axisPoint n u := fun h => by
  have h2 := norm_sq_eq p
  simp [h, transSq, hu] at h2 hp
  rcases h2 with h2 | h2 <;> linarith

/-- Outside the ball of radius `46` the turned field raises the regular function. -/
theorem fderiv_flat_flowField_pos (hs : ∀ i, s i ^ 2 = 1) (hp : 46 ≤ ‖p‖) :
    0 < fderiv ℝ (flat s) p (flowField s p) := by
  have h1 : 0 < fderiv ℝ (flat s) p (axisField s p) := by
    rw [fderiv_flat_eq_height s hp]
    exact fderiv_height_axisField_pos hs (ne_axisPoint_of_le_norm hp (one_pow 2))
      (ne_axisPoint_of_le_norm hp (by norm_num))
  have h2 : 0 < fderiv ℝ (flat s) p (basisVector 0) := by
    rw [flat_eq_cubic, (hasFDerivAt_cubic s 1 p).fderiv, cubicD_basisVector_zero]
    positivity
  obtain ⟨hχ0, hχ1⟩ := blockCutoff_mem_Icc s p
  simp only [flowField, map_add, map_smul]
  exact convex_Ioi (0 : ℝ) h1 h2 hχ0 (sub_nonneg.2 hχ1) (add_sub_cancel _ 1)

/-- The turned field raises the function with the pair away from the two points. -/
theorem fderiv_height_flowField_pos (hs : ∀ i, s i ^ 2 = 1) (hp : p ≠ axisPoint n 1)
    (hp' : p ≠ axisPoint n (-1)) : 0 < fderiv ℝ (height s 0) p (flowField s p) := by
  rcases le_or_gt ‖p‖ 47 with h | h
  · rw [flowField_eq_axisField hs h]
    exact fderiv_height_axisField_pos hs hp hp'
  · rw [← fderiv_flat_eq_height s (by linarith)]
    exact fderiv_flat_flowField_pos hs (by linarith)

end BirthModel

open BirthModel

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {G G' : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {j : ℕ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M (Space n)}

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] in
/-- Functions that agree near a point have the same differential there. -/
theorem differential_congr {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x v = differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) g x v := by
  have := hfg.mfderiv_eq (I := 𝓡 (n + 1)) (I' := 𝓘(ℝ, ℝ))
  exact DFunLike.congr_fun this v

/-- A pseudo-gradient of the function without critical points becomes one of the function with
the birth which is unchanged off the ball of radius `120` and reads as `flowField` in that of
radius `110`. -/
theorem IsBirth.exists_flowField (hb : IsBirth G G' j a c ψ)
    (hG : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G')
    (hX : IsPseudoGradient G X) :
    ∃ Y, IsPseudoGradient G' Y ∧ (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) ∧
      (∀ x ∈ ψ.source, x ∉ ψ.symm '' closedBall 0 46 →
        0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) G x (Y x)) ∧
      ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
        differential (𝓡 (n + 1)) (𝓡 (n + 1)) ψ x (Y x) = flowField (morseSign j) (ψ x) := by
  classical
  obtain ⟨V, hV, hVd⟩ : ∃ V : M → EuclideanSpace ℝ (Fin (n + 1)), _ :=
    exists_chartField hb.mem_atlas (contDiff_flowField (morseSign j))
  have hVpos : ∀ x ∈ ψ.source, ¬IsCriticalPoint (𝓡 (n + 1)) G' x →
      0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) G' x (V x) := fun x hx hc => by
    rw [(hVd x hx).2 G' (hG'.mdifferentiableAt (by simp))]
    have hev : G' ∘ ψ.symm =ᶠ[𝓝 (ψ x)] fun y => a * height (morseSign j) 0 y + c :=
      (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun y hy => by
        simp [hb.eq_height _ (ψ.map_target hy), ψ.right_inv hy]
    have hd : DifferentiableAt ℝ (height (morseSign j) 0) (ψ x) :=
      (contDiff_height (morseSign j) 0).differentiable (by simp) _
    rw [hev.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
      fderiv_const_mul hd]
    simp only [fderiv_fun_const, Pi.zero_apply, add_zero, smul_apply, smul_eq_mul]
    rw [hb.isCriticalPoint_iff hG' hx, not_or] at hc
    exact mul_pos hb.scale_pos (fderiv_height_flowField_pos (morseSign_sq j) hc.1 hc.2)
  let b : ContDiffBump (0 : Space n) := ⟨110, 120, by norm_num, by norm_num⟩
  set χ : M → ℝ := ψ.source.indicator fun x => b (ψ x)
  set K := ψ.symm '' closedBall 0 120
  have hKt : closedBall (0 : Space n) 120 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hKt)).isClosed
  have hKs : K ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hKt hy)
  have hsupp : tsupport χ ⊆ K := closure_minimal (fun x hx => by
    have hxs : x ∈ ψ.source := mem_of_indicator_ne_zero hx
    simp only [χ, Function.mem_support, indicator_of_mem hxs] at hx
    refine ⟨ψ x, ?_, ψ.left_inv hxs⟩
    have := b.support_eq ▸ (Function.mem_support.2 hx : ψ x ∈ Function.support b)
    exact ball_subset_closedBall this) hK
  have hχ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_of_tsupport fun x hx => by
    have hxs := hKs (hsupp hx)
    refine ((b.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hxs))).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_source.mem_nhds hxs] with y hy
    simp [χ, indicator_of_mem hy]
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    by_cases hx : x ∈ ψ.source
    · simp only [χ, indicator_of_mem hx]
      exact ⟨b.nonneg, b.le_one⟩
    · simp [χ, indicator_of_notMem hx]
  have hone : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 → χ x = 1 := fun x hx h => by
    simp only [χ, indicator_of_mem hx]
    exact b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)
  have hone' : ∀ x ∈ ψ.symm '' closedBall 0 46, x ∈ ψ.source ∧ χ x = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hyt : y ∈ ψ.target :=
      hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)
    exact ⟨ψ.map_target hyt, hone _ (ψ.map_target hyt) (by
      rw [ψ.right_inv hyt]; linarith [mem_closedBall_zero_iff.1 hy])⟩
  set Y : M → EuclideanSpace ℝ (Fin (n + 1)) := fun x => (1 - χ x) • X x + χ x • V x
  have hout : ∀ x ∉ K, Y x = X x := fun x hx => by
    simp [Y, show χ x = 0 from Function.notMem_support.1 fun h => hx (hsupp (subset_closure h))]
  have hYG : ∀ x ∈ ψ.source, x ∉ ψ.symm '' closedBall 0 46 →
      0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) G x (Y x) := fun x hx hx46 => by
    simp only [Y, map_add, map_smul]
    refine convex_Ioi (0 : ℝ) (hX.pos x (hb.not_isCriticalPoint hG hx)) ?_
      (sub_nonneg.2 (hχ01 x).2) (hχ01 x).1 (sub_add_cancel 1 _)
    rw [mem_Ioi, ← differential_congr (hb.eventuallyEq hx46)]
    exact hVpos x hx fun hc => hb.not_isCriticalPoint hG hx
      ((isCriticalPoint_iff_of_eventuallyEq (hb.eventuallyEq hx46)).1 hc)
  refine ⟨Y, ⟨?_, fun p hp => ?_, fun x hx => ?_⟩, hout, hYG, fun x hx h => ?_⟩
  · exact ((contMDiff_const (c := (1 : ℝ))).sub hχ).smul_section hX.contMDiff_field
      |>.add_section
      (ContMDiffOn.smul_section_of_tsupport hχ.contMDiffOn ψ.open_source (hsupp.trans hKs) hV)
  · by_cases hps : p ∈ ψ.source
    · have hu : ∃ u : ℝ, u ^ 2 = 1 ∧ ψ p = axisPoint n u := by
        rcases (hb.isCriticalPoint_iff hG' hps).1 hp with e | e
        exacts [⟨1, one_pow 2, e⟩, ⟨-1, by norm_num, e⟩]
      obtain ⟨u, hu, e⟩ := hu
      have hn : ‖ψ p‖ ≤ 1 := by
        have h2 := norm_sq_eq (ψ p)
        rw [e] at h2 ⊢
        simp [transSq, hu] at h2
        rcases h2 with h2 | h2 <;> linarith
      have hV0 : V p = 0 := by
        have h := MorseDynamics.mfderiv_symm_differential hb.mem_atlas hps (V p)
        rw [(hVd p hps).1, flowField_eq_axisField (morseSign_sq j) (hn.trans (by norm_num)), e,
          axisField_axisPoint _ hu, map_zero] at h
        exact h.symm
      simp [Y, hone p hps (hn.trans (by norm_num)), hV0]
    · rw [hout p fun h => hps (hKs h)]
      exact hX.eq_zero p
        ((isCriticalPoint_iff_of_eventuallyEq (hb.eventuallyEq_of_notMem hps)).1 hp)
  · by_cases h46 : x ∈ ψ.symm '' closedBall 0 46
    · obtain ⟨hxs, h1⟩ := hone' x h46
      simp only [Y, h1, sub_self, zero_smul, zero_add, one_smul]
      exact hVpos x hxs hx
    · rw [differential_congr (hb.eventuallyEq h46)]
      by_cases hxs : x ∈ ψ.source
      · exact hYG x hxs h46
      · rw [hout x fun h => hxs (hKs h)]
        exact hX.pos x fun hc => hx ((isCriticalPoint_iff_of_eventuallyEq
          (hb.eventuallyEq h46)).2 hc)
  · simp only [Y, hone x hx h, sub_self, zero_smul, zero_add, one_smul]
    exact (hVd x hx).1

end HandleCalculus

end
