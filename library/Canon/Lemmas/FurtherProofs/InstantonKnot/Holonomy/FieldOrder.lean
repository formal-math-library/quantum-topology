/-
The derivatives of all orders of the gradient of a function of holonomies along a path of
connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FormOrder

/-!
# Derivatives of fields along loops

Along a path of connections the gradient of a function of holonomies is a function of the time of
the path and of the time and the parameter of the loop.  Its derivatives are bounded by the
integrals over the loops of the covariant derivatives of the connections.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.enorm_iteratedFDeriv_field_le`,
  `FurtherProofs.InstantonKnot.LoopSystem.enorm_iteratedFDeriv_fieldDeriv_le`: the bounds.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Calculus

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}

/-- The derivatives of a linear map. -/
theorem norm_iteratedFDeriv_clm_le (L : X →L[ℝ] Y) (hm : 1 ≤ m) (x : X) :
    ‖iteratedFDeriv ℝ m L x‖ ≤ ‖L‖ := by
  rcases m with _ | _ | m
  · exact absurd hm (by norm_num)
  · rw [norm_iteratedFDeriv_one, L.fderiv]
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp

/-- The derivatives of a function composed with an affine map that does not stretch. -/
theorem enorm_iteratedFDeriv_comp_affine_le {G : Y → Z} (hG : ContDiff ℝ ∞ G) {L : X →L[ℝ] Y}
    (hL : ‖L‖ ≤ 1) (c : Y) (m : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ m (fun x => G (L x + c)) x‖ₑ ≤ ‖iteratedFDeriv ℝ m G (L x + c)‖ₑ := by
  have h1 : ContDiff ℝ ∞ fun y => G (y + c) := hG.comp (contDiff_id.add contDiff_const)
  have h2 := L.iteratedFDeriv_comp_right h1 x (i := m) (mod_cast le_top)
  rw [iteratedFDeriv_comp_add_right] at h2
  refine enorm_le_iff_norm_le.2 ((congrArg norm h2).trans_le
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_))
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

theorem enorm_iteratedFDeriv_add_le {f g : X → Y} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (x : X) : ‖iteratedFDeriv ℝ m (fun x => f x + g x) x‖ₑ ≤
      ‖iteratedFDeriv ℝ m f x‖ₑ + ‖iteratedFDeriv ℝ m g x‖ₑ := by
  have h : ‖iteratedFDeriv ℝ m (fun x => f x + g x) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ :=
    (congrArg norm (iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt)).trans_le
      (norm_add_le _ _)
  exact (ENNReal.coe_le_coe.2 h).trans_eq (ENNReal.coe_add _ _)

theorem enorm_iteratedFDeriv_sum_le {ι : Type*} {s : Finset ι} {f : ι → X → Y}
    (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) (x : X) :
    ‖iteratedFDeriv ℝ m (fun x => ∑ i ∈ s, f i x) x‖ₑ ≤
      ∑ i ∈ s, ‖iteratedFDeriv ℝ m (f i) x‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, iteratedFDeriv_fun_zero]
    exact (ENNReal.coe_eq_zero.2 nnnorm_zero).le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (enorm_iteratedFDeriv_add_le (hf i (Finset.mem_insert_self i s)) (ContDiff.sum fun j hj =>
      hf j (Finset.mem_insert_of_mem hj)) x).trans
        (add_le_add_right (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) _)

theorem enorm_iteratedFDeriv_comp_left_le (L : Y →L[ℝ] Z) {f : X → Y}
    (hf : ContDiff ℝ m f) (x : X) : ‖iteratedFDeriv ℝ m (fun x => L (f x)) x‖ₑ ≤
      ‖L‖₊ * ‖iteratedFDeriv ℝ m f x‖ₑ :=
  (ENNReal.coe_le_coe.2 (L.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl)).trans_eq
    (ENNReal.coe_mul _ _)

/-- The derivatives of the product with a function of compact support. -/
theorem exists_sum_enorm_iteratedFDeriv_smul_le {χ : X → ℝ} (hχ : HasBoundedDerivs m χ) :
    ∃ C : ℝ≥0, ∀ g : X → Y, ContDiff ℝ m g → ∀ (x : X) (R B : ℝ≥0), 1 ≤ R →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ₑ ≤ B * R ^ i) →
        ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (fun x => χ x • g x) x‖ₑ ≤
          C * B * R ^ m := by
  obtain ⟨D, hD⟩ := hχ
  refine ⟨∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (i + 1), i.choose l * D,
    fun g hg x R B hR h => ?_⟩
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_iteratedFDeriv_smul_le hD.contDiff hg x
    (mod_cast hi'))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofNNReal_finsetSum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
    ofReal_norm, ENNReal.ofReal_natCast, ENNReal.coe_mul, ENNReal.coe_natCast,
    mul_assoc _ _ (R ^ m : ℝ≥0∞)]
  refine mul_le_mul' (mul_le_mul_right (enorm_le_coe.2 (hD.nnnorm_le
    ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans hi') x)) _)
    ((h (i - l) ((Nat.sub_le i l).trans hi')).trans (mul_le_mul_right ?_ _))
  exact pow_le_pow_right₀ (ENNReal.one_le_coe_iff.2 hR) ((Nat.sub_le i l).trans hi')

/-- The derivatives of a function with values in a product. -/
theorem enorm_iteratedFDeriv_prodMk_le {f : X → Y} {g : X → Z} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) {x : X} {R : ℝ≥0∞} (h : ‖iteratedFDeriv ℝ m f x‖ₑ ≤ R)
    (h' : ‖iteratedFDeriv ℝ m g x‖ₑ ≤ R) : ‖iteratedFDeriv ℝ m (fun x => (f x, g x)) x‖ₑ ≤ R := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt le_rfl]
  refine (ENNReal.coe_le_coe.2 (ContinuousMultilinearMap.opNNNorm_prod _ _).le).trans ?_
  rw [ENNReal.coe_max]
  exact max_le h h'

/-- The derivatives of finitely many functions. -/
theorem enorm_iteratedFDeriv_pi_le {ι : Type*} [Fintype ι] {f : ι → X → Y}
    (hf : ∀ i, ContDiff ℝ m (f i)) {x : X} {R : ℝ≥0∞} (h : ∀ i, ‖iteratedFDeriv ℝ m (f i) x‖ₑ ≤ R) :
    ‖iteratedFDeriv ℝ m (fun x i => f i x) x‖ₑ ≤ R := by
  cases R with
  | top => exact le_top
  | coe R => exact enorm_le_coe.2 (nnnorm_iteratedFDeriv_pi_le hf fun i => enorm_le_coe.1 (h i))

/-- The integral of a function over the unit interval after a change of scale. -/
theorem lintegral_comp_mul_le (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Icc (0 : ℝ) 1, g (t * s) = ENNReal.ofReal t⁻¹ * ∫⁻ s in Icc 0 t, g s := by
  have h1 : MeasurableEmbedding fun s : ℝ => t * s :=
    (Homeomorph.mulLeft₀ t ht.ne').measurableEmbedding
  have h2 : (fun s : ℝ => t * s) ⁻¹' Icc 0 t = Icc 0 1 := by
    ext s
    simp [mul_nonneg_iff_of_pos_left ht, mul_le_iff_le_one_right ht]
  have h3 := h1.restrict_map volume (Icc 0 t)
  rw [h2, Real.map_volume_mul_left ht.ne'] at h3
  rw [← h1.lintegral_map, ← h3, Measure.restrict_smul, lintegral_smul_measure,
    abs_of_pos (inv_pos.2 ht), smul_eq_mul]

end Calculus

namespace LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) (j : ι)

/-- The change of the time of a loop by a factor. -/
private def scale (s : ℝ) : ℝ × (ℝ × Plane) →L[ℝ] ℝ × (ℝ × Plane) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((s • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ Plane))

private theorem norm_scale_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖scale s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  refine max_le (norm_fst_le z) (max_le ?_ ((norm_snd_le z.2).trans (norm_snd_le z)))
  refine le_trans ?_ ((norm_fst_le z.2).trans (norm_snd_le z))
  exact (norm_smul s z.2.1).trans_le (mul_le_of_le_one_left (norm_nonneg _)
    ((Real.norm_of_nonneg hs.1).trans_le hs.2))

variable {m : ℕ} {K : ℝ≥0} (hK : ∀ i ≤ m, S.IsFormBound i K)
  {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (hA : F.forms.cylinder.IsSmooth fun q : ℝ × N => A q.1 q.2)
include hK hA

/-- The derivatives of a path of forms up to a time of the loop. -/
theorem enorm_iteratedFDeriv_path_le (r : ℝ) {t : ℝ}
    (ht : t ∈ Icc Real.pi (4 * Real.pi + S.width)) (y : Plane) :
    ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.path j (A z.1) z.2) (r, (t, y))‖ₑ ≤
      (5 * 2 ^ m * K : ℝ≥0) * ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
        F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y)) := by
  have ht' : 0 < t := Real.pi_pos.trans_le ht.1
  have ht5 : t ≤ 5 * Real.pi := ht.2.trans (by linarith [S.width_le])
  have h5 : (1 : ℝ) ≤ 5 * Real.pi := by linarith [Real.two_le_pi]
  have hA' : F.forms.IsSmoothFamily univ A := fun k => (hA k).mono fun z hz => hz.2
  have hG := S.contDiff_form j hA'
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) =>
      z.2.1 • S.form j (A z.1) (z.2.1 * s, z.2.2)) (r, (t, y))‖ₑ ≤ 2 ^ m *
        (ENNReal.ofReal (5 * Real.pi) *
          (K * F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (t * s, y)))) := by
    have h2 : (fun z : ℝ × (ℝ × Plane) => z.2.1 • S.form j (A z.1) (z.2.1 * s, z.2.2)) =
        fun z => (ContinuousLinearMap.fst ℝ ℝ Plane ∘L ContinuousLinearMap.snd ℝ ℝ _) z •
          (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (scale s z + 0) := by
      funext z
      rw [add_zero, mul_comm]
      rfl
    have h3 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) =>
        (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (scale s z + 0) :=
      hG.comp ((scale s).contDiff.add contDiff_const)
    rw [h2, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_iteratedFDeriv_smul_le (ContinuousLinearMap.contDiff _)
      h3 (r, (t, y)) (mod_cast le_top))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
      show (2 : ℝ≥0∞) ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ≥0∞) by
        exact_mod_cast (Nat.sum_range_choose m).symm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ofReal_norm (iteratedFDeriv ℝ (m - i) _ _), ENNReal.ofReal_natCast, mul_assoc]
    refine mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      ((enorm_iteratedFDeriv_comp_affine_le hG (norm_scale_le hs) 0 _ _).trans ?_)) _
    · rcases i.eq_zero_or_pos with rfl | hi
      · exact norm_iteratedFDeriv_zero.trans_le ((abs_of_pos ht').trans_le ht5)
      · exact ((norm_iteratedFDeriv_clm_le _ hi _).trans ((ContinuousLinearMap.opNorm_comp_le
          _ _).trans (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ ℝ Plane) (norm_nonneg _)
            (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × Plane))))).trans h5
    · rw [add_zero]
      refine le_trans (le_of_eq ?_) ((hK (m - i) (Nat.sub_le m i) j A hA r (t * s, y)).trans
        (mul_le_mul_right (MetricBundle.orderSize_le_orderSize (Nat.sub_le m i)) _))
      rw [mul_comm t s]
      rfl
  have hb : ContDiff ℝ ∞ fun z : (ℝ × (ℝ × Plane)) × ℝ =>
      z.1.2.1 • S.form j (A z.1.1) (z.1.2.1 * z.2, z.1.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).smul (hG.comp
      ((contDiff_fst.comp contDiff_fst).prodMk (((contDiff_fst.comp
        (contDiff_snd.comp contDiff_fst)).mul contDiff_snd).prodMk
          (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
  refine (PathSpace.enorm_iteratedFDeriv_ofFun_le hb m (r, (t, y))).trans
    ((setLIntegral_mono' measurableSet_Icc h1).trans ?_)
  rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_comp_mul_le (fun s =>
      F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y))) ht']
  have h6 : ENNReal.ofReal (5 * Real.pi) * ENNReal.ofReal t⁻¹ ≤ 5 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (q := 5) ?_).trans_eq (by simp)
    rw [← div_eq_mul_inv, div_le_iff₀ ht']
    linarith [ht.1]
  calc _ = ENNReal.ofReal (5 * Real.pi) * ENNReal.ofReal t⁻¹ * (2 ^ m * K * ∫⁻ s in Icc 0 t,
          F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y))) := by ring
    _ ≤ 5 * (2 ^ m * K * ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
          F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y))) :=
        mul_le_mul' h6 (mul_le_mul_right (lintegral_mono_set (Icc_subset_Icc_right ht.2)) _)
    _ = _ := by
        push_cast
        ring

variable [Fintype ι] (k : ι)

/-- **The derivatives of the paths** of a path of forms. -/
theorem enorm_iteratedFDeriv_paths_le (r : ℝ) {t : ℝ}
    (ht : t ∈ Icc Real.pi (4 * Real.pi + S.width)) (y : Plane) :
    ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.paths k (A z.1) z.2) (r, (t, y))‖ₑ ≤
      (5 * 2 ^ m * K : ℝ≥0) * ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
        F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y)) := by
  have hA' : F.forms.IsSmoothFamily univ A := fun k => (hA k).mono fun z hz => hz.2
  have hπ : 2 * Real.pi ∈ Icc Real.pi (4 * Real.pi + S.width) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, S.width_pos]⟩
  have h1 (j : ι) {t : ℝ} (ht : t ∈ Icc Real.pi (4 * Real.pi + S.width)) :=
    (S.enorm_iteratedFDeriv_path_le j hK hA r ht y).trans (mul_le_mul_right
      (Finset.single_le_sum (f := fun j => ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
        F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y)))
          (fun _ _ => zero_le) (Finset.mem_univ j)) _)
  have hz (z : ℝ × (ℝ × Plane)) :
      scale 0 z + (0, (2 * Real.pi, 0)) = (z.1, (2 * Real.pi, z.2.2)) := by
    refine Prod.ext (add_zero _) (Prod.ext ?_ (add_zero _))
    exact (congrArg (· + 2 * Real.pi) (zero_smul ℝ z.2.1)).trans (zero_add _)
  have h2 (j : ι) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => S.path j (A z.1) z.2 :=
    S.contDiff_path j hA'
  have h3 (j : ι) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) =>
      S.path j (A z.1) (2 * Real.pi, z.2.2) :=
    (h2 j).comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))
  have h4 (j : ι) := enorm_iteratedFDeriv_comp_affine_le (h2 j) (norm_scale_le ⟨le_rfl,
    zero_le_one⟩) (0, (2 * Real.pi, 0)) m (r, (t, y))
  simp only [hz] at h4
  have h5 (j : ι) : ContDiff ℝ m fun z : ℝ × (ℝ × Plane) => S.path j (A z.1) (2 * Real.pi, z.2.2) :=
    (h3 j).of_le (mod_cast le_top)
  have h6 : ContDiff ℝ m fun z : ℝ × (ℝ × Plane) => S.path k (A z.1) z.2 :=
    (h2 k).of_le (mod_cast le_top)
  refine enorm_iteratedFDeriv_prodMk_le contDiff_const (h6.prodMk (contDiff_pi.2 h5)) ?_
    (enorm_iteratedFDeriv_prodMk_le h6 (contDiff_pi.2 h5) (h1 k ht)
      (enorm_iteratedFDeriv_pi_le h5 fun j => (h4 j).trans (h1 j hπ)))
  rw [iteratedFDeriv_fun_zero]
  exact (ENNReal.coe_eq_zero.2 nnnorm_zero).trans_le zero_le

/-- The derivatives of the paths of a path of forms, with the parameter of the loops. -/
theorem enorm_iteratedFDeriv_add_paths_le (hm : 1 ≤ m) (r : ℝ) {t : ℝ}
    (ht : t ∈ Icc Real.pi (4 * Real.pi + S.width)) (y : Plane) :
    ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) =>
      ((z.2.2, 0) : LoopPaths ι) + S.paths k (A z.1) z.2) (r, (t, y))‖ₑ ≤
        1 + (5 * 2 ^ m * K : ℝ≥0) * ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
          F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (r, S.loop j (s, y)) := by
  let L : ℝ × (ℝ × Plane) →L[ℝ] LoopPaths ι := .inl ℝ Plane (PathSpace × (ι → PathSpace)) ∘L
    .snd ℝ ℝ Plane ∘L .snd ℝ ℝ (ℝ × Plane)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact max_le ((norm_snd_le z.2).trans (norm_snd_le z)) (norm_zero.trans_le (norm_nonneg z))
  have hA' : F.forms.IsSmoothFamily univ A := fun k => (hA k).mono fun z hz => hz.2
  exact (enorm_iteratedFDeriv_add_le (f := L) L.contDiff ((S.contDiff_paths k hA').of_le
    (mod_cast le_top)) _).trans (add_le_add (enorm_le_coe.2 ((norm_iteratedFDeriv_clm_le L hm
      _).trans hL)) (S.enorm_iteratedFDeriv_paths_le hK hA k r ht y))

variable {r t : ℝ} (ht : t ∈ Icc Real.pi (4 * Real.pi + S.width)) {y : Plane} {R : ℝ≥0} (hR : 1 ≤ R)
  (h : ∀ i, 1 ≤ i → i ≤ m → ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
    F.forms.cylinder.orderSize i (fun q => A q.1 q.2) (r, S.loop j (s, y)) ≤ R ^ i)
include ht hR h

private theorem enorm_iteratedFDeriv_add_paths_le_pow {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ m) :
    ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) =>
      ((z.2.2, 0) : LoopPaths ι) + S.paths k (A z.1) z.2) (r, (t, y))‖ₑ ≤
        ((1 + 5 * 2 ^ m * K) * R : ℝ≥0) ^ i := by
  refine (S.enorm_iteratedFDeriv_add_paths_le (fun l hl => hK l (hl.trans hi')) hA k hi r ht
    y).trans ((add_le_add (one_le_pow₀ (n := i) (ENNReal.one_le_coe_iff.2 hR))
      (mul_le_mul_right (h i hi hi') _)).trans ?_)
  norm_cast
  rw [mul_pow, ← one_add_mul]
  refine mul_le_mul_left (le_trans ?_ (le_self_pow₀ le_self_add (Nat.one_le_iff_ne_zero.1 hi))) _
  gcongr
  exact one_le_two

variable {k} [DecidableEq ι] {f : (ι → ℍ[ℝ]) → ℝ} {C : ℝ≥0}

/-- **The derivatives of the gradient along a path of connections.** -/
theorem enorm_iteratedFDeriv_field_le (hC : IsDerivBound m (S.fieldMap f k) C) {i : ℕ}
    (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => S.field f k (A z.1) z.2) (r, (t, y))‖ₑ ≤
      (m.factorial * C * (1 + 5 * 2 ^ m * K) ^ m : ℝ≥0) * R ^ i := by
  have hA' : F.forms.IsSmoothFamily univ A := fun k => (hA k).mono fun z hz => hz.2
  refine ((hC.of_le hi).enorm_iteratedFDeriv_comp_le (((contDiff_snd.comp contDiff_snd).prodMk
    contDiff_const).add ((S.contDiff_paths k hA').of_le (mod_cast le_top)))
      fun l hl hl' => S.enorm_iteratedFDeriv_add_paths_le_pow hK hA k ht hR h hl
        (hl'.trans hi)).trans ?_
  have h1 : (1 : ℝ≥0) ≤ 1 + 5 * 2 ^ m * K := le_self_add
  rw [ENNReal.coe_mul _ R, mul_pow, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  generalize 1 + 5 * 2 ^ m * K = Q at h1 ⊢
  norm_cast
  gcongr

/-- **The derivatives of the derivative of the gradient along a path of connections.** -/
theorem enorm_iteratedFDeriv_fieldDeriv_le (hC : IsDerivBound (m + 1) (S.fieldMap f k) C)
    {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.cylinder.IsSmooth fun q : ℝ × N => a q.1 q.2) {B : ℝ≥0}
    (h' : ∀ i ≤ m, ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
      F.forms.cylinder.orderSize i (fun q => a q.1 q.2) (r, S.loop j (s, y)) ≤ B * R ^ i) {i : ℕ}
    (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => S.fieldDeriv f k (A z.1) (a z.1) z.2)
      (r, (t, y))‖ₑ ≤
        (2 ^ m * (m.factorial * C * (1 + 5 * 2 ^ m * K) ^ (m + 1)) * B : ℝ≥0) * R ^ i := by
  have hA' : F.forms.IsSmoothFamily univ A := fun k => (hA k).mono fun z hz => hz.2
  have ha' : F.forms.IsSmoothFamily univ a := fun k => (ha k).mono fun z hz => hz.2
  have hP (l : ℕ) : ContDiff ℝ l fun z : ℝ × (ℝ × Plane) =>
      ((z.2.2, 0) : LoopPaths ι) + S.paths k (A z.1) z.2 :=
    ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const).add
      ((S.contDiff_paths k hA').of_le (mod_cast le_top))
  have h1 : ContDiff ℝ i fun z : ℝ × (ℝ × Plane) => fderiv ℝ (S.fieldMap f k)
      (((z.2.2, 0) : LoopPaths ι) + S.paths k (A z.1) z.2) :=
    (hC.fderiv.of_le hi).contDiff.comp (hP i)
  have h2 : ContDiff ℝ i fun z : ℝ × (ℝ × Plane) => S.paths k (a z.1) z.2 :=
    (S.contDiff_paths k ha').of_le (mod_cast le_top)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal
    (norm_iteratedFDeriv_clm_apply h1 h2 (r, (t, y)) le_rfl)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  have h3 : (1 : ℝ≥0) ≤ 1 + 5 * 2 ^ m * K := le_self_add
  refine (Finset.sum_le_sum (g := fun l => (((i.choose l : ℝ≥0) * (m.factorial * C *
    (1 + 5 * 2 ^ m * K) ^ (m + 1) * B * R ^ i) : ℝ≥0) : ℝ≥0∞)) fun l hl => ?_).trans ?_
  · have hl' : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have h4 := (hC.fderiv.of_le (hl'.trans hi)).enorm_iteratedFDeriv_comp_le (hP l)
      fun j hj hj' => S.enorm_iteratedFDeriv_add_paths_le_pow hK hA k ht hR h hj
        (hj'.trans (hl'.trans hi))
    have h5 := (S.enorm_iteratedFDeriv_paths_le (m := i - l) (fun j hj => hK j (by omega)) ha k r
      ht y).trans (mul_le_mul_right (h' (i - l) (by omega)) _)
    have h6 : 5 * 2 ^ (i - l) * K ≤ 1 + 5 * 2 ^ m * K := by
      refine le_trans ?_ le_add_self
      gcongr
      exacts [one_le_two, by omega]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
      ofReal_norm, ENNReal.ofReal_natCast, mul_assoc, ENNReal.coe_mul, ENNReal.coe_natCast]
    refine mul_le_mul_right ((mul_le_mul' h4 (h5.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 h6)
      _))).trans ?_) _
    generalize 1 + 5 * 2 ^ m * K = Q at h3 ⊢
    norm_cast
    calc l.factorial * C * (Q * R) ^ l * (Q * (B * R ^ (i - l)))
        = l.factorial * C * Q ^ (l + 1) * B * (R ^ l * R ^ (i - l)) := by ring
      _ ≤ m.factorial * C * Q ^ (m + 1) * B * R ^ i := by
        rw [← pow_add, Nat.add_sub_cancel' hl']
        gcongr
        exacts [hl'.trans hi, hl'.trans hi]
  · rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Nat.cast_pow, Nat.cast_ofNat]
    refine (ENNReal.coe_le_coe.2 (mul_le_mul_left (pow_le_pow_right₀ one_le_two hi)
      _)).trans_eq ?_
    push_cast
    ring

end LoopSystem

end FurtherProofs.InstantonKnot
