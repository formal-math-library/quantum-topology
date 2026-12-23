/-
Moving an inserted birth into a small ball, in any dimension.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FlatCoord
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling

/-!
# Moving a birth into a small ball, in dimension `n + 1`

In the coordinates in which the regular function of the birth model is linear, contracting an
inserted birth towards a nearby point gives a path of Morse functions, so the birth can be put
into any neighbourhood of that point.

## Main results

* `HandleCalculus.IsBirth.exists_shrink`: the birth moved into a neighbourhood of a nearby point.
-/

noncomputable section

open Set Filter Function Metric Real Canon
open HandleCalculus.BirthModel
open Canon.BirthModel (strictMono_cubic)
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

variable {n : ℕ} {s : Fin n → ℝ} {k : ℝ} {q y : Space n}

/-- The dilation by `k⁻¹` about the point with coordinates `q`, in the coordinates `flatCoord`. -/
def dilate (s : Fin n → ℝ) (q : Space n) (k : ℝ) (y : Space n) : Space n :=
  (flatCoord s).symm (k⁻¹ • (flatCoord s y - (1 - k) • q))

/-- The contraction by `k` about the point with coordinates `q`, in the coordinates
`flatCoord`. -/
def contract (s : Fin n → ℝ) (q : Space n) (k : ℝ) (y : Space n) : Space n :=
  (flatCoord s).symm (k • flatCoord s y + (1 - k) • q)

/-- Dilation and contraction by one factor, as a homeomorphism. -/
def dilation (s : Fin n → ℝ) (q : Space n) (hk : k ≠ 0) : Space n ≃ₜ Space n where
  toFun := dilate s q k
  invFun := contract s q k
  left_inv y := by simp [dilate, contract, smul_smul, hk]
  right_inv y := by simp [dilate, contract, smul_smul, hk]
  continuous_toFun := by unfold dilate; fun_prop
  continuous_invFun := by unfold contract; fun_prop

theorem dilate_one (s : Fin n → ℝ) (q y : Space n) : dilate s q 1 y = y := by simp [dilate]

/-- A dilation changes the function without critical points by an affine map. -/
theorem flat_dilate (s : Fin n → ℝ) (q : Space n) (k : ℝ) (y : Space n) :
    flat s (dilate s q k y) = k⁻¹ * (flat s y - (1 - k) * q 0) := by
  rw [← flatCoord_apply_zero (s := s), dilate, Homeomorph.apply_symm_apply]
  simp [flatCoord_apply_zero]

/-- A convex set in the coordinates `flatCoord` between the balls of radius `46` and `128`. -/
def shrinkBox : Set (Space n) := {η | |η 0| ≤ 35000 ∧ transSq η ≤ 2116}

theorem flatCoord_mem_shrinkBox (hs : ∀ i, s i ^ 2 = 1) (hy : ‖y‖ ≤ 46) :
    flatCoord s y ∈ shrinkBox := by
  have hn := norm_sq_eq y
  have hn' : y 0 ^ 2 + transSq y ≤ 2116 := by nlinarith [norm_nonneg y]
  have hQ := transSq_nonneg y
  refine ⟨?_, by rw [transSq_flatCoord]; nlinarith [sq_nonneg (y 0)]⟩
  obtain ⟨hl, hu⟩ := abs_le.1 (show |y 0| ≤ 46 from
    abs_le_of_sq_le_sq (by linarith) (by norm_num))
  have hlo := strictMono_cubic.monotone hl
  have hhi := strictMono_cubic.monotone hu
  norm_num at hlo hhi
  obtain ⟨hql, hqu⟩ := abs_le.1 (abs_transForm_le hs y)
  rw [flatCoord_apply_zero, flat, abs_le]
  constructor <;> nlinarith [sq_nonneg (y 0)]

/-- A point of the unit ball stays in the box when its coordinates are at most doubled. -/
theorem smul_flatCoord_mem_shrinkBox (hs : ∀ i, s i ^ 2 = 1) (hy : ‖y‖ ≤ 1)
    (hk : |k| ≤ 2) : k • flatCoord s y ∈ shrinkBox := by
  have hn := norm_sq_eq y
  have hn' : y 0 ^ 2 + transSq y ≤ 1 := by nlinarith [norm_nonneg y]
  have hQ := transSq_nonneg y
  obtain ⟨hl, hu⟩ := abs_le.1 (show |y 0| ≤ 1 from
    abs_le_of_sq_le_sq (by linarith) zero_le_one)
  have hlo := strictMono_cubic.monotone hl
  have hhi := strictMono_cubic.monotone hu
  norm_num at hlo hhi
  obtain ⟨hql, hqu⟩ := abs_le.1 (abs_transForm_le hs y)
  have hf : |flat s y| ≤ 3 := by
    rw [flat, abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0)]
  have hk2 : k ^ 2 ≤ 4 := by nlinarith [abs_nonneg k, sq_abs k]
  refine ⟨?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, flatCoord_apply_zero]
    rw [abs_mul]
    nlinarith [abs_nonneg k, abs_nonneg (flat s y)]
  · have e : transSq (k • flatCoord s y) = k ^ 2 * transSq y := by
      simp [transSq, mul_pow, Finset.mul_sum]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hk2 hQ, sq_nonneg (y 0)]

theorem norm_le_of_flatCoord_mem_shrinkBox (hs : ∀ i, s i ^ 2 = 1)
    (hy : flatCoord s y ∈ shrinkBox) : ‖y‖ ≤ 128 := by
  obtain ⟨h0, h12⟩ := hy
  rw [transSq_flatCoord] at h12
  rw [flatCoord_apply_zero, flat, abs_le] at h0
  obtain ⟨hql, hqu⟩ := abs_le.1 (abs_transForm_le hs y)
  have hu : |y 0| ≤ 49 := by
    rw [abs_le]
    constructor <;> by_contra! h
    · have := strictMono_cubic h
      norm_num at this
      linarith
    · have := strictMono_cubic h
      norm_num at this
      linarith
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  rw [norm_sq_eq]
  nlinarith [abs_le.1 hu, sq_abs (y 0), abs_nonneg (y 0)]

theorem combo_mem_shrinkBox {η η' : Space n} (h : η ∈ shrinkBox) (h' : η' ∈ shrinkBox)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) : k • η + (1 - k) • η' ∈ shrinkBox := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  rw [abs_le] at a a'
  have hk' : 0 ≤ 1 - k := sub_nonneg.2 hk1
  refine ⟨abs_le.2 ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hle : transSq (k • η + (1 - k) • η') ≤ k * transSq η + (1 - k) * transSq η' := by
      simp only [transSq, Finset.mul_sum, ← Finset.sum_add_distrib, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg hk hk') (sq_nonneg (η i.succ - η' i.succ))]
    nlinarith

/-- The change made by the birth after dilation by `k⁻¹`, for the scale `a`. -/
def bump (s : Fin n → ℝ) (a : ℝ) (q : Space n) (k : ℝ) (y : Space n) : ℝ :=
  a * k * (height s 0 (dilate s q k y) - flat s (dilate s q k y))

/-- The change happens inside the box. -/
theorem flatCoord_mem_of_bump_ne_zero (hs : ∀ i, s i ^ 2 = 1) {a : ℝ}
    (hq : q ∈ shrinkBox) (hk : 0 < k) (hk1 : k ≤ 1) (hb : bump s a q k y ≠ 0) :
    ‖dilate s q k y‖ ≤ 46 ∧ flatCoord s y ∈ shrinkBox := by
  have hn : ‖dilate s q k y‖ ≤ 46 := by
    by_contra! h
    exact hb (by rw [bump, height_zero_eq_flat s (by nlinarith), sub_self, mul_zero])
  have h := combo_mem_shrinkBox (flatCoord_mem_shrinkBox hs hn) hq hk.le hk1
  rw [dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ hk.ne', one_smul,
    sub_add_cancel] at h
  exact ⟨hn, h⟩

end BirthModel

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]

/-- A function which in a chart is the model with a birth, and near the other points a Morse
function, is Morse. -/
theorem isMorseFunction_of_height {f g : M → ℝ} {s : Fin n → ℝ} {a c : ℝ}
    {e : OpenPartialHomeomorph M (Space n)}
    (hs : ∀ i, s i ^ 2 = 1) (ha : a ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hg : IsMorseFunction (𝓡 (n + 1)) g) (hev : ∀ x ∈ e.source, f x = a * height s 0 (e x) + c)
    (hout : ∀ x ∉ e.source, f =ᶠ[𝓝 x] g) : IsMorseFunction (𝓡 (n + 1)) f := by
  refine ⟨hf, fun x hx => ?_⟩
  by_cases hxs : x ∈ e.source
  swap
  · exact (hg.2 x ((isCriticalPoint_iff_of_eventuallyEq (hout x hxs)).1 hx)).congr_of_eventuallyEq
      (hout x hxs)
  have h2 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 f x :=
    hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  rw [isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hxs
    BoundarylessManifold.isInteriorPoint h2]
  have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero he hxs
    BoundarylessManifold.isInteriorPoint h2).1 hx
  refine ⟨h0, ?_⟩
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
    id_eq] at h0 ⊢
  have hd : Differentiable ℝ (height s 0) := (contDiff_height s 0).differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ (height s 0)) :=
    ((contDiff_height s 0).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp)
  have hev' : f ∘ e.symm =ᶠ[𝓝 (e x)] fun z => a * height s 0 z + c :=
    eventually_of_mem (e.open_target.mem_nhds (e.map_source hxs)) fun z hz => by
      simp [hev _ (e.map_target hz), e.right_inv hz]
  have hD : fderiv ℝ (fun z => a * height s 0 z + c) =
      fun z => a • fderiv ℝ (height s 0) z := funext fun z => by
    rw [fderiv_add_const, fderiv_const_mul (hd z)]
  rw [hev'.fderiv_eq, hD] at h0
  obtain ⟨u, hu, hxu⟩ : ∃ u : ℝ, u ^ 2 = 1 ∧ e x = axisPoint n u := by
    by_contra! hne
    have := fderiv_height_field_pos hs (m := 0) ⟨le_rfl, zero_le_one⟩
      (hne 1 (one_pow 2)) (hne (-1) (by norm_num))
    simp [(smul_eq_zero.1 h0).resolve_left ha] at this
  intro v hv
  rw [hev'.fderiv.fderiv_eq, hD] at hv
  have hv' := hv (WithLp.toLp 2 (Fin.cons (u * v 0) fun i => s i * v i.succ))
  rw [fderiv_fun_const_smul (hd2 _), hxu] at hv'
  simp only [FunLike.coe_smul, Pi.smul_apply, (fderiv_height_point s 0 hu).2, smul_eq_mul,
    mul_eq_zero, ha, false_or] at hv'
  have hsum : v 0 ^ 2 + transSq v = 0 := by
    simp only [Fin.cons_zero, Fin.cons_succ] at hv'
    have e1 : ∑ i : Fin n, 2 * s i * (v i.succ * (s i * v i.succ)) = 2 * transSq v := by
      rw [transSq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linear_combination 2 * v i.succ ^ 2 * hs i
    rw [e1] at hv'
    linear_combination hv' / 2 - v 0 ^ 2 * hu
  have h1 : ‖v‖ ^ 2 = 0 := by rw [norm_sq_eq, hsum]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

variable [T2Space M]

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- The family contracting an inserted birth is smooth. -/
theorem contMDiff_shrinkFamily {G : M → ℝ} {s : Fin n → ℝ} {a : ℝ} {q : Space n} {k : ℝ → ℝ}
    {ψ : OpenPartialHomeomorph M (Space n)} (hs : ∀ i, s i ^ 2 = 1)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hG : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G) (hq : q ∈ shrinkBox) (hk : ContDiff ℝ ∞ k)
    (hk0 : ∀ t, 0 < k t) (hk1 : ∀ t, k t ≤ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M =>
        G z.2 + ψ.source.indicator (fun x => bump s a q (k z.1) (ψ x)) z.2) ∧
      ∀ t, ∀ x ∉ ψ.source, ∀ᶠ x' in 𝓝 x,
        ψ.source.indicator (fun x => bump s a q (k t) (ψ x)) x' = 0 := by
  set K : Set M := ψ.symm '' closedBall 0 128
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (ψ.continuousOn_symm.mono hball)).isClosed
  have hzero : ∀ t, ∀ x ∉ K, ψ.source.indicator (fun x => bump s a q (k t) (ψ x)) x = 0 :=
    fun t x hx => indicator_apply_eq_zero.2 fun hxs => by
    by_contra hb
    exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (norm_le_of_flatCoord_mem_shrinkBox hs
      (flatCoord_mem_of_bump_ne_zero hs hq (hk0 t) (hk1 t) hb).2), ψ.left_inv hxs⟩
  have hKs : K ⊆ ψ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact ψ.map_target (hball hz)
  refine ⟨(hG.comp contMDiff_snd).add fun z => ?_, fun t x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hx (hKs h)) (hzero t)⟩
  by_cases hz : z.2 ∈ ψ.source
  · have hb : ContDiff ℝ ∞ fun w : ℝ × Space n => bump s a q (k w.1) w.2 := by
      have h1 := contDiff_flatCoord s
      have h2 := contDiff_flatCoord_symm s
      have h3 := contDiff_height s 0
      have h4 := contDiff_flat s
      have hinv : ContDiff ℝ ∞ fun w : ℝ × Space n => (k w.1)⁻¹ :=
        (hk.comp contDiff_fst).inv fun w => (hk0 w.1).ne'
      have hd : ContDiff ℝ ∞ fun w : ℝ × Space n => dilate s q (k w.1) w.2 :=
        h2.comp (hinv.smul ((h1.comp contDiff_snd).sub
          ((contDiff_const.sub (hk.comp contDiff_fst)).smul contDiff_const)))
      exact (contDiff_const.mul (hk.comp contDiff_fst)).mul ((h3.comp hd).sub (h4.comp hd))
    refine ((hb.contMDiff.contMDiffAt.comp z
      (contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas hψ hz).comp z
        contMDiffAt_snd))).congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_snd.eventually (ψ.open_source.mem_nhds hz)] with w hw
    rw [indicator_of_mem hw]
    rfl
  · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds fun h => hz (hKs h))]
      with w hw using hzero _ _ hw

end Manifold

/-- An inserted birth can be moved along Morse functions which are the old one off a compact set
into any neighbourhood of any point of its chart over the unit ball, and centred there; its level
is then the old value at that point. -/
theorem IsBirth.exists_shrink_family {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
    {G G' : M → ℝ} {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (Space n)}
    (h : IsBirth G G' j a c ψ) (hG : IsMorseFunction (𝓡 (n + 1)) G) {p : M} (hp : p ∈ ψ.source)
    (hp1 : ‖ψ p‖ < 1) {N : Set M} (hN : N ∈ 𝓝 p) : ∃ ψ' a' G'',
      IsBirth G G'' j a' (G p) ψ' ∧ ψ'.source ⊆ N ∧ ψ'.symm 0 = p ∧ (0 : Space n) ∈ ψ'.target ∧
      ∃ (H : ℝ → M → ℝ) (K : Set M),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry H) ∧
        (∀ t, IsMorseFunction (𝓡 (n + 1)) (H t)) ∧ IsCompact K ∧ (∀ t, ∀ x ∉ K, H t x = G x) ∧
        H 0 = G' ∧ H 1 = G'' := by
  set S := flatCoord (n := n) (morseSign j) with hS
  set q₀ := S (ψ p) with hq₀
  set W := ψ.target ∩ ψ.symm ⁻¹' interior N
  have hW : W ∈ 𝓝 (ψ p) := by
    refine (ψ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨ψ.map_source hp, ?_⟩
    rw [mem_preimage, ψ.left_inv hp]
    exact mem_interior_iff_mem_nhds.2 hN
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Space n) 128,
      S.symm (k • S z + q₀) ∈ W :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => S.symm (k • S z + q₀) ∈ W) fun z _ => by
      have hc : Continuous fun w : ℝ × Space n => S.symm (w.1 • S w.2 + q₀) := by
        fun_prop
      refine (hc.tendsto (0, z)).eventually
        (?_ : W ∈ 𝓝 (S.symm ((0 : ℝ) • S z + q₀)))
      simpa [q₀] using hW
  obtain ⟨k₁, ⟨hk₁W', hk₁h⟩, hk₁⟩ :=
    (((hev.and (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hk₁l : k₁ ≤ 1 := by linarith
  set q := (1 - k₁)⁻¹ • q₀
  have hq : q ∈ shrinkBox := smul_flatCoord_mem_shrinkBox (morseSign_sq j)
    hp1.le (by
      rw [abs_inv, abs_of_pos (by linarith : 0 < 1 - k₁),
        inv_le_comm₀ (by linarith) two_pos]
      linarith)
  have hcontract : ∀ z, contract (morseSign j) q k₁ z = S.symm (k₁ • S z + q₀) := fun z => by
    rw [contract, smul_smul, mul_inv_cancel₀ (by linarith : (1 - k₁) ≠ 0), one_smul]
  have hk₁W : ∀ z ∈ closedBall (0 : Space n) 128, contract (morseSign j) q k₁ z ∈ W := fun z hz =>
    (hcontract z).symm ▸ hk₁W' z hz
  have hq0 : (1 - k₁) * q 0 = flat (morseSign j) (ψ p) := by
    rw [← flatCoord_apply_zero (s := morseSign j) (ψ p), ← hS, ← hq₀]
    simp [q, (by linarith : 1 - k₁ ≠ 0)]
  set k : ℝ → ℝ := fun t => 1 - smoothTransition t * (1 - k₁)
  have hk0 : ∀ t, 0 < k t := fun t => by
    have : 0 < k₁ := hk₁
    simp only [k]
    nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
  have hk1 : ∀ t, k t ≤ 1 := fun t => by
    simp only [k]
    nlinarith [smoothTransition.nonneg t]
  set F : ℝ → M → ℝ :=
    fun t x => G x + ψ.source.indicator (fun x => bump (morseSign j) a q (k t) (ψ x)) x
  obtain ⟨hF, hout⟩ := contMDiff_shrinkFamily (morseSign_sq j) h.mem_atlas h.closedBall_subset
    hG.1 hq (show ContDiff ℝ ∞ k from
      contDiff_const.sub (smoothTransition.contDiff.mul contDiff_const)) hk0 hk1 (a := a)
  have heq : ∀ t, ∀ x ∈ ψ.source, F t x =
      a * k t * height (morseSign j) 0 (dilate (morseSign j) q (k t) (ψ x)) +
        (c + a * (1 - k t) * q 0) := fun t x hx => by
    simp only [F, indicator_of_mem hx, bump, flat_dilate, h.eq_flat x hx]
    field_simp [(hk0 t).ne']
    ring
  have hatlas : ∀ {e : OpenPartialHomeomorph M (Space n)} {r : ℝ} (hr : r ≠ 0),
      e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M →
      e.transHomeomorph (dilation (morseSign j) q hr) ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    fun {e r} hr he => transHomeomorph_mem_maximalAtlas_of_contDiff he _
      ((contDiff_flatCoord_symm (morseSign j)).comp
        (((contDiff_flatCoord (morseSign j)).sub contDiff_const).const_smul r⁻¹))
      ((contDiff_flatCoord_symm (morseSign j)).comp
        (((contDiff_flatCoord (morseSign j)).const_smul r).add contDiff_const))
  have hm : ∀ t, IsMorseFunction (𝓡 (n + 1)) (F t) := fun t =>
    isMorseFunction_of_height (morseSign_sq j) (mul_pos h.scale_pos (hk0 t)).ne'
      (hatlas (hk0 t).ne' h.mem_atlas) (hF.comp (contMDiff_const.prodMk contMDiff_id)) hG
      (fun x hx => heq t x hx) fun x hx => (hout t x hx).mono fun x' hx' => by simp [F, hx']
  have hF0 : F 0 = G' := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [k, smoothTransition.zero, dilate_one]
    · simp [F, hx, h.eq_outside x hx]
  have hkone : k 1 = k₁ := by simp [k, smoothTransition.one]
  set ψ' := (ψ.restr (interior N)).transHomeomorph
    (dilation (morseSign j) q (k := k₁) (ne_of_gt hk₁))
  have hsrc : ψ'.source = ψ.source ∩ interior N := ψ.restr_source' _ isOpen_interior
  have hc : G p = c + a * (1 - k₁) * q 0 := by
    rw [h.eq_flat p hp, mul_assoc, hq0]
    ring
  rw [hc]
  refine ⟨ψ', a * k₁, F 1,
    ⟨h.le, mul_pos h.scale_pos hk₁,
      hatlas _ (restr_mem_maximalAtlas _ h.mem_atlas isOpen_interior), fun z hz => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    hsrc.subset.trans (inter_subset_right.trans interior_subset), ?_, ?_,
    F, ψ.symm '' closedBall 0 128, hF, hm, (isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono h.closedBall_subset), fun t x hx => ?_, hF0, rfl⟩
  · change contract (morseSign j) q k₁ z ∈ (ψ.restr (interior N)).target
    simpa [W] using hk₁W z hz
  · rw [hsrc] at hx
    change G x =
      a * k₁ * flat (morseSign j) (dilate (morseSign j) q k₁ (ψ x)) + (c + a * (1 - k₁) * q 0)
    rw [flat_dilate, h.eq_flat x hx.1]
    field_simp [(ne_of_gt hk₁ : k₁ ≠ 0)]
    ring
  · rw [hsrc] at hx
    rw [heq 1 x hx.1, hkone]
    rfl
  · rw [hsrc] at hx
    simp only [F, hkone, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    have h46 := (flatCoord_mem_of_bump_ne_zero (morseSign_sq j) hq hk₁ hk₁l hb).1
    have := hk₁W _ (mem_closedBall_zero_iff.2 (h46.trans (by norm_num)))
    rw [contract, dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hk₁),
      one_smul, sub_add_cancel, Homeomorph.symm_apply_apply] at this
    exact hx ⟨hxs, by simpa [ψ.left_inv hxs] using this.2⟩
  · change ψ.symm (contract (morseSign j) q k₁ 0) = p
    rw [hcontract, hS, flatCoord_zero, smul_zero, zero_add, hq₀, Homeomorph.symm_apply_apply,
      ψ.left_inv hp]
  · change contract (morseSign j) q k₁ 0 ∈ (ψ.restr (interior N)).target
    simpa [W] using hk₁W 0 (mem_closedBall_self (by norm_num))
  · simp only [F, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (norm_le_of_flatCoord_mem_shrinkBox (morseSign_sq j)
      (flatCoord_mem_of_bump_ne_zero (morseSign_sq j) hq (hk0 t) (hk1 t) hb).2), ψ.left_inv hxs⟩

/-- An inserted birth can be moved along Morse functions into any neighbourhood of any point of
its chart over the unit ball, and centred there; its level is then the old value at that point. -/
theorem IsBirth.exists_shrink {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
    {G G' : M → ℝ} {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (Space n)}
    (h : IsBirth G G' j a c ψ) (hG : IsMorseFunction (𝓡 (n + 1)) G) {p : M} (hp : p ∈ ψ.source)
    (hp1 : ‖ψ p‖ < 1) {N : Set M} (hN : N ∈ 𝓝 p) : ∃ ψ' a' G'',
      IsBirth G G'' j a' (G p) ψ' ∧ ψ'.source ⊆ N ∧ ψ'.symm 0 = p ∧ (0 : Space n) ∈ ψ'.target ∧
      IsMorseFunction (𝓡 (n + 1)) G'' ∧ AreMorseHomotopic (n + 1) G' G'' :=
  let ⟨ψ', a', G'', hb, hs, h0, ht, H, _, hH, hm, _, _, h₀, h₁⟩ :=
    h.exists_shrink_family hG hp hp1 hN
  ⟨ψ', a', G'', hb, hs, h0, ht, h₁ ▸ hm 1, H, hH, fun t _ => hm t, h₀, h₁⟩

end HandleCalculus
