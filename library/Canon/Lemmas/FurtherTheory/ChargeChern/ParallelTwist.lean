/-
A twist along a knot is moved to a parallel that misses another knot.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Twist
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# Twists along parallels

In a solid torus about a knot almost every parallel of the knot misses a second knot.  A field
twisted along the knot is homologous to the same field twisted along such a parallel, with a thin
solid torus about the parallel.

## Main results

* `FurtherTheory.ChargeChern.exists_parallel_off`: a parallel off a knot.
* `FurtherTheory.ChargeChern.exists_twist_parallel`: the twist along the parallel.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

open Manifold3.IsChargeStructure Manifold3.ZeroSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l K : Knot.Link (𝓡 3) M 1}

/-- The points of a solid torus on a given knot are at most one-dimensional. -/
theorem dimH_preimage_core_le (V : Knot.Tube l) (K : Knot.Link (𝓡 3) M 1) :
    dimH {p : ℝ × ℂ | ∃ s, V 0 p = K 0 s} ≤ 1 := by
  by_contra! hlt
  obtain ⟨p, ⟨s₀, hs₀⟩, hp⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hlt
  obtain ⟨Φ, hpΦ, hΦ⟩ := V.isLocalDiffeomorphAt_self 0 p
  have hK : Continuous (K 0) := (K.contMDiff' 0).continuous
  have hmem : K 0 s₀ ∈ Φ.target := by
    rw [← hs₀, hΦ hpΦ]
    exact Φ.map_source hpΦ
  obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 (Φ.open_target.preimage hK) s₀ hmem
  set δ := min δ' 1 with hδdef
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  set C : Set M := K 0 '' Icc (s₀ + δ) (s₀ + 2 * Real.pi - δ)
  have hC : IsClosed C := (isCompact_Icc.image hK).isClosed
  have hpC : V 0 p ∉ C := by
    rintro ⟨s, hs, e⟩
    obtain ⟨-, k, hk⟩ := K.injective' 0 0 s s₀ (e.trans hs₀)
    have h1 : (0 : ℝ) < k := by nlinarith [hs.1, Real.two_pi_pos]
    have h2 : (k : ℝ) < 1 := by nlinarith [hs.2, Real.two_pi_pos]
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  set W : Set (ℝ × ℂ) := Φ.source ∩ V 0 ⁻¹' Cᶜ
  have hW : W ∈ 𝓝 p :=
    inter_mem (Φ.open_source.mem_nhds hpΦ)
      ((hC.isOpen_compl.preimage (V.continuous 0)).mem_nhds hpC)
  refine (not_le.2 (hp _ (inter_mem_nhdsWithin _ hW))) ?_
  have hJ : Ioo (s₀ - δ) (s₀ + δ) ⊆ K 0 ⁻¹' Φ.target := fun s hs => hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left δ' 1])
  have himg : {p : ℝ × ℂ | ∃ s, V 0 p = K 0 s} ∩ W ⊆
      (fun s => Φ.symm (K 0 s)) '' Ioo (s₀ - δ) (s₀ + δ) := by
    rintro q ⟨⟨s, hs⟩, hqΦ, hqC⟩
    set s' := toIcoMod Real.two_pi_pos (s₀ - δ) s
    have hper : K 0 s' = K 0 s := by
      have hf : Function.Periodic (K 0) (2 * Real.pi) := K.periodic' 0
      simp only [s', toIcoMod]
      exact hf.sub_zsmul_eq _
    have hI := toIcoMod_mem_Ico Real.two_pi_pos (s₀ - δ) s
    refine ⟨s', ⟨lt_of_le_of_ne hI.1 fun e => hqC ⟨s₀ + 2 * Real.pi - δ, ⟨by linarith, le_rfl⟩,
      ?_⟩, ?_⟩, ?_⟩
    · rw [hs, ← hper, show s₀ + 2 * Real.pi - δ = s₀ - δ + 2 * Real.pi by ring, K.periodic' 0, e]
    · by_contra hge
      exact hqC ⟨s', ⟨not_lt.1 hge, by linarith [hI.2]⟩, hper.trans hs.symm⟩
    · dsimp only
      rw [hper, ← hs, hΦ hqΦ]
      exact Φ.left_inv hqΦ
  have hsm : ContDiffOn ℝ 1 (fun s => Φ.symm (K 0 s)) (Ioo (s₀ - δ) (s₀ + δ)) :=
    contMDiffOn_iff_contDiffOn.1 ((Φ.symm.contMDiffOn_toFun.comp
      ((K.contMDiff' 0).contMDiffOn) hJ).of_le (by simp))
  exact ((dimH_mono himg).trans (hsm.dimH_image_le (convex_Ioo _ _) subset_rfl)).trans
    ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)

/-- **A parallel off a knot.**  Some parallel near the core misses a given knot, with all the
parallels near it. -/
theorem exists_parallel_off (V : Knot.Tube l) (K : Knot.Link (𝓡 3) M 1) :
    ∃ (z : ℂ) (S : ℝ), ‖z‖ < 1 / 4 ∧ 1 ≤ S ∧
      ∀ (t : ℝ) (w : ℂ) (s : ℝ), V 0 (t, z + Knot.radialShrink S w) ≠ K 0 s := by
  set A : Set (ℝ × ℂ) := {p | ∃ s, V 0 p = K 0 s}
  have hd : Dense (Prod.snd '' A)ᶜ := dense_compl_of_dimH_lt_finrank <| by
    refine ((LipschitzWith.prod_snd.dimH_image_le A).trans (dimH_preimage_core_le V K)).trans_lt ?_
    rw [Complex.finrank_real_complex]
    norm_num
  obtain ⟨z, hzA, hz⟩ := hd.exists_dist_lt (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [dist_zero_left] at hz
  have hK : Continuous (K 0) := (K.contMDiff' 0).continuous
  have hrange : range (K 0) = K 0 '' Icc 0 (0 + 2 * Real.pi) :=
    (Function.Periodic.image_Icc (f := K 0) (K.periodic' 0) Real.two_pi_pos 0).symm
  have hA : IsClosed A := by
    have e : A = V 0 ⁻¹' range (K 0) := by
      ext p
      simp [A, eq_comm]
    rw [e, hrange]
    exact (isCompact_Icc.image hK).isClosed.preimage (V.continuous 0)
  obtain ⟨ε, hε, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_singleton (x := z))).exists_thickening_subset_open hA.isOpen_compl
      (fun p hp hpA => hzA ⟨p, hpA, hp.2⟩)
  refine ⟨z, max 1 (2 / ε ^ 2), hz, le_max_left _ _, fun t w s e => ?_⟩
  set S := max 1 (2 / ε ^ 2)
  set t' := toIcoMod Real.two_pi_pos 0 t
  have ht : V 0 (t', z + Knot.radialShrink S w) = V 0 (t, z + Knot.radialShrink S w) := by
    have hper : Function.Periodic (fun t => V 0 (t, z + Knot.radialShrink S w)) (2 * Real.pi) :=
      fun t => V.periodic 0 t _
    simp only [t', toIcoMod]
    exact hper.sub_zsmul_eq _
  have hI := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  refine hsub (Metric.mem_thickening_iff.2 ⟨(t', z), ⟨⟨hI.1, by simpa using hI.2.le⟩, rfl⟩, ?_⟩)
    ⟨s, ht.trans e⟩
  have hS0 : 0 ≤ S := zero_le_one.trans (le_max_left _ _)
  have h1 := Knot.mul_normSq_radialShrink_lt hS0 w
  have h2 : 2 ≤ S * ε ^ 2 := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  refine ⟨hε, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  rw [Complex.normSq_eq_norm_sq] at h1
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left (a := S) ?_ hS0)
  linarith

/-- The coordinates of a twist do not vanish. -/
private theorem twistCoords_ne_zero (q : ℂ) : twistCoords q ≠ 0 := by
  intro h
  rw [twistCoords_eq] at h
  have hc := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Complex.ofReal_eq_zero,
    div_eq_zero_iff] at hc hs
  rcases hs with (hs | hs) | hs
  · simpa [hc, hs] using Real.sin_sq_add_cos_sq (Real.pi * ‖q‖)
  · simp [hs] at hc
  · simp [hs] at hc

/-- On the unit circle the coordinates of a twist are those of the field against the core. -/
private theorem twistCoords_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) : twistCoords q = (-1, 0) := by
  rw [twistCoords_eq, hq]
  simp

/-- The differential of a radial shrinking on a radial vector. -/
private theorem fderiv_radialShrink_self {S : ℝ} (hS : 0 ≤ S) (x : ℂ) :
    fderiv ℝ (Knot.radialShrink S) x x =
      ((1 + S * ‖x‖ ^ 2) * Real.sqrt (1 + S * ‖x‖ ^ 2))⁻¹ • x := by
  have hA : 0 < 1 + S * ‖x‖ ^ 2 := by positivity
  have hfun : (fun s : ℝ => Knot.radialShrink S (s • x)) =
      fun s : ℝ => ((Real.sqrt (1 + S * ‖x‖ ^ 2 * s ^ 2))⁻¹ * s) • x := by
    funext s
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, smul_smul]
    ring_nf
  have hd : HasDerivAt (fun s : ℝ => Knot.radialShrink S (s • x))
      (fderiv ℝ (Knot.radialShrink S) x x) 1 := by
    have h : HasFDerivAt (Knot.radialShrink S) (fderiv ℝ (Knot.radialShrink S) x)
        ((1 : ℝ) • x) := by
      rw [one_smul]
      exact (((Knot.contDiff_radialShrink (g := fun _ : ℂ => S) contDiff_const contDiff_id
        fun _ => hS).differentiable (by simp)) x).hasFDerivAt
    have h' := h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simp only [one_smul, id_eq] at h'
    exact h'
  rw [hfun] at hd
  refine hd.unique (HasDerivAt.smul_const ?_ x)
  have h1 : HasDerivAt (fun s : ℝ => 1 + S * ‖x‖ ^ 2 * s ^ 2) (2 * (S * ‖x‖ ^ 2)) 1 := by
    have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (S * ‖x‖ ^ 2)).const_add 1
    exact h.congr_deriv (by norm_num; ring)
  have hsq : Real.sqrt (1 + S * ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have h2 := ((h1.sqrt (by simpa using hA.ne')).inv (by simpa using hsq)).mul
    (hasDerivAt_id (1 : ℝ))
  convert h2 using 1
  · rfl
  · simp only [one_pow, mul_one, id_eq]
    rw [Real.sq_sqrt hA.le]
    simp only [Pi.inv_apply, one_pow, mul_one]
    field_simp
    ring_nf

/-- The preimage under the shrinking by `a` of a point, cut off at the unit circle. -/
private def grown (a : ℝ) (y : ℂ) : ℂ :=
  CircleLog.retract ((Real.sqrt (max (1 - a * ‖y‖ ^ 2) (1 + a)⁻¹))⁻¹ • y)

/-- The coordinates of the twist along a parallel. -/
private def shiftedCoords (a : ℝ) (y : ℂ) : ℝ × ℂ :=
  ((twistCoords (grown a y)).1,
    ((1 + a * ‖grown a y‖ ^ 2) * Real.sqrt (1 + a * ‖grown a y‖ ^ 2))⁻¹ •
      (twistCoords (grown a y)).2)

omit [T2Space M] in
private theorem grown_of_le {a : ℝ} (ha : 0 ≤ a) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    grown a (Knot.radialShrink a x) = x := by
  have hA : 0 < 1 + a * ‖x‖ ^ 2 := by positivity
  have hn : ‖Knot.radialShrink a x‖ ^ 2 = ‖x‖ ^ 2 / (1 + a * ‖x‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Knot.normSq_radialShrink ha, Complex.normSq_eq_norm_sq]
  have he : 1 - a * ‖Knot.radialShrink a x‖ ^ 2 = (1 + a * ‖x‖ ^ 2)⁻¹ := by
    rw [hn]
    field_simp
    ring
  have hle : (1 + a)⁻¹ ≤ (1 + a * ‖x‖ ^ 2)⁻¹ := by
    gcongr
    exact mul_le_of_le_one_right ha (pow_le_one₀ (norm_nonneg x) hx)
  rw [grown, he, max_eq_left hle, Real.sqrt_inv, inv_inv, Knot.radialShrink,
    Complex.normSq_eq_norm_sq, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hA).ne', one_smul,
    CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 hx)]

omit [T2Space M] in
private theorem norm_grown_eq_one {a : ℝ} (ha : 0 ≤ a) {y : ℂ} (hy : 1 ≤ (1 + a) * ‖y‖ ^ 2) :
    ‖grown a y‖ = 1 := by
  have hm : max (1 - a * ‖y‖ ^ 2) (1 + a)⁻¹ = (1 + a)⁻¹ := by
    refine max_eq_right ?_
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have h1 : 1 ≤ ‖(Real.sqrt (1 + a)⁻¹)⁻¹ • y‖ := by
    rw [Real.sqrt_inv, inv_inv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← one_le_sq_iff₀ (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    exact hy
  rw [grown, hm, CircleLog.retract, max_eq_right h1, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (by positivity)]

omit [T2Space M] in
private theorem shiftedCoords_of_le {a : ℝ} (ha : 0 ≤ a) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    shiftedCoords a (Knot.radialShrink a x) =
      ((twistCoords x).1, fderiv ℝ (Knot.radialShrink a) x (twistCoords x).2) := by
  rw [shiftedCoords, grown_of_le ha hx]
  refine Prod.ext rfl ?_
  dsimp only
  rw [twistCoords, ← Complex.real_smul, map_smul, fderiv_radialShrink_self ha, smul_comm]

omit [T2Space M] in
private theorem shiftedCoords_ne_zero {a : ℝ} (ha : 0 ≤ a) (y : ℂ) : shiftedCoords a y ≠ 0 := by
  intro h
  refine twistCoords_ne_zero (grown a y) (Prod.ext ?_ ?_)
  · exact (congrArg Prod.fst h :)
  · have h2 := congrArg Prod.snd h
    simp only [shiftedCoords, Prod.snd_zero, smul_eq_zero, inv_eq_zero] at h2
    exact h2.resolve_left (mul_ne_zero (by positivity) (Real.sqrt_pos.2 (by positivity)).ne')

omit [T2Space M] in
private theorem shiftedCoords_of_outer {a : ℝ} (ha : 0 ≤ a) {y : ℂ}
    (hy : 1 ≤ (1 + a) * ‖y‖ ^ 2) : shiftedCoords a y = (-1, 0) := by
  rw [shiftedCoords, twistCoords_of_norm_eq_one (norm_grown_eq_one ha hy)]
  simp

omit [T2Space M] in
private theorem continuous_shiftedCoords {X : Type*} [TopologicalSpace X] {a : X → ℝ} {y : X → ℂ}
    (ha : Continuous a) (hy : Continuous y) (h0 : ∀ x, 0 ≤ a x) :
    Continuous fun x => shiftedCoords (a x) (y x) := by
  have hm : ∀ x, 0 < max (1 - a x * ‖y x‖ ^ 2) (1 + a x)⁻¹ := fun x =>
    lt_max_of_lt_right (inv_pos.2 (by linarith [h0 x]))
  have hq : Continuous fun x => grown (a x) (y x) := by
    refine CircleLog.continuous_retract.comp
      (Continuous.smul (f := fun x => (Real.sqrt (max (1 - a x * ‖y x‖ ^ 2) (1 + a x)⁻¹))⁻¹) ?_ hy)
    refine (Real.continuous_sqrt.comp ((continuous_const.sub (ha.mul (hy.norm.pow 2))).max
      ((continuous_const.add ha).inv₀ fun x => (add_pos_of_pos_of_nonneg one_pos (h0 x)).ne'))).inv₀
        fun x => (Real.sqrt_pos.2 (hm x)).ne'
  have ht : Continuous fun x => twistCoords (grown (a x) (y x)) :=
    (Real.continuous_cos.comp (continuous_const.mul hq.norm)).prodMk
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul hq.norm)))).mul hq)
  have hA : Continuous fun x => 1 + a x * ‖grown (a x) (y x)‖ ^ 2 :=
    continuous_const.add (ha.mul (hq.norm.pow 2))
  exact ht.fst.prodMk (((hA.mul (Real.continuous_sqrt.comp hA)).inv₀ fun x => by
    have h1 : 0 < 1 + a x * ‖grown (a x) (y x)‖ ^ 2 := by
      have := h0 x
      positivity
    exact (mul_pos h1 (Real.sqrt_pos.2 h1)).ne').smul ht.snd)

variable {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **The twist along a parallel.**  A twist along a knot is homologous to the twist of the same
field along a parallel with a thin solid torus. -/
theorem exists_twist_parallel {V : Knot.Tube l} (h : IsTwistOn univ V u v)
    (hv : IsRelativeVectorField (𝓡 3) v) {z : ℂ} (hz : ‖z‖ < 1 / 4) {S : ℝ} (hS : 1 ≤ S)
    {l' : Knot.Link (𝓡 3) M 1} {V' : Knot.Tube l'}
    (hV' : ∀ t w, V' 0 (t, w) = V 0 (t, z + Knot.radialShrink S w)) :
    ∃ v' : ∀ x : M, TangentSpace (𝓡 3) x, IsRelativeVectorField (𝓡 3) v' ∧
      Homologous (𝓡 3) v v' ∧ IsTwistOn univ V' u v' := by
  obtain ⟨hsu, hsv⟩ := coords_twist h
  set τ : ℝ → ℝ := fun s => max 0 (min 1 s) with hτdef
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτ0 : ∀ s, 0 ≤ τ s * S := fun s => mul_nonneg (hτ s).1 (zero_le_one.trans hS)
  set g : ℝ × ℝ × ℂ → ℝ × ℂ := fun q => shiftedCoords (τ q.1 * S) (q.2.2 - τ q.1 • z) with hg
  have hgc : Continuous g :=
    continuous_shiftedCoords (by fun_prop) (by fun_prop) fun q => hτ0 _
  have houter : ∀ s (w : ℂ), ‖w‖ = 1 → 1 ≤ (1 + τ s * S) * ‖w - τ s • z‖ ^ 2 := by
    intro s w hw
    obtain ⟨h0, h1⟩ := hτ s
    have hn : 1 - τ s / 4 ≤ ‖w - τ s • z‖ := by
      have := norm_sub_norm_le w (τ s • z)
      rw [hw, norm_smul, Real.norm_of_nonneg h0] at this
      nlinarith
    calc (1 : ℝ) ≤ (1 + τ s) * (1 - τ s / 4) ^ 2 := by
          nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), pow_nonneg h0 3]
      _ ≤ (1 + τ s * S) * ‖w - τ s • z‖ ^ 2 := by
          gcongr
          · nlinarith
          · nlinarith
  obtain ⟨F, hF, hin, hoff⟩ := V.exists_field_replace 1 hv.1 hgc (fun _ _ _ => rfl)
    fun s p hp => by
      rw [hsv p hp.le, twistCoords_of_norm_eq_one hp]
      exact shiftedCoords_of_outer (hτ0 s) (houter s _ hp)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, F s x ≠ 0 := fun s hs x h0 => by
    by_cases hx : ∀ p, ‖p.2‖ ≤ 1 → V 0 p ≠ x
    · exact hv.2.1 x ((hoff s x hx).symm.trans h0)
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have h1 := (V.coords_eq_zero_iff 0).2 h0
      rw [hin s hs p hp] at h1
      exact shiftedCoords_ne_zero (hτ0 s) _ h1
  have hzero : ∀ x, F 0 x = v x := fun x => by
    by_cases hx : ∀ p, ‖p.2‖ ≤ 1 → V 0 p ≠ x
    · exact hoff 0 x hx
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [← V.mfderiv_coords 0 (u := F 0), ← V.mfderiv_coords 0 (u := v),
        hin 0 ⟨le_rfl, zero_le_one⟩ p hp, hsv p hp]
      simp only [g, τ, min_eq_right zero_le_one, max_self, zero_mul, zero_smul, sub_zero]
      have := shiftedCoords_of_le le_rfl hp
      rw [Knot.radialShrink_zero_left] at this
      rw [this, show Knot.radialShrink 0 = id from funext Knot.radialShrink_zero_left, fderiv_id]
      rfl
  have hbd : ∀ x : M, x ∉ (𝓡 3).boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact notMem_empty x hx
  refine ⟨F 1, ⟨hF.comp (continuous_const.prodMk continuous_id), hne 1 ⟨zero_le_one, le_rfl⟩,
    fun x hx => absurd hx (hbd x)⟩, fun x => ⟨F, hF.continuousOn,
      fun s hs y _ => ⟨hne s hs y, fun hy => absurd hy (hbd y)⟩, fun y _ => ⟨hzero y, rfl⟩⟩,
    by simp, fun t x hx => ?_, fun p _ hp => ?_⟩
  · -- on the solid torus of the parallel
    set w := z + Knot.radialShrink S x with hw
    have hrad := Knot.contDiff_radialShrink (g := fun _ : ℝ × ℂ => S) (h := Prod.snd)
      contDiff_const contDiff_snd fun _ => zero_le_one.trans hS
    have hshr : HasFDerivAt (Knot.radialShrink S) (fderiv ℝ (Knot.radialShrink S) x) x :=
      (((Knot.contDiff_radialShrink (g := fun _ : ℂ => S) contDiff_const contDiff_id
        fun _ => zero_le_one.trans hS).differentiable (by simp)) x).hasFDerivAt
    have hd : HasFDerivAt (fun q : ℝ × ℂ => (q.1, z + Knot.radialShrink S q.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (Knot.radialShrink S) x)) (t, x) :=
      (hasFDerivAt_id t).prodMap (t, x) (hshr.const_add z)
    have hfun : V' 0 = V 0 ∘ fun q : ℝ × ℂ => (q.1, z + Knot.radialShrink S q.2) :=
      funext fun q => hV' q.1 q.2
    have hder : ∀ a : ℝ × ℂ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V' 0) (t, x) a =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w)
          (a.1, fderiv ℝ (Knot.radialShrink S) x a.2) := by
      intro a
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, hfun,
        mfderiv_comp (t, x) ((V.contMDiff_self 0).mdifferentiable (by simp) _)
          hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
      rfl
    have hxn : ‖Knot.radialShrink S x‖ ≤ 3 / 4 := by
      have h1 : ‖Knot.radialShrink S x‖ ^ 2 * (1 + S) ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Knot.normSq_radialShrink (zero_le_one.trans hS),
          Complex.normSq_eq_norm_sq, div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith [norm_nonneg x]
      nlinarith [norm_nonneg (Knot.radialShrink S x)]
    have hwn : ‖w‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
    rw [hV']
    have h0 : ((-1, 0) : ℝ × ℂ) = ((-1 : ℝ), fderiv ℝ (Knot.radialShrink S) x 0) := by
      rw [map_zero]
    refine ⟨(h.2.1 t w hwn).1.trans (Eq.trans (congrArg _ h0) (hder ((-1 : ℝ), (0 : ℂ))).symm),
      Eq.trans ?_ (hder (_, _)).symm⟩
    rw [← V.mfderiv_coords 0 (u := F 1) (t, w), hin 1 ⟨zero_le_one, le_rfl⟩ (t, w) hwn]
    refine congrArg _ ?_
    simp only [g, τ, min_eq_left (le_refl (1 : ℝ)), max_eq_right zero_le_one, one_mul, one_smul,
      w, add_sub_cancel_left]
    rw [shiftedCoords_of_le (zero_le_one.trans hS) hx, twistCoords_eq]
  · -- off it
    by_cases hx : ∀ q, ‖q.2‖ ≤ 1 → V 0 q ≠ p
    · rw [hoff 1 p hx]
      refine h.2.2 p (mem_univ _) fun hm => ?_
      obtain ⟨i, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim i 0
      exact hx q (mem_closedBall_zero_iff.1 hq) e
    · push Not at hx
      obtain ⟨q, hq, rfl⟩ := hx
      have hy : 1 ≤ (1 + S) * ‖q.2 - z‖ ^ 2 := by
        by_contra! hlt
        have hA : 0 < 1 - S * ‖q.2 - z‖ ^ 2 := by nlinarith [sq_nonneg ‖q.2 - z‖]
        refine hp (mem_iUnion.2 ⟨0, (q.1, Knot.radialGrow S (q.2 - z)),
          ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩)
        · rw [Knot.radialGrow, Complex.normSq_eq_norm_sq, norm_smul, norm_inv,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_le_iff₀ (Real.sqrt_pos.2 hA),
            mul_one]
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        · rw [hV']
          congr 1
          refine Prod.ext rfl ?_
          dsimp only
          have hgr : Knot.radialShrink S (Knot.radialGrow S (q.2 - z)) = q.2 - z := by
            rw [Knot.radialShrink, Knot.radialGrow, Complex.normSq_eq_norm_sq,
              Complex.normSq_eq_norm_sq, smul_smul]
            have hsq := Real.sqrt_pos.2 hA
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le, mul_pow, inv_pow,
              Real.sq_sqrt hA.le]
            have e : 1 + S * ((1 - S * ‖q.2 - z‖ ^ 2)⁻¹ * ‖q.2 - z‖ ^ 2) =
                (1 - S * ‖q.2 - z‖ ^ 2)⁻¹ := by
              field_simp
              ring
            rw [e, Real.sqrt_inv, inv_inv, mul_inv_cancel₀ hsq.ne', one_smul]
          rw [hgr, add_sub_cancel]
      rw [← V.mfderiv_coords 0 (u := F 1), ← V.mfderiv_coords 0 (u := u),
        hin 1 ⟨zero_le_one, le_rfl⟩ q hq, hsu q hq]
      refine congrArg _ ?_
      simp only [g, τ, min_eq_left (le_refl (1 : ℝ)), max_eq_right zero_le_one, one_mul, one_smul]
      exact shiftedCoords_of_outer (zero_le_one.trans hS) hy

end FurtherTheory.ChargeChern
