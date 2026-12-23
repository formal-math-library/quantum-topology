/-
The variation of the piece sum along a ray of angles.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.AngleSums
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PieceVolume
import Canon.Lemmas.VolumeConjecture.SixjPhaseDerivative

/-!
# The Schläfli formula along a ray of angles

Along angles `s • a` the ideal point can be moved differentiably, and then the signed sum of the
volume expressions of the pieces has derivative `-½ ∑ aₖ ℓₖ`, where `ℓₖ` is the length of the
`k`-th edge between its truncations: the terms of the radii cancel around the edges through the
ideal point.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_hasDerivAt_pieceSum`.
* `UpperHalfSpace.TruncatedTetrahedron.exists_continuousAt_pieceSum`.
-/

noncomputable section

open Real Matrix Filter Set
open scoped Topology

namespace UpperHalfSpace.TruncatedTetrahedron

/-- A continuous function with cosine `1` near a point is constant there. -/
theorem hasDerivAt_zero_of_cos_eq_one {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t)
    (h : ∀ᶠ s in 𝓝 t, cos (f s) = 1) : HasDerivAt f 0 t := by
  refine (hasDerivAt_const t (f t)).congr_of_eventuallyEq ?_
  have hsin : sin (f t) = 0 := by
    have := Real.sin_sq_add_cos_sq (f t)
    rw [h.self_of_nhds] at this
    simpa using this
  have h1 := hf.eventually (Ioo_mem_nhds (sub_lt_self (f t) two_pi_pos)
    (lt_add_of_pos_right (f t) two_pi_pos))
  filter_upwards [h, h1] with s hs hb
  have hc : cos (f s - f t) = 1 := by
    rw [Real.cos_sub, hs, h.self_of_nhds, hsin]; ring
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hb.1]) (by linarith [hb.2])).1 hc
  linarith

/-- The angles `s • a` of nonnegative `a` lie in `[0, π]`. -/
theorem smul_mem_Icc {a : Fin 6 → ℝ} (ha : ∀ k, 0 ≤ a k) {s : ℝ} (hs : 0 ≤ s)
    (h : IsHyperidealAngles (s • a)) (k : Fin 6) : (s • a) k ∈ Icc 0 π :=
  ⟨mul_nonneg hs (ha k), (le_abs_self _).trans (h.abs_lt_pi k).le⟩

/-- Realised angles have unit normals with the given Gram matrix and the ideal point in the
future. -/
theorem exists_normals_future {α : Fin 6 → ℝ} {ν : Fin 4 → ℝ} (h : IsHyperidealAngles α)
    (hα : ∀ k, α k ∈ Icc 0 π) (hν : IsIdealPoint α ν) :
    ∃ n : Fin 4 → Fin 4 → ℝ, (∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j) ∧
      0 < (∑ j, ν j • n j) 0 := by
  obtain ⟨T, hT⟩ := exists_angles_eq h hα
  subst hT
  exact ⟨T.unitNormal, T.minkowskiPairing_unitNormal, T.sum_smul_unitNormal_zero_pos hν⟩

/-- The planes through the ideal point and the edges are spacelike. -/
theorem pieceForm_self_pos_of_mem_Icc {α : Fin 6 → ℝ} {ν : Fin 4 → ℝ}
    (h : IsHyperidealAngles α) (hα : ∀ k, α k ∈ Icc 0 π) (hν : IsIdealPoint α ν)
    {k t : Fin 4} (htk : t ≠ k) : 0 < pieceForm α ν k t t := by
  obtain ⟨n, hn, -⟩ := exists_normals_future h hα hν
  exact pieceForm_self_pos h.det_gramMatrix_neg.ne hn hν htk

variable {a : Fin 6 → ℝ} {ν : ℝ → Fin 4 → ℝ} {t : ℝ}

/-- The Gram matrix along a ray is differentiable. -/
theorem differentiableAt_gramMatrix_smul (a : Fin 6 → ℝ) (t : ℝ) (i j : Fin 4) :
    DifferentiableAt ℝ (fun s : ℝ => gramMatrix (s • a) i j) t := by
  simp only [gramMatrix, of_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> fun_prop

/-- The pairings with the normals are differentiable. -/
theorem differentiableAt_idealPairing (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t)
    (i : Fin 4) : DifferentiableAt ℝ (fun s => idealPairing (s • a) (ν s) i) t := by
  have := differentiableAt_gramMatrix_smul a t
  simp only [idealPairing, mulVec, dotProduct, Fin.sum_univ_four]
  fun_prop

/-- The ratios are differentiable. -/
theorem differentiableAt_pieceRatio (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t)
    {k : Fin 4} (hk : idealPairing (t • a) (ν t) k ≠ 0) (u : Fin 4) :
    DifferentiableAt ℝ (fun s => pieceRatio (s • a) (ν s) k u) t :=
  (differentiableAt_idealPairing hν u).div (differentiableAt_idealPairing hν k) hk

/-- The forms are differentiable. -/
theorem differentiableAt_pieceForm (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t)
    {k : Fin 4} (hk : idealPairing (t • a) (ν t) k ≠ 0) (u v : Fin 4) :
    DifferentiableAt ℝ (fun s => pieceForm (s • a) (ν s) k u v) t := by
  have := differentiableAt_gramMatrix_smul a t
  have := differentiableAt_pieceRatio hν hk
  simp only [pieceForm]
  fun_prop

/-- The sign of a pairing is locally constant. -/
theorem eventually_sign_idealPairing_eq (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t)
    (ht : IsIdealPoint (t • a) (ν t)) (k : Fin 4) :
    ∀ᶠ s in 𝓝 t, Real.sign (idealPairing (s • a) (ν s) k) =
      Real.sign (idealPairing (t • a) (ν t) k) := by
  have hc := (differentiableAt_idealPairing (a := a) hν k).continuousAt
  have hk : idealPairing (t • a) (ν t) k ≠ 0 := neg_ne_zero.2 (ht.2.2 k)
  rcases hk.lt_or_gt with h | h
  · filter_upwards [hc.eventually (eventually_lt_nhds h)] with s hs
    rw [Real.sign_of_neg hs, Real.sign_of_neg h]
  · filter_upwards [hc.eventually (eventually_gt_nhds h)] with s hs
    rw [Real.sign_of_pos hs, Real.sign_of_pos h]

/-- The vertical angles vary continuously. -/
theorem continuousAt_pieceAngleFn (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t)
    (ht : IsIdealPoint (t • a) (ν t)) {k u v : Fin 4}
    (hu : 0 < pieceForm (t • a) (ν t) k u u) (hv : 0 < pieceForm (t • a) (ν t) k v v) :
    ContinuousAt (fun s => pieceAngleFn (s • a) (ν s) k u v) t := by
  have hq := differentiableAt_pieceForm (a := a) hν (k := k) (neg_ne_zero.2 (ht.2.2 k))
  exact Real.continuous_arccos.continuousAt.comp ((hq u v).continuousAt.neg.div
    ((hq u u).continuousAt.mul (hq v v).continuousAt).sqrt (Real.sqrt_pos.2 (mul_pos hu hv)).ne')

/-- The bottom angles vary continuously. -/
theorem continuousAt_pieceBottomFn (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t)
    (ht : IsIdealPoint (t • a) (ν t)) {k u : Fin 4}
    (hu : 0 < pieceForm (t • a) (ν t) k u u) :
    ContinuousAt (fun s => pieceBottomFn (s • a) (ν s) k u) t := by
  have hk : idealPairing (t • a) (ν t) k ≠ 0 := neg_ne_zero.2 (ht.2.2 k)
  refine Real.continuous_arccos.continuousAt.comp (ContinuousAt.div (ContinuousAt.mul ?_ ?_)
    (differentiableAt_pieceForm hν hk u u).continuousAt.sqrt (Real.sqrt_pos.2 hu).ne')
  · exact continuousAt_const.congr (EventuallyEq.symm (eventually_sign_idealPairing_eq hν ht k))
  · exact (differentiableAt_pieceRatio hν hk u).continuousAt.sub
      (differentiableAt_gramMatrix_smul a t k u).continuousAt

/-- **The piece sum can be followed continuously along a ray.** -/
theorem exists_continuousAt_pieceSum (ha : ∀ k, 0 ≤ a k) (ht0 : 0 ≤ t)
    (ht : IsHyperidealAngles (t • a)) {ν₀ : Fin 4 → ℝ} (hν₀ : IsIdealPoint (t • a) ν₀) :
    ∃ ν : ℝ → Fin 4 → ℝ, ν t = ν₀ ∧ (∀ᶠ s in 𝓝 t, IsIdealPoint (s • a) (ν s)) ∧
      ContinuousAt (fun s => pieceSum (s • a) (ν s)) t := by
  obtain ⟨ν, hνt, hνd, hev⟩ := exists_isIdealPoint_continuation (α := fun s => s • a) (t₀ := t)
    (fun k => by simp only [Pi.smul_apply, smul_eq_mul]; fun_prop) hν₀
  refine ⟨ν, hνt, hev, ?_⟩
  have hid := hev.self_of_nhds
  have hα := smul_mem_Icc ha ht0 ht
  have hq : ∀ k i, 0 < pieceForm (t • a) (ν t) k (Fin.succAbove k i) (Fin.succAbove k i) :=
    fun k i => pieceForm_self_pos_of_mem_Icc ht hα hid (Fin.succAbove_ne k i)
  show ContinuousAt (fun s => ∑ k, Real.sign (idealPairing (s • a) (ν s) k) *
    Hyperbolic.oneIdealVertexVolume (pieceAngle (s • a) (ν s) k) (pieceBottom (s • a) (ν s) k)) t
  refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul
    (f := fun s => Real.sign (idealPairing (s • a) (ν s) k)) ?_ ?_
  · exact continuousAt_const.congr (EventuallyEq.symm (eventually_sign_idealPairing_eq hνd hid k))
  have hvol : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      Hyperbolic.oneIdealVertexVolume p.1 p.2 :=
    Hyperbolic.continuous_oneIdealVertexVolume continuous_fst continuous_snd
  exact hvol.continuousAt.comp₂
    (continuousAt_pi.2 fun i => continuousAt_pieceAngleFn hνd hid (hq k (i + 1)) (hq k (i + 2)))
    (continuousAt_pi.2 fun i => continuousAt_pieceBottomFn hνd hid (hq k i))

/-- The length between two truncations, by their cofactors. -/
private def truncationDistance (α : Fin 6 → ℝ) (u v : Fin 4) : ℝ :=
  arcosh ((gramMatrix α).adjugate u v /
    √((gramMatrix α).adjugate u u * (gramMatrix α).adjugate v v))

/-- The distance of two truncations is symmetric. -/
private theorem truncationDistance_comm (α : Fin 6 → ℝ) (u v : Fin 4) :
    truncationDistance α u v = truncationDistance α v u := by
  have h : (gramMatrix α).adjugate.transpose = (gramMatrix α).adjugate := by
    rw [adjugate_transpose, (gramMatrix_isSymm α).eq]
  have := congrFun (congrFun h v) u
  rw [transpose_apply] at this
  rw [truncationDistance, truncationDistance, this, mul_comm]

/-- The bottom angles are differentiable. -/
theorem differentiableAt_pieceBottomFn (ha : ∀ k, 0 ≤ a k)
    (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t) (ht : IsIdealPoint (t • a) (ν t))
    (ht0 : 0 < t) (hh : IsHyperidealAngles (t • a)) {k u : Fin 4} (huk : u ≠ k)
    (hu : 0 < pieceForm (t • a) (ν t) k u u) :
    DifferentiableAt ℝ (fun s => pieceBottomFn (s • a) (ν s) k u) t := by
  have hk : idealPairing (t • a) (ν t) k ≠ 0 := neg_ne_zero.2 (ht.2.2 k)
  set σ := Real.sign (idealPairing (t • a) (ν t) k) with hσdef
  have hσ : σ ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hk with h | h <;> rw [hσdef, h] <;> norm_num
  have hsign := eventually_sign_idealPairing_eq hν ht k
  have hform : ∀ s : ℝ, pieceForm (s • a) (ν s) k u u =
      (pieceRatio (s • a) (ν s) k u + cos (s * a (edgeIndex k u))) ^ 2 +
        sin (s * a (edgeIndex k u)) ^ 2 := fun s => by
    rw [pieceForm, (gramMatrix_isSymm (s • a)).apply k u]
    simp only [gramMatrix, of_apply, if_true, if_neg huk.symm, Pi.smul_apply, smul_eq_mul]
    linear_combination -(Real.sin_sq_add_cos_sq (s * a (edgeIndex k u)))
  rcases (ha (edgeIndex k u)).eq_or_lt with h0 | h0
  · -- an angle that stays zero: the bottom angle is locally constant
    have hρ : pieceRatio (t • a) (ν t) k u + 1 ≠ 0 := fun he => by
      rw [hform, ← h0, mul_zero, Real.cos_zero, Real.sin_zero, he] at hu
      norm_num at hu
    refine (differentiableAt_const
      (arccos (σ * Real.sign (pieceRatio (t • a) (ν t) k u + 1)))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s => pieceRatio (s • a) (ν s) k u + 1) t :=
      (differentiableAt_pieceRatio hν hk u).continuousAt.add continuousAt_const
    have hev : ∀ᶠ s in 𝓝 t, pieceRatio (s • a) (ν s) k u + 1 ≠ 0 ∧
        Real.sign (pieceRatio (s • a) (ν s) k u + 1) =
          Real.sign (pieceRatio (t • a) (ν t) k u + 1) := by
      rcases hρ.lt_or_gt with h | h
      · filter_upwards [hc.eventually (eventually_lt_nhds h)] with s hs
        exact ⟨hs.ne, by rw [Real.sign_of_neg hs, Real.sign_of_neg h]⟩
      · filter_upwards [hc.eventually (eventually_gt_nhds h)] with s hs
        exact ⟨hs.ne', by rw [Real.sign_of_pos hs, Real.sign_of_pos h]⟩
    filter_upwards [hsign, hev] with s hs ⟨hne, hs'⟩
    rw [pieceBottomFn, hs, ← hσdef, hform, ← h0, mul_zero, Real.cos_zero, Real.sin_zero,
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, ← hs']
    congr 1
    rw [gramMatrix, of_apply, if_neg huk.symm, Pi.smul_apply, smul_eq_mul, ← h0, mul_zero,
      Real.cos_zero, sub_neg_eq_add]
    rcases hne.lt_or_gt with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]; field_simp
    · rw [abs_of_pos h, Real.sign_of_pos h]; field_simp
  · have hθ : 0 < sin (t * a (edgeIndex k u)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 h0)
        ((le_abs_self _).trans_lt (hh.abs_lt_pi (edgeIndex k u)))
    have hlt : (σ * (pieceRatio (t • a) (ν t) k u - gramMatrix (t • a) k u) /
        √(pieceForm (t • a) (ν t) k u u)) ^ 2 < 1 := by
      rw [div_pow, mul_pow, hσ, one_mul, Real.sq_sqrt hu.le, div_lt_one hu, hform]
      simp only [gramMatrix, of_apply, if_neg huk.symm, Pi.smul_apply, smul_eq_mul,
        sub_neg_eq_add]
      exact lt_add_of_pos_right _ (pow_pos hθ 2)
    have hy : DifferentiableAt ℝ (fun s => arccos (σ * (pieceRatio (s • a) (ν s) k u -
        gramMatrix (s • a) k u) / √(pieceForm (s • a) (ν s) k u u))) t := by
      have hd := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
      exact DifferentiableAt.comp (g := arccos) t
        (Real.differentiableAt_arccos.2 ⟨hd.1.ne', hd.2.ne⟩)
        ((((differentiableAt_pieceRatio hν hk u).sub
          (differentiableAt_gramMatrix_smul a t k u)).const_mul σ).div
          ((differentiableAt_pieceForm hν hk u u).sqrt hu.ne') (Real.sqrt_pos.2 hu).ne')
    refine hy.congr_of_eventuallyEq ?_
    filter_upwards [hsign] with s hs
    rw [pieceBottomFn, hs]

/-- The vertical angles are differentiable. -/
theorem differentiableAt_pieceAngleFn
    (hν : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t) (ht : IsIdealPoint (t • a) (ν t))
    {k u v : Fin 4} (hu : 0 < pieceForm (t • a) (ν t) k u u)
    (hv : 0 < pieceForm (t • a) (ν t) k v v)
    (hsin : 0 < sin (pieceAngleFn (t • a) (ν t) k u v)) :
    DifferentiableAt ℝ (fun s => pieceAngleFn (s • a) (ν s) k u v) t := by
  have hq := differentiableAt_pieceForm (a := a) hν (k := k) (neg_ne_zero.2 (ht.2.2 k))
  have hd : -pieceForm (t • a) (ν t) k u v /
      √(pieceForm (t • a) (ν t) k u u * pieceForm (t • a) (ν t) k v v) ≠ -1 ∧
      -pieceForm (t • a) (ν t) k u v /
      √(pieceForm (t • a) (ν t) k u u * pieceForm (t • a) (ν t) k v v) ≠ 1 := by
    constructor <;> intro he <;> rw [pieceAngleFn, he, Real.sin_arccos] at hsin <;>
      norm_num at hsin
  exact (Real.differentiableAt_arccos.2 hd).comp t ((hq u v).neg.div
    (((hq u u).mul (hq v v)).sqrt (mul_pos hu hv).ne') (Real.sqrt_pos.2 (mul_pos hu hv)).ne')

/-- **Schläfli's formula for the piece sum along a ray.** -/
theorem exists_hasDerivAt_pieceSum (ha : ∀ k, 0 ≤ a k) (ht0 : 0 < t)
    (ht : IsHyperidealAngles (t • a)) {ν₀ : Fin 4 → ℝ} (hν₀ : IsIdealPoint (t • a) ν₀) :
    ∃ ν : ℝ → Fin 4 → ℝ, (∀ᶠ s in 𝓝 t, IsIdealPoint (s • a) (ν s)) ∧
      HasDerivAt (fun s => pieceSum (s • a) (ν s))
        (-(1 / 2) * ∑ k, a k * edgeLength (t • a) k) t := by
  obtain ⟨ν, -, hνd, hev⟩ := exists_isIdealPoint_continuation (α := fun s => s • a) (t₀ := t)
    (fun k => by simp only [Pi.smul_apply, smul_eq_mul]; fun_prop) hν₀
  refine ⟨ν, hev, ?_⟩
  have hid := hev.self_of_nhds
  have hα := smul_mem_Icc ha ht0.le ht
  obtain ⟨n, hn, hfut⟩ := exists_normals_future ht hα hid
  have hdet := ht.det_gramMatrix_neg.ne
  have hnear : ∀ᶠ s in 𝓝 t, IsHyperidealAngles (s • a) ∧ (∀ k, (s • a) k ∈ Icc 0 π) ∧
      IsIdealPoint (s • a) (ν s) := by
    filter_upwards [VolumeConjecture.eventually_isHyperidealAngles_smul ht,
      eventually_gt_nhds ht0, hev] with s h1 h2 h3
    exact ⟨h1, smul_mem_Icc ha h2.le h1, h3⟩
  set σ := fun k => Real.sign (idealPairing (t • a) (ν t) k) with hσ
  -- the angles and their derivatives
  have hq : ∀ k u, u ≠ k → 0 < pieceForm (t • a) (ν t) k u u := fun k u h =>
    pieceForm_self_pos hdet hn hid h
  set DA := fun k u v => deriv (fun s => pieceAngleFn (s • a) (ν s) k u v) t with hDAdef
  set DB := fun k u => deriv (fun s => pieceBottomFn (s • a) (ν s) k u) t with hDBdef
  have hA : ∀ k u v, u ≠ k → v ≠ k → u ≠ v →
      HasDerivAt (fun s => pieceAngleFn (s • a) (ν s) k u v) (DA k u v) t := by
    intro k u v hu hv huv
    refine (differentiableAt_pieceAngleFn hνd hid (hq k u hu) (hq k v hv) ?_).hasDerivAt
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (k.succAbove (i + 1) = u ∧ k.succAbove (i + 2) = v) ∨
        (k.succAbove (i + 1) = v ∧ k.succAbove (i + 2) = u) := by
      clear hid hn hdet hq hfut
      revert k u v
      decide
    obtain ⟨w, A, r, hpic, -⟩ := exists_picture ht hn hid hfut k
    obtain ⟨_, _, hs⟩ := hpic.exists_orientation
    have := (hs i).2
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [pieceAngle_eq, h1, h2] at this
    · exact this
    · rwa [pieceAngleFn_comm]
  have hB : ∀ k u, u ≠ k → HasDerivAt (fun s => pieceBottomFn (s • a) (ν s) k u) (DB k u) t :=
    fun k u hu => (differentiableAt_pieceBottomFn ha hνd hid ht0 ht hu (hq k u hu)).hasDerivAt
  have hDA : ∀ k u v, DA k u v = DA k v u := fun k u v => by
    simp only [hDAdef, pieceAngleFn_comm _ _ k u v]
  -- around the line from the ideal point to a vertex
  have hvertex : ∀ k u v, k ≠ u → u ≠ v → k ≠ v →
      σ k * DA k u v + σ u * DA u k v + σ v * DA v k u = 0 := by
    intro k u v hku huv hkv
    refine ((((hA k u v hku.symm hkv.symm huv).const_mul (σ k)).add
      ((hA u k v hku huv.symm hkv).const_mul (σ u))).add
      ((hA v k u hkv huv hku).const_mul (σ v))).unique
      ((hasDerivAt_const t (π / 2 * (σ k + σ u + σ v + σ k * σ u * σ v))).congr_of_eventuallyEq ?_)
    filter_upwards [hnear, eventually_sign_idealPairing_eq hνd hid k,
      eventually_sign_idealPairing_eq hνd hid u, eventually_sign_idealPairing_eq hνd hid v]
      with s ⟨h1, h2, h3⟩ e1 e2 e3
    obtain ⟨m, hm, hm0⟩ := exists_normals_future h1 h2 h3
    have := vertex_angle_sum h1.det_gramMatrix_neg.ne hm h3 hm0 hku huv hkv
    rw [e1, e2, e3, pieceAngleFn_comm (s • a) (ν s) u v k] at this
    exact this
  -- at an edge
  have hedge : ∀ k m, k ≠ m → σ k * DB k m + σ m * DB m k = a (edgeIndex k m) := by
    intro k m hkm
    have hd := ((((hB k m hkm.symm).const_mul (σ k)).add ((hB m k hkm).const_mul (σ m))).sub
      ((hasDerivAt_id t).mul_const (a (edgeIndex k m))))
    have h0 : ∀ᶠ s in 𝓝 t, cos (σ k * pieceBottomFn (s • a) (ν s) k m +
        σ m * pieceBottomFn (s • a) (ν s) m k - s * a (edgeIndex k m)) = 1 := by
      filter_upwards [hnear, eventually_sign_idealPairing_eq hνd hid k,
        eventually_sign_idealPairing_eq hνd hid m] with s ⟨h1, h2, h3⟩ e1 e2
      have := cos_edge_angle_sum hkm h3 (pieceForm_self_pos_of_mem_Icc h1 h2 h3 hkm.symm)
        (Real.sin_nonneg_of_nonneg_of_le_pi (h2 _).1 (h2 _).2)
      rw [e1, e2] at this
      exact this
    have := hd.unique (hasDerivAt_zero_of_cos_eq_one hd.continuousAt h0)
    linarith
  -- a piece
  set L := fun u => log (√((gramMatrix (t • a)).adjugate u u / (gramMatrix (t • a)).det) / ν t u)
    with hL
  set ℓ := truncationDistance (t • a) with hℓ
  have hpiece : ∀ k : Fin 4, HasDerivAt (fun s => Real.sign (idealPairing (s • a) (ν s) k) *
      Hyperbolic.oneIdealVertexVolume (pieceAngle (s • a) (ν s) k) (pieceBottom (s • a) (ν s) k))
      (σ k * ∑ i, (L (k.succAbove i) / 2 * DA k (k.succAbove (i + 1)) (k.succAbove (i + 2)) -
        ℓ (k.succAbove (i + 1)) (k.succAbove (i + 2)) / 2 * DB k (k.succAbove i))) t := by
    intro k
    obtain ⟨w, A, r, hpic, hr, hdist, -⟩ := exists_picture ht hn hid hfut k
    have hne : ∀ i : Fin 3, k.succAbove (i + 1) ≠ k.succAbove (i + 2) := fun i =>
      Fin.succAbove_right_injective.ne (by revert i; decide)
    have hαd := fun i : Fin 3 =>
      hA k _ _ (Fin.succAbove_ne k (i + 1)) (Fin.succAbove_ne k (i + 2)) (hne i)
    have hβd := fun i : Fin 3 => hB k _ (Fin.succAbove_ne k i)
    have hsum : ∑ i : Fin 3, DA k (k.succAbove (i + 1)) (k.succAbove (i + 2)) = 0 := by
      refine (HasDerivAt.fun_sum fun i _ => hαd i).unique
        ((hasDerivAt_const t π).congr_of_eventuallyEq ?_)
      filter_upwards [hnear] with s ⟨h1, h2, h3⟩
      obtain ⟨m, hm, hm0⟩ := exists_normals_future h1 h2 h3
      obtain ⟨w', A', r', hpic', -⟩ := exists_picture h1 hm h3 hm0 k
      rw [Fin.sum_univ_three]
      exact hpic'.sum_angle
    have hd := hpic.hasDerivAt_volume hαd hβd (fun _ => rfl) (fun _ => rfl)
    refine ((hd.const_mul (σ k)).congr_of_eventuallyEq ?_).congr_deriv (congrArg (σ k * ·) ?_)
    · filter_upwards [eventually_sign_idealPairing_eq hνd hid k] with s hs
      rw [hs]
      rfl
    have hlog : ∀ i, log (r i) = log |idealPairing (t • a) (ν t) k| + L (k.succAbove i) :=
      fun i => by
      have hk : idealPairing (t • a) (ν t) k ≠ 0 := neg_ne_zero.2 (hid.2.2 k)
      rw [hr, mul_div_assoc, Real.log_mul (abs_ne_zero.2 hk)]
      exact (div_pos (Real.sqrt_pos.2 (div_pos_of_neg_of_neg (ht.adjugate_self_neg _)
        ht.det_gramMatrix_neg)) (hid.1 _)).ne'
    simp only [hdist, hlog, hℓ, truncationDistance, Fin.sum_univ_three] at hsum ⊢
    linear_combination (log |idealPairing (t • a) (ν t) k| / 2) * hsum
  refine ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hpiece k).congr_deriv ?_)
  -- assembling the four pieces
  have e : ∀ j, edgeLength (t • a) j = ℓ (edgeEnds j).1 (edgeEnds j).2 := fun j => rfl
  have c1 := hDA 0 3 1; have c2 := hDA 1 3 0; have c3 := hDA 2 3 0; have c4 := hDA 3 2 0
  have d1 : ℓ 3 1 = ℓ 1 3 := truncationDistance_comm _ 3 1
  have d2 : ℓ 3 0 = ℓ 0 3 := truncationDistance_comm _ 3 0
  have d3 : ℓ 2 0 = ℓ 0 2 := truncationDistance_comm _ 2 0
  have V0 := hvertex 1 2 3 (by decide) (by decide) (by decide)
  have V1 := hvertex 0 2 3 (by decide) (by decide) (by decide)
  have V2 := hvertex 0 1 3 (by decide) (by decide) (by decide)
  have V3 := hvertex 0 1 2 (by decide) (by decide) (by decide)
  have E0 : σ 0 * DB 0 1 + σ 1 * DB 1 0 = a 0 := hedge 0 1 (by decide)
  have E1 : σ 0 * DB 0 2 + σ 2 * DB 2 0 = a 1 := hedge 0 2 (by decide)
  have E2 : σ 1 * DB 1 2 + σ 2 * DB 2 1 = a 2 := hedge 1 2 (by decide)
  have E3 : σ 2 * DB 2 3 + σ 3 * DB 3 2 = a 3 := hedge 2 3 (by decide)
  have E4 : σ 1 * DB 1 3 + σ 3 * DB 3 1 = a 4 := hedge 1 3 (by decide)
  have E5 : σ 0 * DB 0 3 + σ 3 * DB 3 0 = a 5 := hedge 0 3 (by decide)
  simp only [e, edgeEnds, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_six, Fin.succAbove,
    Fin.reduceAdd, Fin.reduceLT, Fin.reduceCastSucc, Fin.reduceSucc, if_true, if_false, c1, c2,
    c3, c4, d1, d2, d3, Matrix.cons_val, Fin.isValue]
  linear_combination L 0 / 2 * V0 + L 1 / 2 * V1 + L 2 / 2 * V2 + L 3 / 2 * V3 -
    ℓ 2 3 / 2 * E0 - ℓ 1 3 / 2 * E1 - ℓ 0 3 / 2 * E2 - ℓ 0 1 / 2 * E3 - ℓ 0 2 / 2 * E4 -
    ℓ 1 2 / 2 * E5

end UpperHalfSpace.TruncatedTetrahedron
