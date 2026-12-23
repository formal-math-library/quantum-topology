/-
A squeeze of space less three lines into the region of the flat Y-clasper which fixes its surface.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Squeeze

/-!
# A squeeze which fixes the surface of the flat Y-clasper

Space less the three vertical lines through the holes of the leaves embeds in the region covered
by the charts of the flat Y-clasper by a map which preserves orientation and fixes the surface of
the clasper and its six solid tori.  The squeeze `Clasper.exists_flatYSqueeze` fixes only the solid
tori.

## Main definitions and results

* `Published.Links.YGraph.flatYCore`: a set which contains the surface and the solid tori.
* `Published.Links.YGraph.exists_surfaceSqueeze`: the squeeze.
-/

open Set Filter Metric Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published.Links.YGraph

/-! ### The directions of the slots -/

/-- A point of the plane seen from a slot. -/
def seen (k : Fin 3) (z : ℂ) : ℂ := (starRingEnd ℂ) (slotDir k) * z

theorem slotDir_mul_seen (k : Fin 3) (z : ℂ) : slotDir k * seen k z = z := by
  rw [seen, ← mul_assoc, slotDir_mul_conj, one_mul]

theorem seen_slotDir_mul (k : Fin 3) (z : ℂ) : seen k (slotDir k * z) = z := by
  rw [seen, ← mul_assoc, mul_comm ((starRingEnd ℂ) _), slotDir_mul_conj, one_mul]

theorem norm_seen (k : Fin 3) (z : ℂ) : ‖seen k z‖ = ‖z‖ := by
  rw [seen, norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]

theorem norm_seen_sub (k : Fin 3) (z c : ℂ) : ‖seen k z - c‖ = ‖z - c * slotDir k‖ := by
  rw [← norm_seen k (z - c * slotDir k), seen, seen, mul_sub, mul_comm c, ← seen,
    ← seen, seen_slotDir_mul]

theorem continuous_seen (k : Fin 3) : Continuous (seen k) := continuous_const.mul continuous_id

/-- A point near `s` times a direction is far from `t` times another direction. -/
theorem lt_norm_sub_of_ne {i j : Fin 3} (h : i ≠ j) (s t : ℝ) (z : ℂ) :
    s + t / 2 - ‖z - (s : ℂ) * slotDir i‖ ≤ ‖z - (t : ℂ) * slotDir j‖ := by
  have e : slotDir j = slotDir i * slotDir (j - i) := by rw [← slotDir_add, add_sub_cancel]
  have h1 : s - ‖z - (s : ℂ) * slotDir i‖ ≤ (seen i z).re := by
    rw [← norm_seen_sub]
    have := Complex.abs_re_le_norm (seen i z - (s : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
    linarith [this.1]
  have h2 : (seen i (z - (t : ℂ) * slotDir j)).re ≤ ‖z - (t : ℂ) * slotDir j‖ := by
    rw [← norm_seen i (z - (t : ℂ) * slotDir j)]
    exact Complex.re_le_norm _
  have h3 : (seen i ((t : ℂ) * slotDir j)).re = -(t / 2) := by
    rw [e, mul_left_comm, seen_slotDir_mul, Complex.re_ofReal_mul,
      slotDir_re_of_ne_zero (sub_ne_zero.2 h.symm)]
    ring
  rw [seen, mul_sub, ← seen, ← seen, Complex.sub_re, h3] at h2
  linarith

/-! ### The regions in the plane -/

/-- The centre of the hole of a leaf. -/
def hole (k : Fin 3) : ℂ := 26 / 5 * slotDir k

/-- The union of the flattened chart domains of the flat Y-clasper, the holes filled. -/
def planeRegion : Set ℂ :=
  {z | ‖z‖ < 3 ∨ ∃ k : Fin 3, (0 < (seen k z).re ∧ (seen k z).re < 7 / 2 ∧
    |(seen k z).im| < 11 / 5) ∨ ‖z - hole k‖ < 3 ∨
      (17 / 10 < (seen k z).re ∧ (seen k z).re < 26 / 5 ∧ |(seen k z).im| < 11 / 5)}

/-- The surface of the flat Y-clasper in the plane, a little widened, the holes filled: a disc,
three bands and three discs without their caps towards the middle. -/
def planeCore : Set ℂ :=
  closedBall 0 (29 / 10) ∪ ⋃ k : Fin 3,
    ({z | 0 ≤ (seen k z).re ∧ (seen k z).re ≤ 16 / 5 ∧ |(seen k z).im| ≤ 43 / 20} ∪
      {z | 16 / 5 ≤ (seen k z).re ∧ ‖z - hole k‖ ≤ 29 / 10})

theorem isOpen_planeRegion : IsOpen planeRegion := by
  have hs := continuous_seen
  simp only [planeRegion, ofPred_or, ofPred_exists, ofPred_and]
  refine (isOpen_lt continuous_norm continuous_const).union (isOpen_iUnion fun k => ?_)
  have hre : Continuous fun z => (seen k z).re := Complex.continuous_re.comp (hs k)
  have him : Continuous fun z => |(seen k z).im| := (Complex.continuous_im.comp (hs k)).abs
  exact ((isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
    (isOpen_lt him continuous_const))).union ((isOpen_lt (by fun_prop) continuous_const).union
      ((isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
        (isOpen_lt him continuous_const))))

theorem isCompact_planeCore : IsCompact planeCore := by
  refine (isCompact_closedBall _ _).union (isCompact_iUnion fun k => IsCompact.union ?_ ?_)
  · have hre : Continuous fun z => (seen k z).re := Complex.continuous_re.comp (continuous_seen k)
    have him : Continuous fun z => |(seen k z).im| :=
      (Complex.continuous_im.comp (continuous_seen k)).abs
    refine (isCompact_closedBall (0 : ℂ) 6).of_isClosed_subset
      ((isClosed_le continuous_const hre).inter ((isClosed_le hre continuous_const).inter
        (isClosed_le him continuous_const))) fun z ⟨h1, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff, ← norm_seen k]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h1]
    linarith
  · have hre : Continuous fun z => (seen k z).re := Complex.continuous_re.comp (continuous_seen k)
    refine (isCompact_closedBall (hole k) (29 / 10)).of_isClosed_subset
      ((isClosed_le continuous_const hre).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)) fun z hz => ?_
    rw [mem_closedBall, dist_eq_norm]
    exact hz.2

/-- The part of a leaf that is seen from the middle under a steep angle, on its way inwards. -/
theorem leaf_segment {x y s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 16 / 5 ≤ x)
    (hd : (x - 26 / 5) ^ 2 + y ^ 2 ≤ (29 / 10) ^ 2) (hy : (11 / 5) ^ 2 ≤ (s * y) ^ 2) :
    (s * x - 26 / 5) ^ 2 + (s * y) ^ 2 < 9 := by
  have h1 : 18.63 * y ^ 2 ≤ 8.41 * x ^ 2 := by nlinarith [sq_nonneg (5.2 * x - 18.63)]
  have h2 : 18.63 * (s * y) ^ 2 ≤ 8.41 * (s * x) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    nlinarith
  have hX : 0 ≤ s * x := mul_nonneg hs0 (by linarith)
  have h3 : 3.27 ≤ s * x := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have h4 : s ^ 2 * (x ^ 2 + y ^ 2) ≤ s ^ 2 * (10.4 * x - 18.63) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg s)
  have h5 : 3.27 * (1 - s) ≤ s * x * (1 - s) :=
    mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hs1)
  nlinarith [sq_nonneg (s - 0.9125)]

theorem smul_mem_planeRegion {z : ℂ} (hz : z ∈ planeCore) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s • z ∈ planeRegion := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases hz with hz | hz
  · refine Or.inl ?_
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [norm_nonneg z]
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  have hsw : seen k (s • z) = s • seen k z := mul_smul_comm s _ z
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · exact Or.inl (by simp)
  have hN : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rcases hk with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [abs_le] at h3
    rcases eq_or_lt_of_le h1 with h0 | h0
    · refine Or.inl (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_)
      rw [← norm_seen k, hsw, hN, Complex.smul_re, Complex.smul_im, ← h0, smul_zero, smul_eq_mul]
      have : (s * (seen k z).im) ^ 2 ≤ (43 / 20) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
      linarith
    · refine Or.inr ⟨k, Or.inl ?_⟩
      rw [hsw, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
      refine ⟨mul_pos hs0' h0, by nlinarith, ?_⟩
      rw [abs_lt]
      constructor <;> nlinarith
  · refine Or.inr ⟨k, ?_⟩
    rw [hole] at h2 ⊢
    rw [← norm_seen_sub, hsw]
    rw [← norm_seen_sub] at h2
    have hd := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [hN] at hd
    norm_num at hd
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    set x := (seen k z).re
    set y := (seen k z).im
    have hx0 : 0 < s * x := mul_pos hs0' (by linarith)
    by_cases hy : |s * y| < 11 / 5
    · rcases lt_or_ge (s * x) (7 / 2) with h | h
      · exact Or.inl ⟨hx0, h, hy⟩
      rcases lt_or_ge (s * x) (26 / 5) with h' | h'
      · exact Or.inr (Or.inr ⟨by linarith, h', hy⟩)
      refine Or.inr (Or.inl (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_))
      rw [hN]
      norm_num
      have hx : s * x ≤ x := mul_le_of_le_one_left (by linarith) hs1
      have h4 : (s * x - 26 / 5) ^ 2 ≤ (x - 26 / 5) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 : (s * y) ^ 2 ≤ y ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg y) (pow_le_one₀ hs0 hs1)
      linarith
    · refine Or.inr (Or.inl (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_))
      rw [hN]
      norm_num
      refine leaf_segment hs0 hs1 h1 (by norm_num; exact hd) ?_
      rw [← sq_abs (s * y)]
      exact pow_le_pow_left₀ (by norm_num) (not_lt.1 hy) 2

/-- A point of height less than `1` over the region, outside the closed holes, lies in the region
of the flat Y-clasper. -/
theorem mem_flatYDomain {p : ℝ × ℂ} (hh : |p.1| < 1) (hp : p.2 ∈ planeRegion)
    (h0 : ∀ k : Fin 3, 2 / 5 < ‖p.2 - hole k‖) : p ∈ flatYDomain := by
  have hleaf : ∀ k : Fin 3, ((p.1, 26 / 5 - seen k p.2) : ℝ × ℂ) ∈ diskLeafDomain →
      p ∈ flatYDomain := fun k hk => by
    refine mem_iUnion.2 ⟨Sum.inl k, (p.1, 26 / 5 - seen k p.2), ⟨hk, ?_⟩, ?_⟩
    · show 2 / 5 < ‖26 / 5 - seen k p.2‖
      rw [norm_sub_rev, norm_seen_sub]
      exact h0 k
    · show slotRot k (stdFlip false (p.1, 26 / 5 - seen k p.2)) = p
      simp [slotRot, stdFlip, slotDir_mul_seen]
  have hnode : p ∈ nodeDomain → p ∈ flatYDomain := fun h =>
    mem_iUnion.2 ⟨Sum.inr (Sum.inr 0), p, h, rfl⟩
  rcases hp with h | ⟨k, h | h | ⟨h1, h2, h3⟩⟩
  · exact hnode (Or.inl ⟨hh, h⟩)
  · exact hnode (Or.inr (mem_iUnion.2 ⟨k, (p.1, seen k p.2), ⟨hh, h⟩,
      Prod.ext rfl (slotDir_mul_seen k p.2)⟩))
  · refine hleaf k (Or.inl ⟨hh, ?_⟩)
    show ‖26 / 5 - seen k p.2‖ < 3
    rwa [norm_sub_rev, norm_seen_sub]
  · refine hleaf k (Or.inr ⟨hh, ?_, ?_, ?_⟩) <;> norm_num <;> linarith

/-! ### Pushing a hole open -/

/-- The distance from the centre of a hole after the push. -/
def holeRadius (r : ℝ) : ℝ := -radiusSqueeze (-(1 / 2)) (1 / 20) (-r)

theorem holeRadius_ge (r : ℝ) : 9 / 20 ≤ holeRadius r := by
  have := radiusSqueeze_le (a := -(1 / 2)) (η := (1 / 20 : ℝ)) (by norm_num) (-r)
  rw [holeRadius]
  linarith

theorem holeRadius_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : holeRadius r = r := by
  rw [holeRadius, radiusSqueeze_of_le (by norm_num) (by linarith), neg_neg]

theorem strictMono_holeRadius : StrictMono holeRadius := fun _ _ h =>
  neg_lt_neg (strictMono_radiusSqueeze _ (by norm_num) (neg_lt_neg h))

/-- The push of the hole about `c`. -/
def holePush (c z : ℂ) : ℂ := c + radialMap (fun _ => holeRadius) (z - c)

theorem holeRadius_pos : ∀ (u : ℂ) (r : ℝ), ‖u‖ = 1 → 0 < r → 0 < holeRadius r :=
  fun _ r _ _ => lt_of_lt_of_le (by norm_num) (holeRadius_ge r)

theorem smooth_holeRadius : ∀ (u : ℂ) (r : ℝ), ‖u‖ = 1 → 0 < r →
    ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => holeRadius q.2) (u, r) := fun _ _ _ _ =>
  ((contDiff_const.add (contDiff_const.mul (contDiff_compressProfile.comp
    (((contDiff_snd.neg).sub contDiff_const).div_const _)))).neg).contDiffAt

theorem holePush_of_le {c z : ℂ} (h : 1 / 2 ≤ ‖z - c‖) : holePush c z = z := by
  rw [holePush, radialMap, holeRadius_of_ge h,
    div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) h)), one_smul, add_sub_cancel]

theorem norm_holePush_sub {c z : ℂ} (h : z ≠ c) :
    ‖holePush c z - c‖ = holeRadius ‖z - c‖ := by
  rw [holePush, add_sub_cancel_left, norm_radialMap holeRadius_pos (sub_ne_zero.2 h)]

theorem holePush_injOn (c : ℂ) : InjOn (holePush c) {c}ᶜ := fun _ hz _ hw h =>
  sub_left_inj.1 (radialMap_injOn holeRadius_pos (fun _ _ => strictMono_holeRadius.strictMonoOn _)
    (sub_ne_zero.2 hz) (sub_ne_zero.2 hw) (add_left_cancel h))

theorem smooth_holePush {c z : ℂ} (h : z ≠ c) :
    ContDiffAt ℝ ∞ (holePush c) z ∧ 0 < (fderiv ℝ (holePush c) z).det := by
  have hz := sub_ne_zero.2 h
  have hs : ContDiffAt ℝ ∞ (radialMap fun _ => holeRadius) (z - c) :=
    contDiffAt_radialMap smooth_holeRadius hz
  refine ⟨contDiffAt_const.add (hs.comp z (contDiffAt_id.sub contDiffAt_const)), ?_⟩
  have hd : HasFDerivAt (holePush c) (fderiv ℝ (radialMap fun _ => holeRadius) (z - c)) z := by
    have h1 := ((hs.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const c)).const_add c
    rwa [ContinuousLinearMap.comp_id] at h1
  rw [hd.fderiv]
  refine det_fderiv_radialMap_pos holeRadius_pos smooth_holeRadius (fun _ r _ _ => ?_) hz
  obtain ⟨d, hd0, hd'⟩ := exists_hasDerivAt_radiusSqueeze (-(1 / 2))
    (η := (1 / 20 : ℝ)) (by norm_num) (-r)
  refine ⟨d, hd0, ?_⟩
  exact ((hd'.comp r (hasDerivAt_id r).neg).neg).congr_deriv (by ring)

/-- A push either fixes a point or leaves it near its centre. -/
theorem holePush_cases {c z : ℂ} (h : z ≠ c) :
    holePush c z = z ∨ ‖holePush c z - c‖ ≤ 1 / 2 := by
  rcases le_or_gt (1 / 2) ‖z - c‖ with h' | h'
  · exact Or.inl (holePush_of_le h')
  · refine Or.inr ?_
    rw [norm_holePush_sub h, ← holeRadius_of_ge (le_refl (1 / 2))]
    exact strictMono_holeRadius.monotone h'.le

/-- The push of one hole keeps a point away from the other holes and in the region. -/
theorem holePush_mem {i : Fin 3} {z : ℂ} (hz : z ∈ planeRegion) (hne : ∀ k, z ≠ hole k)
    (s : Finset (Fin 3)) (hs : ∀ k ∈ s, 9 / 20 ≤ ‖z - hole k‖) :
    holePush (hole i) z ∈ planeRegion ∧ (∀ k, holePush (hole i) z ≠ hole k) ∧
      ∀ k ∈ insert i s, 9 / 20 ≤ ‖holePush (hole i) z - hole k‖ := by
  have hi : 9 / 20 ≤ ‖holePush (hole i) z - hole i‖ :=
    (norm_holePush_sub (hne i)).symm ▸ holeRadius_ge _
  rcases holePush_cases (hne i) with he | he
  · rw [he] at hi ⊢
    exact ⟨hz, hne, Finset.forall_mem_insert .. |>.2 ⟨hi, hs⟩⟩
  · have hfar : ∀ k, 9 / 20 ≤ ‖holePush (hole i) z - hole k‖ := fun k => by
      by_cases hk : i = k
      · exact hk ▸ hi
      · have := lt_norm_sub_of_ne hk (26 / 5) (26 / 5) (holePush (hole i) z)
        norm_num at this
        simp only [hole] at he this ⊢
        linarith
    exact ⟨Or.inr ⟨i, Or.inr (Or.inl (he.trans_lt (by norm_num)))⟩,
      fun k e => by have := hfar k; rw [e, sub_self, norm_zero] at this; norm_num at this,
      fun k _ => hfar k⟩

/-- The three pushes, one after another. -/
def holePushes (z : ℂ) : ℂ := holePush (hole 2) (holePush (hole 1) (holePush (hole 0) z))

theorem holePushes_spec {z : ℂ} (hz : z ∈ planeRegion) (hne : ∀ k, z ≠ hole k) :
    (ContDiffAt ℝ ∞ holePushes z ∧ 0 < (fderiv ℝ holePushes z).det) ∧
      holePushes z ∈ planeRegion ∧ ∀ k, 2 / 5 < ‖holePushes z - hole k‖ := by
  obtain ⟨r0, n0, f0⟩ := holePush_mem (i := 0) hz hne ∅ (by simp)
  obtain ⟨r1, n1, f1⟩ := holePush_mem (i := 1) r0 n0 _ f0
  obtain ⟨r2, -, f2⟩ := holePush_mem (i := 2) r1 n1 _ f1
  refine ⟨?_, r2, fun k => lt_of_lt_of_le (by norm_num) (f2 k (by fin_cases k <;> simp))⟩
  obtain ⟨s0, d0⟩ := smooth_holePush (hne 0)
  obtain ⟨s1, d1⟩ := smooth_holePush (n0 1)
  obtain ⟨s2, d2⟩ := smooth_holePush (n1 2)
  refine ⟨s2.comp z (s1.comp z s0), ?_⟩
  have h := (s2.differentiableAt (by simp)).hasFDerivAt.comp z
    ((s1.differentiableAt (by simp)).hasFDerivAt.comp z (s0.differentiableAt (by simp)).hasFDerivAt)
  rw [show holePushes = holePush (hole 2) ∘ holePush (hole 1) ∘ holePush (hole 0) from rfl,
    h.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos d2 (mul_pos d1 d0)

theorem holePushes_injOn : InjOn holePushes {z | z ∈ planeRegion ∧ ∀ k, z ≠ hole k} := by
  rintro z ⟨hz, hne⟩ w ⟨hw, hne'⟩ h
  obtain ⟨r0, n0, -⟩ := holePush_mem (i := 0) hz hne ∅ (by simp)
  obtain ⟨r0', n0', -⟩ := holePush_mem (i := 0) hw hne' ∅ (by simp)
  obtain ⟨-, n1, -⟩ := holePush_mem (i := 1) r0 n0 ∅ (by simp)
  obtain ⟨-, n1', -⟩ := holePush_mem (i := 1) r0' n0' ∅ (by simp)
  exact holePush_injOn _ (hne 0) (hne' 0)
    (holePush_injOn _ (n0 1) (n0' 1) (holePush_injOn _ (n1 2) (n1' 2) h))

/-! ### The squeeze -/

/-- A thickening of the surface of the flat Y-clasper: heights less than `9/20` over the widened
surface, outside the holes. -/
def flatYCore : Set (ℝ × ℂ) :=
  {p | |p.1| < 9 / 20 ∧ p.2 ∈ planeCore ∧ ∀ k, 1 / 2 ≤ ‖p.2 - hole k‖}

/-- **The squeeze which fixes the surface**: an orientation-preserving embedding of space less the
three lines in the region of the flat Y-clasper, which is the identity on a thickening of the
surface. -/
theorem exists_surfaceSqueeze :
    ∃ S : ℝ × ℂ → ℝ × ℂ, InjOn S flatYPunctured ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ S flatYPunctured ∧
      (∀ p ∈ flatYPunctured, stdOr.PreservesAt stdOr S p) ∧
      MapsTo S flatYPunctured flatYDomain ∧ EqOn S id flatYCore := by
  obtain ⟨g, hg, hginj, hgd, hgU, hgK⟩ := exists_planeSqueeze isOpen_planeRegion
    (Or.inl (by simp)) isCompact_planeCore fun z hz s hs => smul_mem_planeRegion hz hs
  have hgc : ∀ k, g (hole k) = hole k := fun k => hgK <| Or.inr <| mem_iUnion.2 ⟨k, Or.inr
    ⟨by rw [hole, mul_comm, seen_slotDir_mul]; norm_num, by norm_num⟩⟩
  have hgne : ∀ p ∈ flatYPunctured, ∀ k, g p.2 ≠ hole k := fun p hp k e =>
    hp k (hginj (e.trans (hgc k).symm))
  let S : ℝ × ℂ → ℝ × ℂ :=
    (fun q => (q.1, holePushes q.2)) ∘ heightMap (heightSqueeze (9 / 20)) ∘ fun q => (q.1, g q.2)
  have hS : ∀ p, S p = (heightSqueeze (9 / 20) p.1, holePushes (g p.2)) := fun p => rfl
  have hpos : ∀ p ∈ flatYPunctured, SmoothPosAt S p := fun p hp => by
    obtain ⟨⟨hs, hd⟩, -, -⟩ := holePushes_spec (hgU p.2) (hgne p hp)
    exact (smoothPosAt_planeMap (p := (heightSqueeze (9 / 20) p.1, g p.2)) hs hd).comp
      ((smoothPosAt_heightMap (contDiff_heightSqueeze _)
        (exists_hasDerivAt_heightSqueeze (by norm_num)) _).comp
        (smoothPosAt_planeMap hg.contDiffAt (hgd p.2)))
  refine ⟨S, fun p hp q hq h => ?_, fun p hp => (hpos p hp).contMDiffAt.contMDiffWithinAt,
    fun p hp => (hpos p hp).preservesAt, fun p hp => ?_, ?_⟩
  · rw [hS, hS, Prod.mk.injEq] at h
    exact Prod.ext ((strictMono_heightSqueeze (by norm_num)).injective h.1)
      (hginj (holePushes_injOn ⟨hgU _, hgne p hp⟩ ⟨hgU _, hgne q hq⟩ h.2))
  · obtain ⟨-, hr, hh⟩ := holePushes_spec (hgU p.2) (hgne p hp)
    rw [hS]
    refine mem_flatYDomain ?_ hr hh
    have := abs_heightSqueeze_le (r := 9 / 20) (by norm_num) p.1
    show |heightSqueeze (9 / 20) p.1| < 1
    linarith
  · rintro p ⟨hh, hmem, hfar⟩
    rw [hS, hgK hmem, heightSqueeze_of_abs_le (by norm_num) hh.le, holePushes, id_eq,
      holePush_of_le (hfar 0), holePush_of_le (hfar 1), holePush_of_le (hfar 2), id_eq]

/-! ### What the squeeze fixes -/

theorem norm_sq_eq (c : ℂ) : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The solid tori of the flat Y-clasper are fixed. -/
theorem flatYTubeRegion_subset : flatYTubeRegion ⊆ flatYCore := by
  rintro p ⟨hh, k, hk⟩
  have e1 : ‖p.2 - slotDir k‖ = ‖seen k p.2 - 1‖ := by rw [norm_seen_sub, one_mul]
  rw [e1, ← norm_seen_sub, abs_lt, abs_lt] at hk
  have hfar : ∀ s : ℝ, 1 ≤ s → ‖p.2 - (s : ℂ) * slotDir k‖ < 53 / 25 →
      ∀ i, k ≠ i → 1 / 2 ≤ ‖p.2 - hole i‖ := fun s hs h i hi => by
    have := lt_norm_sub_of_ne hi s (26 / 5) p.2
    norm_num [hole] at this ⊢
    linarith
  have h1 := norm_sq_eq (seen k p.2 - 1)
  have h2 := norm_sq_eq (seen k p.2 - 21 / 5)
  have r2 := abs_le.1 (Complex.abs_re_le_norm (seen k p.2 - 21 / 5))
  have r1 := abs_le.1 (Complex.abs_re_le_norm (seen k p.2 - 1))
  have i1 := abs_le.1 (Complex.abs_im_le_norm (seen k p.2 - 1))
  have i2 := abs_le.1 (Complex.abs_im_le_norm (seen k p.2 - 21 / 5))
  norm_num at h1 h2 r1 r2 i1 i2
  refine ⟨hh, ?_, fun i => ?_⟩
  · by_cases hx : 0 ≤ (seen k p.2).re ∧ (seen k p.2).re ≤ 16 / 5
    · refine Or.inr (mem_iUnion.2 ⟨k, Or.inl ⟨hx.1, hx.2, abs_le.2 ?_⟩⟩)
      rcases hk with hk | hk <;> constructor <;> linarith
    · rcases hk with hk | hk
      · refine Or.inl (mem_closedBall_zero_iff.2 (le_of_sq_le_sq ?_ (by norm_num)))
        rw [← norm_seen k, norm_sq_eq]
        have hx' : (seen k p.2).re ≤ 0 := by
          by_contra h
          exact hx ⟨by linarith, by linarith⟩
        nlinarith [norm_nonneg (seen k p.2 - 1)]
      · have hx' : 16 / 5 ≤ (seen k p.2).re := by
          by_contra h
          exact hx ⟨by linarith, by linarith⟩
        refine Or.inr (mem_iUnion.2 ⟨k, Or.inr ⟨hx', le_of_sq_le_sq ?_ (by norm_num)⟩⟩)
        rw [hole, ← norm_seen_sub, norm_sq_eq]
        norm_num
        nlinarith [norm_nonneg (seen k p.2 - 21 / 5)]
  · by_cases hi : k = i
    · subst hi
      rw [hole, ← norm_seen_sub]
      rcases hk with hk | hk
      · have h := norm_sub_norm_le (21 / 5 : ℂ) (seen k p.2 - 1)
        rw [← norm_neg (21 / 5 - (seen k p.2 - 1)),
          show -(21 / 5 - (seen k p.2 - 1)) = seen k p.2 - 26 / 5 by ring] at h
        norm_num at h
        linarith
      · have h := norm_sub_norm_le (seen k p.2 - 21 / 5) 1
        rw [show seen k p.2 - 21 / 5 - 1 = seen k p.2 - 26 / 5 by ring] at h
        norm_num at h
        linarith
    · rcases hk with hk | hk
      · refine hfar 1 le_rfl ?_ i hi
        rw [← norm_seen_sub]
        norm_num
        linarith
      · refine hfar (21 / 5) (by norm_num) ?_ i hi
        rw [← norm_seen_sub]
        norm_num
        linarith

/-- The node of the flat Y-clasper is fixed. -/
theorem stdDisc_subset : stdDisc ⊆ flatYCore := by
  rintro p ⟨h1, h2, -⟩
  refine ⟨by rw [h1]; norm_num, Or.inl (mem_closedBall_zero_iff.2 h2), fun k => ?_⟩
  have h := norm_sub_norm_le (hole k) p.2
  rw [norm_sub_rev, hole, norm_mul, norm_slotDir] at h
  norm_num at h
  rw [hole]
  linarith

/-- The edges of the flat Y-clasper are fixed. -/
theorem slotRot_image_stdBand_subset (k : Fin 3) : slotRot k '' stdBand ⊆ flatYCore := by
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
  have hs : seen k (slotRot k p).2 = p.2 := seen_slotDir_mul k p.2
  refine ⟨by rw [slotRot, h1]; norm_num, Or.inr (mem_iUnion.2 ⟨k, Or.inl ?_⟩), fun i => ?_⟩
  · rw [mem_ofPred_eq, hs]
    exact ⟨by linarith, h3, by linarith⟩
  · by_cases hi : k = i
    · subst hi
      rw [hole, ← norm_seen_sub, hs]
      have h := Complex.abs_re_le_norm (p.2 - 26 / 5)
      norm_num at h
      have := neg_le_abs (p.2.re - 26 / 5)
      linarith
    · have h := lt_norm_sub_of_ne hi (13 / 5) (26 / 5) (slotRot k p).2
      rw [← norm_seen_sub, hs] at h
      have h5 := norm_sq_eq (p.2 - (13 / 5 : ℝ))
      norm_num at h5 h
      rw [abs_le] at h4
      have h6 : ‖p.2 - 13 / 5‖ ≤ 3 := le_of_sq_le_sq (by nlinarith) (by norm_num)
      rw [hole]
      linarith

/-- The leaves of the flat Y-clasper are fixed. -/
theorem image_stdAnnulus_subset (k : Fin 3) :
    (fun p => slotRot k (stdFlip false p)) '' stdAnnulus ⊆ flatYCore := by
  rintro _ ⟨p, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
  have hs : seen k (slotRot k (stdFlip false p)).2 = 26 / 5 - p.2 := by
    show seen k (slotDir k * _) = _
    rw [seen_slotDir_mul]
    simp [stdFlip]
  have hn : ‖(slotRot k (stdFlip false p)).2 - hole k‖ = ‖p.2‖ := by
    rw [hole, ← norm_seen_sub, hs, ← norm_neg p.2]
    congr 1
    ring
  refine ⟨by simp [slotRot, stdFlip, h1], Or.inr (mem_iUnion.2 ⟨k, Or.inr ?_⟩), fun i => ?_⟩
  · have h0 := h3 0
    rw [slotDir_zero, map_one, one_mul] at h0
    refine ⟨?_, hn.trans_le h2⟩
    rw [hs]
    norm_num
    linarith
  · by_cases hi : k = i
    · subst hi
      rw [hn]
      exact h4
    · have h := lt_norm_sub_of_ne hi (26 / 5) (26 / 5) (slotRot k (stdFlip false p)).2
      norm_num at h
      rw [hole] at hn ⊢
      linarith

end Published.Links.YGraph
