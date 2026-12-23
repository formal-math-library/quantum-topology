/-
The marked points of the discs of a drawing.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Nearby
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureMap

/-!
# The marked points of the discs of a drawing

The number of strands on the left is computed on the rays from a vertex, and so for the points at
which a drawing meets the circles about its vertices.

## Main definitions

* `FurtherNotions.PlanarIsotopy.gapDir`: the direction of an interval.

## Main results

* `FurtherNotions.PlanarIsotopy.IsVertexAt.mem_of_mark`,
  `FurtherNotions.PlanarIsotopy.IsVertexAt.notMem_of_gap`: the points near the vertex on a ray.
* `FurtherNotions.PlanarIsotopy.IsVertexAt.leftCount_mark`,
  `FurtherNotions.PlanarIsotopy.IsVertexAt.leftCount_gap`: the number of strands on their left.
* `FurtherNotions.PlanarIsotopy.IsVertexAt.eventually_below`: the points below the vertex.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.ncard_inter_sphere`,
  `FurtherNotions.PlanarIsotopy.IsRoundDrawing.ncard_inter_unit_sphere`: the number of marked points.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.gapDir_spec`,
  `FurtherNotions.PlanarIsotopy.IsRoundDrawing.exists_gap`: points between them.
-/

open Set Metric Filter Topology ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Rays from a vertex

Between two neighbouring marked points of a disc one leaves its vertex in the direction of an
interval of the disc. On such a ray, as on the rays to the marked points, the number of strands on
the left is known near the vertex. -/

section VertexRays

variable {S : Set ℂ} {q : ℂ} {n m : ℕ} {r : ℝ}

/-- The direction of the interval number `m` of a disc with `n` marked points, between the marked
points `m - 1` and `m`. -/
def gapDir (n m : ℕ) : ℂ :=
  dir ((m + 1 / 2) / (n + 1))

/-- The direction of an interval is one of the upward directions, with a number between `0` and
`1`. -/
theorem gap_mem (hm : m ≤ n) :
    0 ≤ ((m : ℝ) + 1 / 2) / (n + 1) ∧ ((m : ℝ) + 1 / 2) / (n + 1) ≤ 1 := by
  have h : (m : ℝ) ≤ n := by exact_mod_cast hm
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The larger the number of an upward direction, the further it leans to the right. -/
theorem strictMonoOn_dir_slope : StrictMonoOn (fun s => (dir s).re / (dir s).im) (Icc 0 1) :=
  fun _ hs _ ht hst => dir_slope_lt hs.1 hst ht.2

/-- A ray from a point upwards. -/
theorem tendsto_ray (q : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun u : ℝ => (q.re + u * (dir s).re, q.im + u * (dir s).im)) (𝓝[>] 0)
      (𝓝 q.re ×ˢ 𝓝[>] q.im) := by
  have h1 : Tendsto (fun u : ℝ => q.re + u * (dir s).re) (𝓝[>] 0) (𝓝 q.re) := by
    have : Continuous fun u : ℝ => q.re + u * (dir s).re := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => q.im + u * (dir s).im) (𝓝[>] 0) (𝓝 q.im) := by
    have : Continuous fun u : ℝ => q.im + u * (dir s).im := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h1.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have := mul_pos (mem_Ioi.1 hu) (dir_im_pos hs.1 hs.2)
  rw [mem_Ioi]
  linarith

/-- The coordinates of the points on a ray. -/
theorem ray_eq (q : ℂ) (u s : ℝ) :
    q + u * dir s = ⟨q.re + u * (dir s).re, q.im + u * (dir s).im⟩ := by
  apply Complex.ext <;> simp

namespace IsVertexAt

variable (h : IsVertexAt n S q)
include h

/-- Near the vertex the set consists of the rays to the marked points. -/
theorem eventually_ray {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, q + u * dir s ∈ S ↔ ∃ j < n, ((j : ℝ) + 1) / (n + 1) = s := by
  filter_upwards [(tendsto_ray q hs).eventually h.hasLegs_above.mem_iff, self_mem_nhdsWithin]
    with u hu hu0
  rw [ray_eq, hu]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have h1 := dir_im_pos hs.1 hs.2
  rw [markDir_eq, add_sub_cancel_left, add_right_inj, mul_assoc, mul_right_inj' (ne_of_gt hu0),
    mul_comm (dir s).im, ← div_eq_iff h1.ne']
  exact ⟨fun h2 => (strictMonoOn_dir_slope.injOn hs (mark_mem hj) h2).symm, fun h2 => by rw [h2]⟩

/-- The points on the ray to a marked point. -/
theorem mem_of_mark {j : ℕ} (hj : j < n) : ∀ᶠ u : ℝ in 𝓝[>] 0, q + u * markDir n j ∈ S := by
  filter_upwards [h.eventually_ray (mark_mem hj)] with u hu
  exact hu.2 ⟨j, hj, rfl⟩

/-- The points on the ray to an interval. -/
theorem notMem_of_gap (hm : m ≤ n) : ∀ᶠ u : ℝ in 𝓝[>] 0, q + u * gapDir n m ∉ S := by
  filter_upwards [h.eventually_ray (gap_mem hm)] with u hu
  rw [gapDir, hu]
  rintro ⟨j, -, h1⟩
  rw [div_left_inj' (by positivity)] at h1
  have h2 : 2 * (j : ℝ) + 2 = 2 * m + 1 := by linarith
  have h3 : 2 * j + 2 = 2 * m + 1 := by exact_mod_cast h2
  omega

variable (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r) (hq : q ∈ S) (hfin : (row S q.im).Finite)
  (hreg : ∀ a ∈ row S q.im, a ≠ q.re → IsRegularAt S ⟨a, q.im⟩)
include hS hr hq hfin hreg

/-- The number of points on the left of a ray. -/
theorem leftCount_ray {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∀ᶠ u : ℝ in 𝓝[>] 0,
    leftCount S (q + u * dir s) =
      leftCount S q + {j : ℕ | j < n ∧ ((j : ℝ) + 1) / (n + 1) < s}.ncard := by
  filter_upwards [(tendsto_ray q hs).eventually (eventually_leftCount_event hS hr nhdsWithin_le_nhds
    hfin h.hasLegs_above hreg hq), self_mem_nhdsWithin] with u hu hu0
  rw [ray_eq, hu]
  congr 2
  ext j
  refine and_congr_right fun hj => ?_
  have h1 := dir_im_pos hs.1 hs.2
  rw [markDir_eq, add_sub_cancel_left, add_lt_add_iff_left, mul_assoc, mul_lt_mul_iff_right₀ hu0,
    ← lt_div_iff₀' h1]
  exact strictMonoOn_dir_slope.lt_iff_lt (mark_mem hj) hs

/-- Close to the vertex, the points on the ray to the marked point `j` have `j` more points on their
left than the vertex. -/
theorem leftCount_mark {j : ℕ} (hj : j < n) : ∀ᶠ u : ℝ in 𝓝[>] 0,
    leftCount S (q + u * markDir n j) = leftCount S q + j := by
  filter_upwards [h.leftCount_ray hS hr hq hfin hreg (mark_mem hj)] with u hu
  have h2 : {i : ℕ | i < n ∧ ((i : ℝ) + 1) / (n + 1) < ((j : ℝ) + 1) / (n + 1)} = {i | i < j} := by
    ext i
    have h1 : ((i : ℝ) + 1) / (n + 1) < ((j : ℝ) + 1) / (n + 1) ↔ i < j := by
      rw [div_lt_div_iff_of_pos_right (by positivity), add_lt_add_iff_right, Nat.cast_lt]
    exact (and_congr_right fun _ => h1).trans (and_iff_right_of_imp fun h2 => h2.trans hj)
  rw [markDir_eq, hu, h2, ncard_lt]

/-- Close to the vertex, the points in the direction of the interval `m` have `m` more points on
their left than the vertex. -/
theorem leftCount_gap (hm : m ≤ n) : ∀ᶠ u : ℝ in 𝓝[>] 0,
    leftCount S (q + u * gapDir n m) = leftCount S q + m := by
  filter_upwards [h.leftCount_ray hS hr hq hfin hreg (gap_mem hm)] with u hu
  have h2 : {i : ℕ | i < n ∧ ((i : ℝ) + 1) / (n + 1) < ((m : ℝ) + 1 / 2) / (n + 1)} =
      {i | i < m} := by
    ext i
    have h1 : ((i : ℝ) + 1) / (n + 1) < ((m : ℝ) + 1 / 2) / (n + 1) ↔ i < m := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      constructor
      · intro h2
        have h3 : (i : ℝ) < m := by linarith
        exact_mod_cast h3
      · intro h2
        have h3 : (i : ℝ) + 1 ≤ m := by exact_mod_cast h2
        linarith
    exact (and_congr_right fun _ => h1).trans (and_iff_right_of_imp fun h2 => h2.trans_le hm)
  rw [gapDir, hu, h2, ncard_lt]

/-- The points below a vertex. -/
theorem eventually_below : ∀ᶠ u : ℝ in 𝓝[>] 0, q - u * Complex.I ∉ S ∧
    leftCount S (q - u * Complex.I) = leftCount S q := by
  have ht : Tendsto (fun u : ℝ => (q.re, q.im - u)) (𝓝[>] 0) (𝓝 q.re ×ˢ 𝓝[<] q.im) := by
    have h2 : Tendsto (fun u : ℝ => q.im - u) (𝓝[>] 0) (𝓝 q.im) := by
      have : Continuous fun u : ℝ => q.im - u := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_const_nhds.prodMk
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_Ioi] at hu
    rw [mem_Iio]
    linarith
  have hlegs := h.hasLegs_below fun _ _ => 0
  filter_upwards [ht.eventually hlegs.mem_iff, ht.eventually (eventually_leftCount_event hS hr
    nhdsWithin_le_nhds hfin hlegs hreg hq)] with u hu hu'
  have h1 : q - u * Complex.I = ⟨q.re, q.im - u⟩ := by apply Complex.ext <;> simp
  rw [h1, hu, hu', Nat.add_eq_left, ncard_eq_zero ((finite_lt_nat 0).subset fun j hj => hj.1),
    eq_empty_iff_forall_notMem]
  exact ⟨fun ⟨j, hj, _⟩ => Nat.not_lt_zero j hj, fun j hj => Nat.not_lt_zero j hj.1⟩

end IsVertexAt

end VertexRays

/-! ### Points of a drawing on the boundary circles

A drawing meets the boundary circle of a disc in its marked points, all of them on the upper half of
the circle. Every number of them is on the left of some point of this half. -/

section DiscMarks

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S M : Set ℂ} {n m : ℕ} {f : ℝ → ℂ}

/-- Points `f ((j + 1) / (n + 1))` on a curve from the left to the right. -/
theorem ncard_of_strictMonoOn (hf : StrictMonoOn (fun s => (f s).re) (Icc 0 1))
    (hM : ∀ z, z ∈ M ↔ ∃ j < n, f ((j + 1) / (n + 1)) = z) : M.ncard = n ∧
      ∀ m ≤ n, f ((m + 1 / 2) / (n + 1)) ∉ M ∧
        {a ∈ M | a.re < (f ((m + 1 / 2) / (n + 1))).re}.ncard = m := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hinj : InjOn (fun j : ℕ => f ((j + 1) / (n + 1))) (Iio n) := fun i hi j hj hij => by
    have h1 := hf.injOn (mark_mem hi) (mark_mem hj) (congrArg Complex.re hij)
    rw [div_left_inj' hn.ne'] at h1
    exact_mod_cast add_right_cancel h1
  have hM' : M = (fun j : ℕ => f ((j + 1) / (n + 1))) '' Iio n := ext hM
  have hcard : ∀ k ≤ n, ((fun j : ℕ => f ((j + 1) / (n + 1))) '' Iio k).ncard = k := fun k hk => by
    rw [(hinj.mono (Iio_subset_Iio hk)).ncard_image, ← Finset.coe_Iio, ncard_coe_finset,
      Nat.card_Iio]
  have hlt : ∀ m ≤ n, ∀ j < n, (f ((j + 1) / (n + 1))).re < (f ((m + 1 / 2) / (n + 1))).re ↔
      j < m := fun m hm j hj => by
    rw [hf.lt_iff_lt (mark_mem hj) (gap_mem hm), div_lt_div_iff_of_pos_right hn]
    constructor
    · intro h
      have h1 : (j : ℝ) < m := by linarith
      exact_mod_cast h1
    · intro h
      have h1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith
  refine ⟨hM' ▸ hcard n le_rfl, fun m hm => ⟨fun hmem => ?_, ?_⟩⟩
  · obtain ⟨j, hj, h1⟩ := (hM _).1 hmem
    have h2 := hf.injOn (mark_mem hj) (gap_mem hm) (congrArg Complex.re h1)
    rw [div_left_inj' hn.ne'] at h2
    have h3 : 2 * (j : ℝ) + 2 = 2 * m + 1 := by linarith
    have h4 : 2 * j + 2 = 2 * m + 1 := by exact_mod_cast h3
    omega
  · refine (congrArg ncard (ext fun a => ?_)).trans (hcard m hm)
    constructor
    · rintro ⟨ha, ham⟩
      obtain ⟨j, hj, rfl⟩ := (hM a).1 ha
      exact ⟨j, (hlt m hm j hj).1 ham, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hM _).2 ⟨j, hj.trans_le hm, rfl⟩, (hlt m hm j (hj.trans_le hm)).2 hj⟩

/-- The directions upwards go from the left to the right. -/
theorem strictMonoOn_dir_re : StrictMonoOn (fun s => (dir s).re) (Icc 0 1) := by
  intro s hs t ht hst
  have hpi := Real.pi_pos
  simp only [dir_re]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [ht.2]) (by nlinarith [hs.1])
    (by nlinarith)

namespace IsRoundDrawing

variable (h : IsRoundDrawing T v ρ S)
include h

/-- The marked points of the disc of a vertex. -/
theorem mem_inter_sphere_iff {i : ι} {z : ℂ} : z ∈ S ∩ sphere (v i) (ρ i) ↔
    ∃ j < 2 * (X i).2, v i + ρ i * dir ((j + 1) / ((2 * (X i).2 : ℕ) + 1)) = z := by
  have hdir : ∀ s, dir s ∈ sphere (0 : ℂ) 1 := fun s => by
    rw [mem_sphere_zero_iff_norm, dir, Complex.norm_exp_ofReal_mul_I]
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨u, rfl, -⟩ := IsSameDisc.exists_eq (h.pos i) (v i) z
    have hu := (IsSameDisc.mem_sphere_iff (h.pos i)).1 hz'
    rcases (h.add_mul_mem_iff i hu).1 hz with rfl | ⟨j, hj, t, ht, rfl⟩
    · simp at hu
    · refine ⟨j, hj, ?_⟩
      rw [markDir_eq, mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.1 (hdir _),
        Complex.norm_real, Real.norm_of_nonneg ht, mul_one] at hu
      rw [hu, Complex.ofReal_one, one_mul, markDir_eq]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(h.add_mul_mem_iff i (hdir _)).2 (Or.inr ⟨j, hj, 1, zero_le_one, ?_⟩),
      (IsSameDisc.mem_sphere_iff (h.pos i)).2 (hdir _)⟩
    rw [Complex.ofReal_one, one_mul, markDir_eq]

/-- A drawing meets the circle about a vertex in as many points as the disc has marked points, and
`m` of them are on the left of the interval number `m`. -/
private theorem ncard_aux (i : ι) : (S ∩ sphere (v i) (ρ i)).ncard = 2 * (X i).2 ∧
    ∀ m ≤ 2 * (X i).2, v i + ρ i * gapDir (2 * (X i).2) m ∉ S ∩ sphere (v i) (ρ i) ∧
      {a ∈ S ∩ sphere (v i) (ρ i) | a.re < (v i + ρ i * gapDir (2 * (X i).2) m).re}.ncard = m :=
  ncard_of_strictMonoOn (f := fun s => v i + ρ i * dir s) (fun s hs t ht hst => by
    have h1 := mul_lt_mul_of_pos_left (strictMonoOn_dir_re hs ht hst) (h.pos i)
    simpa using h1) fun z => h.mem_inter_sphere_iff

/-- The number of marked points of the disc of a vertex. -/
theorem ncard_inter_sphere (i : ι) : (S ∩ sphere (v i) (ρ i)).ncard = 2 * (X i).2 :=
  (h.ncard_aux i).1

/-- A point of the boundary circle of the disc of a vertex with `m` marked points on its left. -/
theorem gapDir_spec {i : ι} (hm : m ≤ 2 * (X i).2) :
    v i + ρ i * gapDir (2 * (X i).2) m ∈ sphere (v i) (ρ i) \ S ∧
      (v i).im < (v i + ρ i * gapDir (2 * (X i).2) m).im ∧
      {a ∈ S ∩ sphere (v i) (ρ i) | a.re < (v i + ρ i * gapDir (2 * (X i).2) m).re}.ncard = m := by
  have h1 : v i + ρ i * gapDir (2 * (X i).2) m ∈ sphere (v i) (ρ i) := by
    rw [IsSameDisc.mem_sphere_iff (h.pos i), mem_sphere_zero_iff_norm, gapDir, dir,
      Complex.norm_exp_ofReal_mul_I]
  obtain ⟨h2, h3⟩ := (h.ncard_aux i).2 m hm
  refine ⟨⟨h1, fun h4 => h2 ⟨h4, h1⟩⟩, ?_, h3⟩
  have h4 := mul_pos (h.pos i) (dir_im_pos (gap_mem hm).1 (gap_mem hm).2)
  rw [Complex.add_im, Complex.im_ofReal_mul]
  exact lt_add_of_pos_right _ h4

/-- A drawing meets the unit circle in as many points as it has ends. For every `m` up to this
number some point of the upper half has `m` of them, and `m` strings at every height from one half
on, on its left. -/
private theorem ncard_unit_aux : (S ∩ sphere 0 1).ncard = 2 * Y.2 ∧ ∀ m ≤ 2 * Y.2,
    ∃ z ∈ sphere (0 : ℂ) 1, z ∉ S ∧ 1 / 2 < z.im ∧ {a ∈ S ∩ sphere 0 1 | a.re < z.re}.ncard = m ∧
      ∀ y : ℝ, 1 / 2 ≤ y → leftCount S ⟨z.re, y⟩ = m := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, ∀ s, f s = ⟨s - 1 / 2, √(1 - (s - 1 / 2) ^ 2)⟩ := ⟨_, fun _ => rfl⟩
  have hfre (s : ℝ) : (f s).re = s - 1 / 2 := by rw [hf]
  have hfim (s : ℝ) : (f s).im = √(1 - (s - 1 / 2) ^ 2) := by rw [hf]
  have hnorm (z : ℂ) : z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply, one_pow, sq, sq]
  have him : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ sphere (0 : ℂ) 1 ∧ 1 / 2 < (f s).im := fun s hs => by
    have h1 : (1 / 2) ^ 2 < 1 - (s - 1 / 2) ^ 2 := by nlinarith [hs.1, hs.2]
    rw [hnorm, hfre, hfim, Real.sq_sqrt (by linarith)]
    exact ⟨by ring, Real.lt_sqrt_of_sq_lt h1⟩
  have hmem (z : ℂ) : z ∈ S ∩ sphere 0 1 ↔
      ∃ j < 2 * Y.2, f ((j + 1) / ((2 * Y.2 : ℕ) + 1)) = z := by
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨h1, j, hj, h2⟩ := (h.mem_iff_of_mem_sphere hz').1 hz
      refine ⟨j, hj, Complex.ext (by rw [hfre, h2]) ?_⟩
      rw [hfim, ← h2, ← (hnorm z).1 hz', add_sub_cancel_left, Real.sqrt_sq (by linarith)]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := him _ (mark_mem hj)
      exact ⟨(h.mem_iff_of_mem_sphere h1).2 ⟨h2.le, j, hj, hfre _⟩, h1⟩
  have hmono : ∀ {g : ℝ → ℂ}, (∀ s, (g s).re = s - 1 / 2) →
      StrictMonoOn (fun s => (g s).re) (Icc 0 1) := fun hg s _ t _ hst => by
    simp only [hg]
    linarith
  obtain ⟨h1, h2⟩ := ncard_of_strictMonoOn (hmono hfre) hmem
  refine ⟨h1, fun m hm => ⟨_, (him _ (gap_mem hm)).1, fun h3 => (h2 m hm).1
    ⟨h3, (him _ (gap_mem hm)).1⟩, (him _ (gap_mem hm)).2, (h2 m hm).2, fun y hy => ?_⟩⟩
  have h3 := (ncard_of_strictMonoOn (M := {w ∈ S | w.im = y}) (f := fun s => ⟨s - 1 / 2, y⟩)
    (hmono fun _ => rfl) fun z => ?_).2 m hm
  · rw [leftCount, hfre]
    simpa [and_assoc] using h3.2
  · constructor
    · rintro ⟨hz, rfl⟩
      obtain ⟨j, hj, h4⟩ := (h.isDrawing.above z hy).1 hz
      exact ⟨j, hj, Complex.ext h4.symm rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(h.isDrawing.above _ hy).2 ⟨j, hj, rfl⟩, rfl⟩

/-- The number of marked points of the unit disc. -/
theorem ncard_inter_unit_sphere : (S ∩ sphere 0 1).ncard = 2 * Y.2 :=
  h.ncard_unit_aux.1

/-- A point of the unit circle with `m` marked points on its left. It has as many strings on its
left as the points above and below it that are not in the box of the drawing. -/
theorem exists_gap (hm : m ≤ 2 * Y.2) :
    ∃ z ∈ sphere (0 : ℂ) 1, z ∉ S ∧ 1 / 2 < z.im ∧ {a ∈ S ∩ sphere 0 1 | a.re < z.re}.ncard = m ∧
      ∀ y : ℝ, 1 / 2 ≤ y → leftCount S ⟨z.re, y⟩ = m :=
  h.ncard_unit_aux.2 m hm

end IsRoundDrawing

end DiscMarks

end FurtherNotions.PlanarIsotopy
