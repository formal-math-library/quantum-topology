import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.PlanarSubset
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ConfigurationTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelRelations

/-!
# The sphere with four holes of the lantern on the standard surface

The part of the upper sheet over the disc of radius `19 / 4` about the middle of the first three
holes is a sphere with four holes, bounded by their rims and by a circle isotopic to the one round
the three holes.  The circles round two neighbouring ones of them, and the image of one by the
half turn that exchanges the first two holes, cut it into two pairs of pants.

## Main definitions

* `FurtherProofs.DInvariant.Canon.StandardSurface.lanternRegion`,
  `FurtherProofs.DInvariant.Canon.StandardSurface.lanternRim`: the part and its fourth boundary
  circle.

## Main results

* `FurtherProofs.DInvariant.Canon.StandardSurface.isLanternPiece_lanternRegion`
* `FurtherProofs.DInvariant.Canon.StandardSurface.isPantsCut_roundCircle`,
  `FurtherProofs.DInvariant.Canon.StandardSurface.isPantsCut_skipCurve` -/

noncomputable section

open Set Metric Topology Filter Function

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open HandlebodyProfile RegularFunction

variable {g i : ℕ}

/-- The middle of an annular band is isotopic to each circle parallel to it. -/
theorem isotopic_bandCore_level {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) (s : ℝ) :
    _root_.Surface.IsotopicWithCompactSupport (range fun x : ℝ => e (x, 0))
      (range fun x : ℝ => e (x, s)) := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  obtain ⟨h, hc, h0, ⟨K, hK, hsupp⟩, h1⟩ := _root_.Surface.exists_cutoff_translation (0 : ℝ) s
  have hlevel : ∀ r : ℝ, b '' {z | z.2 = r} = range fun x : ℝ => e (x, r) := fun r => by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) (range_subset_iff.2 fun x => ?_)
    · refine ⟨Complex.arg (z.1 : ℂ) / (2 * π), ?_⟩
      show e _ = b z
      rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg, ← show z.2 = r from hz]
    · exact ⟨_, show ((Circle.exp (2 * π * x), r) : Circle × ℝ).2 = r from rfl, hbe x r⟩
  have hiso : _root_.Surface.IsotopicWithCompactSupport {z : Circle × ℝ | z.2 = 0}
      ((Homeomorph.refl Circle).prodCongr (h 1) '' {z | z.2 = 0}) :=
    _root_.Surface.IsotopicWithCompactSupport.of_family
      (fun t => (Homeomorph.refl Circle).prodCongr (h t))
      ((continuous_fst.comp continuous_snd).prodMk
        (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      (by ext p <;> simp [h0]) (isCompact_univ.prod hK)
      (fun t p hp => Prod.ext rfl (hsupp t p.2 fun hpK => hp ⟨mem_univ _, hpK⟩)) _
  have himage : (Homeomorph.refl Circle).prodCongr (h 1) '' {z | z.2 = 0} =
      {z : Circle × ℝ | z.2 = s} := by
    have h10 : h 1 0 = s := (h1 0 (by simp)).trans (zero_add s)
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun z hz => ⟨(z.1, 0), rfl, ?_⟩
    · show h 1 z.2 = s
      rw [show z.2 = 0 from hz, h10]
    · exact Prod.ext rfl (h10.trans (show z.2 = s from hz).symm)
  have := hiso.image_of_isOpenEmbedding hb
  rwa [himage, hlevel, hlevel] at this

variable (g) in
/-- The points of the upper sheet over a set of the plane. -/
def upperOver (Q : Set (ℝ × ℝ)) : Set (Surface g) := {p | 0 ≤ incl p 2 ∧ plane p ∈ Q}

/-- The upper sheet over a closed set is closed. -/
theorem isClosed_upperOver {Q : Set (ℝ × ℝ)} (hQ : IsClosed Q) : IsClosed (upperOver g Q) :=
  (isClosed_le continuous_const
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp isEmbedding_incl.continuous)).inter
    (hQ.preimage continuous_plane)

/-- The upper sheet over a set is homeomorphic to what the planar domain has of the set. -/
theorem nonempty_homeomorph_upperOver (Q : Set (ℝ × ℝ)) :
    Nonempty (↥(upperOver g Q) ≃ₜ
      ↥{w : EuclideanSpace ℝ (Fin 2) | (w 0, w 1) ∈ Q ∧ InRegion g (w 0, w 1)}) := by
  set R := {w : EuclideanSpace ℝ (Fin 2) | (w 0, w 1) ∈ Q ∧ InRegion g (w 0, w 1)}
  have hplane : ∀ w : R, plane (lift g true (w.1 0, w.1 1)) = (w.1 0, w.1 1) := fun w => by
    simp [plane, incl_lift true w.2.2]
  refine ⟨
    { toFun := fun p => ⟨!₂[(plane p.1).1, (plane p.1).2],
        by simpa using p.2.2, by simpa using inRegion_plane p.1⟩
      invFun := fun w => ⟨lift g true (w.1 0, w.1 1),
        by simp [incl_lift true w.2.2, sign, Real.sqrt_nonneg], by simpa [hplane] using w.2.1⟩
      left_inv := fun p => Subtype.ext ?_
      right_inv := fun w => Subtype.ext ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · simpa using lift_plane (b := true) (p := p.1) (by simpa [sign] using p.2.1)
  · ext l
    fin_cases l <;> simp [hplane]
  · have hc : Continuous fun p : upperOver g Q => plane p.1 :=
      continuous_plane.comp continuous_subtype_val
    fun_prop
  · exact (continuous_lift true (f := fun w : R => (w.1 0, w.1 1)) (by fun_prop)
      fun w => w.2.2).subtype_mk _

/-- A closed disc of the plane without open discs has the type of the unit one. -/
theorem isOfType_disc_diff_balls {k : ℕ} (C : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (c : Fin k → EuclideanSpace ℝ (Fin 2)) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, dist (c i) C + r i < R)
    (hdisj : Pairwise fun i j => r i + r j < dist (c i) (c j)) :
    _root_.Surface.IsOfType ↥(closedBall C R \ ⋃ i, ball (c i) (r i)) 0 (k + 1) 0 := by
  set c' : Fin k → EuclideanSpace ℝ (Fin 2) := fun i => R⁻¹ • (c i - C)
  set r' : Fin k → ℝ := fun i => r i / R
  set T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft C)
  have hT : ∀ x, T x = C + R • x := fun x => rfl
  have hd : ∀ x y, dist (T x) (T y) = R * dist x y := fun x y => by
    rw [hT, hT, dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le]
  have hc : ∀ i, T (c' i) = c i := fun i => by
    rw [hT, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have h0 : T 0 = C := by rw [hT, smul_zero, add_zero]
  have hr' : ∀ i, R * r' i = r i := fun i => mul_div_cancel₀ _ hR.ne'
  have key := _root_.Surface.isOfType_closedBall_diff_balls c' r' (fun i => div_pos (hr i) hR)
    (fun i => closedBall_subset_ball' ?_) (fun i j hij => closedBall_disjoint_closedBall ?_)
  · refine key.of_homeomorph ((T.image _).trans (Homeomorph.setCongr ?_))
    rw [T.image_eq_preimage_symm]
    ext x
    obtain ⟨x, rfl⟩ := T.surjective x
    simp only [mem_preimage, Homeomorph.symm_apply_apply, Set.mem_sdiff, mem_closedBall,
      mem_iUnion, mem_ball, ← h0, ← hc, hd, ← hr']
    simp [mul_lt_mul_iff_right₀ hR, mul_le_iff_le_one_right hR]
  · have := hd (c' i) 0
    rw [hc, h0] at this
    nlinarith [hsub i, hr' i]
  · have := hd (c' i) (c' j)
    rw [hc, hc] at this
    nlinarith [hdisj hij, hr' i, hr' j]

/-- A point of the axis of the plane. -/
@[reducible] def axisDot (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, 0]

/-- Points within a distance of a point of the axis. -/
theorem mem_closedBall_axisDot {w : EuclideanSpace ℝ (Fin 2)} {x r : ℝ} (hr : 0 ≤ r) :
    w ∈ closedBall (axisDot x) r ↔ (w 0 - x) ^ 2 + w 1 ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Points off a distance of a point of the axis. -/
theorem notMem_ball_axisDot {w : EuclideanSpace ℝ (Fin 2)} {x r : ℝ} (hr : 0 ≤ r) :
    w ∉ ball (axisDot x) r ↔ r ^ 2 ≤ (w 0 - x) ^ 2 + w 1 ^ 2 := by
  rw [mem_ball, not_lt, ← sq_le_sq₀ hr dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- The distance of points of the axis. -/
theorem dist_axisDot (x y : ℝ) : dist (axisDot x) (axisDot y) = |x - y| :=
  _root_.Surface.dist_axis_point x y

/-- The squared distance from the middle of the first three holes. -/
theorem sqDist_three (w : ℝ × ℝ) : sqDist 0 3 w = (w.1 - 6) ^ 2 + w.2 ^ 2 := by
  simp only [sqDist, centreBetween]
  norm_num

/-- The radius of the sphere with four holes. -/
theorem outerRadius_three : outerRadius 0 3 = 19 / 4 := by
  simp only [outerRadius, centreBetween]
  norm_num

/-- Near the first three holes only these bound the planar domain. -/
theorem inRegion_iff_of_near (hg : 3 ≤ g) {w : ℝ × ℝ}
    (hw : (w.1 - 6) ^ 2 + w.2 ^ 2 ≤ (19 / 4) ^ 2) :
    InRegion g w ↔ 1 ≤ (w.1 - 3) ^ 2 + w.2 ^ 2 ∧ 1 ≤ (w.1 - 6) ^ 2 + w.2 ^ 2 ∧
      1 ≤ (w.1 - 9) ^ 2 + w.2 ^ 2 := by
  constructor
  · intro h
    have h0 := h (some ⟨0, by omega⟩)
    have h1 := h (some ⟨1, by omega⟩)
    have h2 := h (some ⟨2, by omega⟩)
    simp [factor] at h0 h1 h2
    norm_num at h0 h1 h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ (_ | ⟨l, hl⟩)
    · have : (3 : ℝ) ≤ g := by exact_mod_cast hg
      simp [factor]
      nlinarith
    · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | rfl | h3
      · simp [factor]; exact h0
      · norm_num [factor]; exact h1
      · norm_num [factor]; exact h2
      · have : (3 : ℝ) ≤ l := by exact_mod_cast h3
        simp [factor]
        nlinarith

variable (g) in
/-- The part of the upper sheet over the disc about the first three holes. -/
def lanternRegion : Set (Surface g) :=
  upperOver g {w | sqDist 0 3 w ≤ outerRadius 0 3 ^ 2}

variable (g) in
/-- The fourth boundary circle of the sphere with four holes. -/
def lanternRim : Set (Surface g) :=
  upperOver g {w | sqDist 0 3 w = outerRadius 0 3 ^ 2}

/-- Near the first three holes the height vanishes on their rims only. -/
theorem exists_rimCircle_of_height_eq_zero (hg : 3 ≤ g) {p : Surface g} (hz : incl p 2 = 0)
    (hp : sqDist 0 3 (plane p) ≤ outerRadius 0 3 ^ 2) : ∃ k < 3, p ∈ rimCircle g k := by
  rw [sqDist_three, outerRadius_three] at hp
  obtain ⟨L, hL⟩ := (height_eq_zero_iff p).1 hz
  have hf := hL
  rcases L with _ | ⟨l, hl⟩
  · exfalso
    have : (3 : ℝ) ≤ g := by exact_mod_cast hg
    simp [factor] at hf
    simp [plane] at hp
    have hx : incl p 0 ≤ 43 / 4 := by nlinarith
    nlinarith
  · refine ⟨l, ?_, hz, by rw [show holeAt g l = some ⟨l, hl⟩ from dif_pos hl]; exact hL⟩
    by_contra h3
    have : (3 : ℝ) ≤ l := by exact_mod_cast not_lt.1 h3
    simp [factor] at hf
    simp [plane] at hp
    have hx : 3 * (l : ℝ) + 2 ≤ incl p 0 := by nlinarith
    nlinarith

/-- A rim seen from the middle of the first three holes. -/
theorem sqDist_le_of_mem_rimCircle (hg : 3 ≤ g) {k : ℕ} (hk : k < 3) {p : Surface g}
    (hp : p ∈ rimCircle g k) : sqDist 0 3 (plane p) < outerRadius 0 3 ^ 2 := by
  have hf := hp.2
  rw [show holeAt g k = some ⟨k, by omega⟩ from dif_pos _] at hf
  simp [factor] at hf
  rw [sqDist_three, outerRadius_three]
  simp only [plane]
  interval_cases k <;> norm_num at hf <;> nlinarith

/-- The radius of a round band at the middle of its outer half. -/
theorem roundRadius_half (i j : ℕ) : roundRadius i j (1 / 2) = outerRadius i j := by
  simp only [roundRadius, ringRadius_half.1, middleRadius, innerRadius, outerRadius]
  ring

/-- The region is closed. -/
theorem isClosed_lanternRegion : IsClosed (lanternRegion g) := by
  refine isClosed_upperOver (isClosed_le ?_ continuous_const)
  unfold sqDist
  fun_prop

/-- The fourth boundary circle is a circle of the band round the three holes. -/
theorem lanternRim_eq (hg : 3 ≤ g) :
    lanternRim g = range fun x : ℝ => holesBand g 0 3 (x, 1 / 2) := by
  refine Subset.antisymm (fun p ⟨hz, hp⟩ => ?_) (range_subset_iff.2 fun x => ⟨?_, ?_⟩)
  · have hR := outerRadius_three
    have hz' : 0 < incl p 2 := lt_of_le_of_ne hz fun h => by
      obtain ⟨k, hk, hrim⟩ := exists_rimCircle_of_height_eq_zero hg h.symm (le_of_eq hp)
      exact (sqDist_le_of_mem_rimCircle hg hk hrim).ne hp
    obtain ⟨⟨x, s⟩, rfl⟩ := mem_range_holesBand (g := g) (show 0 < 3 by norm_num) hz'
      (by rw [show sqDist 0 3 _ = _ from hp]
          nlinarith [radius_lt (show 0 < 3 by norm_num)]) (le_of_eq hp)
    have hs : roundRadius 0 3 s = roundRadius 0 3 (1 / 2) := by
      rw [roundRadius_half]
      refine (pow_left_inj₀ (roundRadius_mem (by norm_num) s).1.le (by rw [hR]; norm_num)
        two_ne_zero).1 ?_
      rw [← show sqDist 0 3 _ = _ from hp, plane_holesBand (by norm_num) hg, sqDist_roundPlane]
    exact ⟨x, by rw [strictMono_roundRadius.injective hs]⟩
  · simp [incl_holesBand (show 0 < 3 by norm_num) hg, Real.sqrt_nonneg]
  · show sqDist 0 3 _ = _
    rw [plane_holesBand (by norm_num) hg, sqDist_roundPlane]
    exact congrArg (· ^ 2) (roundRadius_half 0 3)

/-- The fourth boundary circle is isotopic to the circle round the three holes. -/
theorem isotopic_roundCircle_lanternRim (hg : 3 ≤ g) :
    _root_.Surface.IsotopicWithCompactSupport (roundCircle g 0 3) (lanternRim g) :=
  lanternRim_eq hg ▸ isotopic_bandCore_level (isAnnularBand_holesBand (by norm_num) hg) (1 / 2)

/-- The fourth boundary circle is a simple closed curve. -/
theorem isSimpleClosedCurve_lanternRim (hg : 3 ≤ g) :
    _root_.Surface.IsSimpleClosedCurve (lanternRim g) := by
  obtain ⟨G, -, -, -, h⟩ := isotopic_roundCircle_lanternRim hg
  exact h ▸ (isSimpleClosedCurve_roundCircle (by norm_num) hg).image (G 1).isEmbedding

/-- Off its boundary circles the region is open. -/
theorem mem_interior_lanternRegion {p : Surface g} (hz : 0 < incl p 2)
    (hp : sqDist 0 3 (plane p) < outerRadius 0 3 ^ 2) : p ∈ interior (lanternRegion g) := by
  refine mem_interior.2 ⟨{q | 0 < incl q 2 ∧ sqDist 0 3 (plane q) < outerRadius 0 3 ^ 2},
    fun q hq => ⟨hq.1.le, hq.2.le⟩, ?_, hz, hp⟩
  have hc : Continuous fun q : Surface g => sqDist 0 3 (plane q) := by
    simp only [sqDist_three]
    have := continuous_plane (g := g)
    fun_prop
  exact (isOpen_lt continuous_const
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp isEmbedding_incl.continuous)).inter
    (isOpen_lt hc continuous_const)

/-- The frontier of the region. -/
theorem frontier_lanternRegion (hg : 3 ≤ g) :
    frontier (lanternRegion g) =
      ⋃ k, ![rimCircle g 0, rimCircle g 1, rimCircle g 2, lanternRim g] k := by
  have hcl : IsClosed (lanternRegion g) := isClosed_lanternRegion
  have hout : ∀ {e : ℝ → Surface g} {a : ℝ} {l : Filter ℝ} [NeBot l], Continuous e → l ≤ 𝓝 a →
      (∀ᶠ t in l, e t ∉ lanternRegion g) → e a ∉ interior (lanternRegion g) :=
    fun {e a l} _ he hl h hi => by
      obtain ⟨t, ht, ht'⟩ :=
        (h.and (hl (he.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)))).exists
      exact ht (interior_subset ht')
  have hrim : ∀ k < 3, rimCircle g k ⊆ lanternRegion g \ interior (lanternRegion g) := by
    intro k hk p hp
    refine ⟨⟨hp.1.ge, (sqDist_le_of_mem_rimCircle hg hk hp).le⟩, ?_⟩
    obtain ⟨e, he, hr, hs⟩ := exists_equatorBand (g := g) (holeAt g k)
    obtain ⟨⟨x, t⟩, rfl⟩ : p ∈ range e := by
      rw [hr]
      exact ⟨by rw [hp.2]; norm_num, by simpa [hp.1] using collarWidth_pos⟩
    have ht : t = 0 := sign_eq_zero_iff.1 (by rw [← (hs x t).1, hp.1, sign_zero])
    subst ht
    refine hout (l := 𝓝[<] (0 : ℝ)) (he.contMDiff.continuous.comp (.prodMk_right x))
      nhdsWithin_le_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0) hmem
    have := (hs x t).1
    rw [sign_neg ht, sign_eq_neg_one_iff] at this
    exact absurd hmem.1 (not_le.2 this)
  have hlast : lanternRim g ⊆ lanternRegion g \ interior (lanternRegion g) := by
    intro p hp
    refine ⟨⟨hp.1, le_of_eq hp.2⟩, ?_⟩
    rw [lanternRim_eq hg] at hp
    obtain ⟨x, rfl⟩ := hp
    refine hout (l := 𝓝[>] (1 / 2 : ℝ))
      ((isAnnularBand_holesBand (by norm_num) hg).contMDiff.continuous.comp (.prodMk_right x))
      nhdsWithin_le_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 / 2 < t) hmem
    have h2 : sqDist 0 3 (plane (holesBand g 0 3 (x, t))) ≤ outerRadius 0 3 ^ 2 := hmem.2
    rw [plane_holesBand (by norm_num) hg, sqDist_roundPlane, ← roundRadius_half] at h2
    have h3 : roundRadius 0 3 (1 / 2) < roundRadius 0 3 t := strictMono_roundRadius ht
    nlinarith [(roundRadius_mem (show 0 < 3 by norm_num) (1 / 2 : ℝ)).1]
  rw [frontier, hcl.closure_eq]
  refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun k => ?_)
  · obtain ⟨⟨hz, hd⟩, hni⟩ := hp
    rcases eq_or_lt_of_le hz with h | h
    · obtain ⟨k, hk, hr⟩ := exists_rimCircle_of_height_eq_zero hg h.symm hd
      refine mem_iUnion.2 ⟨⟨k, by omega⟩, ?_⟩
      interval_cases k <;> exact hr
    · refine mem_iUnion.2 ⟨3, hz, ?_⟩
      exact (eq_or_lt_of_le hd).resolve_right fun hlt => hni (mem_interior_lanternRegion h hlt)
  · fin_cases k
    exacts [hrim 0 (by norm_num), hrim 1 (by norm_num), hrim 2 (by norm_num), hlast]

/-- **The sphere with four holes.** -/
theorem isLanternPiece_lanternRegion (hg : 3 ≤ g) :
    _root_.Surface.IsLanternPiece (lanternRegion g)
      ![rimCircle g 0, rimCircle g 1, rimCircle g 2, lanternRim g] := by
  refine ⟨isClosed_lanternRegion.isCompact, ?_,
    fun k => ?_, fun a b hab => ?_,
    (Surface.image_not_isPlanarAt_eq_frontier isClosed_lanternRegion
      fun x _ => ⟨chartAt _ x, mem_chart_source _ x⟩).trans (frontier_lanternRegion hg)⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_upperOver (g := g)
      {w | sqDist 0 3 w ≤ outerRadius 0 3 ^ 2}
    refine ((isOfType_disc_diff_balls (axisDot 6) (show (0 : ℝ) < 19 / 4 by norm_num)
      ![axisDot 3, axisDot 6, axisDot 9] (fun _ => 1) (fun _ => one_pos) (fun a => ?_)
      fun a b hab => ?_).of_homeomorph (Homeomorph.setCongr ?_)).of_homeomorph e.symm
    · fin_cases a <;> norm_num [dist_axisDot]
    · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [dist_axisDot]
    · ext w
      simp only [Set.mem_sdiff, mem_iUnion, not_exists, Fin.forall_fin_succ, Fin.forall_fin_zero,
        mem_ofPred_eq, sqDist_three, outerRadius_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
      rw [mem_closedBall_axisDot (by norm_num), notMem_ball_axisDot zero_le_one,
        notMem_ball_axisDot zero_le_one, notMem_ball_axisDot zero_le_one]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, (inRegion_iff_of_near hg h1).2 ⟨by linarith, by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2⟩
        simpa using ⟨h1, (inRegion_iff_of_near hg h1).1 h2⟩
  · fin_cases k
    exacts [isSimpleClosedCurve_rimCircle g 0, isSimpleClosedCurve_rimCircle g 1,
      isSimpleClosedCurve_rimCircle g 2, isSimpleClosedCurve_lanternRim hg]
  · have h3 : ∀ k < 3, Disjoint (rimCircle g k) (lanternRim g) := fun k hk =>
      disjoint_left.2 fun p hp hp' => (sqDist_le_of_mem_rimCircle hg hk hp).ne hp'.2
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | exact disjoint_rimCircle (g := g) (by omega) (by omega) (by norm_num)
        | exact h3 _ (by norm_num)
        | exact (h3 _ (by norm_num)).symm

/-- The squared distance from the middle of two neighbouring holes. -/
theorem sqDist_pair (i : ℕ) (w : ℝ × ℝ) :
    sqDist i (i + 2) w = (w.1 - (3 * i + 9 / 2)) ^ 2 + w.2 ^ 2 := by
  simp only [sqDist, centreBetween]
  push_cast
  ring

/-- The circle round two neighbouring ones of the first three holes lies inside. -/
theorem roundCircle_subset_interior (hg : 3 ≤ g) (hi : i ≤ 1) :
    roundCircle g i (i + 2) ⊆ interior (lanternRegion g) := by
  rintro p ⟨x, rfl⟩
  have hj : i + 2 ≤ g := by omega
  have hm : middleRadius i (i + 2) = 3 := by
    simp only [middleRadius, innerRadius, outerRadius, centreBetween]
    push_cast
    ring
  refine mem_interior_lanternRegion (roundCircle_height_pos (by omega) hj ⟨x, rfl⟩) ?_
  rw [plane_holesBand (by omega) hj, sqDist_three, outerRadius_three]
  simp only [roundPlane, roundRadius_zero, hm, centreBetween]
  interval_cases i <;> norm_num <;>
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * x), Real.neg_one_le_cos (2 * π * x),
      Real.cos_le_one (2 * π * x)]

/-- **The cuts.** A circle round two neighbouring ones of the first three holes cuts the region
into two pairs of pants. -/
theorem isPantsCut_roundCircle (hg : 3 ≤ g) (hi : i ≤ 1) :
    _root_.Surface.IsPantsCut (lanternRegion g) (roundCircle g i (i + 2)) := by
  have hj : i + 2 ≤ g := by omega
  have hij : i < i + 2 := by omega
  have hR := outerRadius_three
  have hm : middleRadius i (i + 2) = 3 := by
    simp only [middleRadius, innerRadius, outerRadius, centreBetween]
    push_cast
    ring
  have hc : Continuous fun w : ℝ × ℝ => sqDist i (i + 2) w := by
    simp only [sqDist_pair]; fun_prop
  have hc3 : Continuous fun w : ℝ × ℝ => sqDist 0 3 w := by simp only [sqDist_three]; fun_prop
  have hiR : (i : ℝ) = 0 ∨ (i : ℝ) = 1 := by
    interval_cases i <;> norm_num
  have hnear : ∀ w : ℝ × ℝ, sqDist i (i + 2) w ≤ 9 → sqDist 0 3 w ≤ outerRadius 0 3 ^ 2 := by
    intro w hw
    rw [sqDist_pair] at hw
    rw [sqDist_three, hR]
    rcases hiR with e | e <;> rw [e] at hw <;> norm_num at hw ⊢ <;> nlinarith
  refine ⟨isSimpleClosedCurve_roundCircle hij hj,
    (roundCircle_subset_interior hg hi).trans (Surface.image_isPlanarAt_eq_interior
      fun x _ => ⟨chartAt _ x, mem_chart_source _ x⟩).symm.subset,
    upperOver g {w | sqDist i (i + 2) w ≤ 9},
    upperOver g {w | sqDist 0 3 w ≤ outerRadius 0 3 ^ 2 ∧ 9 ≤ sqDist i (i + 2) w},
    isClosed_upperOver (isClosed_le hc continuous_const),
    isClosed_upperOver ((isClosed_le hc3 continuous_const).inter
      (isClosed_le continuous_const hc)), ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro (⟨hz, h⟩ | ⟨hz, h, -⟩)
      exacts [⟨hz, hnear _ h⟩, ⟨hz, h⟩]
    · rintro ⟨hz, h⟩
      exact (le_total (sqDist i (i + 2) (plane p)) 9).imp (⟨hz, ·⟩) (⟨hz, h, ·⟩)
  · refine Subset.antisymm (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨⟨hz, h1⟩, -, -, h2⟩ := hp
      have he : sqDist i (i + 2) (plane p) = 9 := le_antisymm h1 h2
      have hz' : 0 < incl p 2 := lt_of_le_of_ne hz fun h => by
        obtain ⟨k, hk, hr⟩ := exists_rimCircle_of_height_eq_zero hg h.symm (hnear _ h1)
        have hf := hr.2
        rw [show holeAt g k = some ⟨k, by omega⟩ from dif_pos _] at hf
        simp [factor] at hf
        rw [sqDist_pair] at he
        simp only [plane] at he
        interval_cases k <;> rcases hiR with e | e <;> rw [e] at he <;>
          norm_num at hf he <;> nlinarith
      obtain ⟨⟨x, s⟩, rfl⟩ := mem_range_holesBand (g := g) hij hz'
        (by rw [he]; simp only [innerRadius, centreBetween]; push_cast; ring_nf; norm_num)
        (by rw [he]; simp only [outerRadius, centreBetween]; push_cast; ring_nf; norm_num)
      have hs : roundRadius i (i + 2) s = roundRadius i (i + 2) 0 := by
        rw [roundRadius_zero, hm]
        refine (pow_left_inj₀ (roundRadius_mem hij s).1.le (by norm_num) two_ne_zero).1 ?_
        rw [plane_holesBand hij hj, sqDist_roundPlane] at he
        rw [he]
        norm_num
      exact ⟨x, by rw [strictMono_roundRadius.injective hs]⟩
    · have hp' := interior_subset (roundCircle_subset_interior hg hi hp)
      obtain ⟨x, rfl⟩ := hp
      have he : sqDist i (i + 2) (plane (holesBand g i (i + 2) (x, 0))) = 9 := by
        rw [plane_holesBand hij hj, sqDist_roundPlane]
        simp only [roundRadius_zero, hm]
        norm_num
      exact ⟨⟨hp'.1, he.le⟩, hp'.1, hp'.2, he.ge⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_upperOver (g := g) {w | sqDist i (i + 2) w ≤ 9}
    refine ((isOfType_disc_diff_balls (axisDot (3 * i + 9 / 2)) (show (0 : ℝ) < 3 by norm_num)
      ![axisDot (3 * i + 3), axisDot (3 * i + 6)] (fun _ => 1) (fun _ => one_pos) (fun a => ?_)
      fun a b hab => ?_).of_homeomorph (Homeomorph.setCongr ?_)).of_homeomorph e.symm
    · fin_cases a <;> rcases hiR with e | e <;> norm_num [dist_axisDot, e]
    · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [dist_axisDot]
    · ext w
      simp only [Set.mem_sdiff, mem_iUnion, not_exists, Fin.forall_fin_succ, Fin.forall_fin_zero,
        mem_ofPred_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
      rw [mem_closedBall_axisDot (by norm_num), notMem_ball_axisDot zero_le_one,
        notMem_ball_axisDot zero_le_one, sqDist_pair]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h9 : sqDist i (i + 2) (w 0, w 1) ≤ 9 := by rw [sqDist_pair]; linarith
        have hn := hnear _ h9
        rw [sqDist_three, hR] at hn
        refine ⟨by linarith, (inRegion_iff_of_near hg hn).2 ?_⟩
        rcases hiR with e | e <;> rw [e] at h1 h2 h3 <;> norm_num at h1 h2 h3 ⊢ <;>
          refine ⟨?_, ?_, ?_⟩ <;> nlinarith
      · rintro ⟨h1, h2⟩
        have hn := hnear (w 0, w 1) (by rw [sqDist_pair]; exact h1)
        rw [sqDist_three, hR] at hn
        obtain ⟨a, b, c⟩ := (inRegion_iff_of_near hg hn).1 h2
        simp only at a b c
        rcases hiR with e | e <;> rw [e] at h1 ⊢ <;> norm_num at h1 ⊢ <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨e⟩ := nonempty_homeomorph_upperOver (g := g)
      {w | sqDist 0 3 w ≤ outerRadius 0 3 ^ 2 ∧ 9 ≤ sqDist i (i + 2) w}
    refine ((isOfType_disc_diff_balls (axisDot 6) (show (0 : ℝ) < 19 / 4 by norm_num)
      ![axisDot (3 * i + 9 / 2), axisDot (9 - 6 * i)] ![3, 1] (fun a => ?_) (fun a => ?_)
      fun a b hab => ?_).of_homeomorph (Homeomorph.setCongr ?_)).of_homeomorph e.symm
    · fin_cases a <;> norm_num
    · fin_cases a <;> rcases hiR with e | e <;> norm_num [dist_axisDot, e]
    · fin_cases a <;> fin_cases b <;> rcases hiR with e | e <;>
        first | exact absurd rfl hab | norm_num [dist_axisDot, e]
    · ext w
      simp only [Set.mem_sdiff, mem_iUnion, not_exists, Fin.forall_fin_succ, Fin.forall_fin_zero,
        mem_ofPred_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
      rw [mem_closedBall_axisDot (by norm_num), notMem_ball_axisDot (show (0 : ℝ) ≤ 3 by norm_num),
        notMem_ball_axisDot zero_le_one, sqDist_three, sqDist_pair, hR]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, by linarith⟩, (inRegion_iff_of_near hg h1).2 ?_⟩
        rcases hiR with e | e <;> rw [e] at h2 h3 <;> norm_num at h1 h2 h3 ⊢ <;>
          refine ⟨?_, ?_, ?_⟩ <;> nlinarith
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨a, b, c⟩ := (inRegion_iff_of_near hg h1).1 h3
        simp only at a b c
        rcases hiR with e | e <;> rw [e] at h2 ⊢ <;> norm_num at h1 h2 ⊢ <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The half turn of the first two holes carries the region to itself. -/
theorem image_pairTurn_lanternRegion (hg : 2 ≤ g) :
    (pairTurn g hg).toHomeomorph '' lanternRegion g = lanternRegion g := by
  have key : ∀ p, pairTurn g hg p ∈ lanternRegion g ↔ p ∈ lanternRegion g := fun p => by
    have hpl : plane (pairTurn g hg p) = holesTurn 0 2 1 (plane p) := by
      simp [plane, pairTurn, incl_holesTurnDiffeo]
    have hz : incl (pairTurn g hg p) 2 = incl p 2 := by simp [pairTurn, incl_holesTurnDiffeo]
    rcases le_or_gt (holesOuter 0 2 ^ 2) (sqDist 0 2 (plane p)) with h | h
    · rw [show pairTurn g hg p = p from holesTurnDiffeo_eq_self _ _ _ h]
    · have hin : ∀ w, sqDist 0 2 w < holesOuter 0 2 ^ 2 →
          sqDist 0 3 w ≤ outerRadius 0 3 ^ 2 := fun w hw => by
        simp only [sqDist, holesOuter, centreBetween] at hw
        norm_num at hw
        rw [sqDist_three, outerRadius_three]
        nlinarith
      show (_ ∧ sqDist 0 3 _ ≤ _) ↔ (_ ∧ sqDist 0 3 _ ≤ _)
      rw [hz, hpl]
      exact and_congr_right fun _ => iff_of_true
        (hin _ (by rwa [sqDist_holesTurn])) (hin _ h)
  rw [← Homeomorph.preimage_symm]
  ext p
  obtain ⟨q, rfl⟩ := (pairTurn g hg).toHomeomorph.surjective p
  rw [mem_preimage, Homeomorph.symm_apply_apply]
  exact (key q).symm

/-- The curve round the first and third holes cuts the region into two pairs of pants. -/
theorem isPantsCut_skipCurve (hg : 3 ≤ g) :
    _root_.Surface.IsPantsCut (lanternRegion g) (skipCurve g (by omega)) := by
  have h := (isPantsCut_roundCircle (g := g) (i := 1) hg le_rfl).image
    (pairTurn g (by omega)).toHomeomorph
  rwa [image_pairTurn_lanternRegion] at h

end FurtherProofs.DInvariant.Canon.StandardSurface

end
