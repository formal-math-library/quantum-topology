/-
The standard surface of genus three on the boundary of the solid torus with tunnels.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.HoleSwap
import Canon.Lemmas.HandleCalculus.DiagramModels.LensBox
import Canon.Lemmas.HandleCalculus.DiagramModels.PlaneModel
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingSmooth
import Canon.Lemmas.HandleCalculus.DiagramModels.TunnelSplitting

/-!
# The standard surface of genus three around the tunnels

The smooth handlebody of genus three is the square solid torus with two tunnels, any chosen hole
becoming the hole of the torus, and the boundary circles of the other two holes become the
equators of the tunnels.  The double of a chord above a hole is the boundary of a disc in the
handlebody which stays away from the other holes.

## Main results

* `HandleCalculus.DiagramModels.exists_tunnelChart`: the identification.
* `HandleCalculus.DiagramModels.exists_chordLens`: the disc over a chord.
-/

open Set Metric Function Filter Topology Surface.StandardModel
open Manifold3 (smoothHandlebody)
open Surface (holeRadius holeRadius_pos holeLoop standard)

noncomputable section

namespace HandleCalculus.DiagramModels

variable {g : ℕ}

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The offset of the chord with parameter `t` from the centre of its hole. -/
def chordOffset (t : ℝ) : ℝ := holeRadius 3 * t / √(1 + t ^ 2)

theorem abs_chordOffset_lt (t : ℝ) : |chordOffset t| < holeRadius 3 := by
  refine abs_lt_of_sq_lt_sq ?_ (holeRadius_pos (0 : Fin 3)).le
  have h := sq_chordX_sub 0 t
  rw [chordX, add_sub_cancel_left] at h
  rw [chordOffset]
  linarith [pow_pos (chordLow_pos t) 2]

/-- The double of a chord is the circle above its hole at the offset of the chord. -/
theorem range_chordLoop (b : Fin 3) (t : ℝ) :
    (range (chordLoop b t) : Set (carrier 3)) = riseCircle 3 b (chordOffset t) := by
  obtain ⟨hlt, hx1⟩ := chordLow_lt_chordHigh b t
  have h0 := chordLow_pos t
  refine Subset.antisymm ?_ fun q ⟨hq0, hq1⟩ => ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [chordLoop, chordParam, chordX, chordOffset]
    · have := (chordY_mem b t u).1
      simp [chordLoop, chordParam]
      linarith
  replace hq0 : q.1 0 = chordX b t := hq0
  have hd := sq_chordX_sub b t
  have hhi : chordHigh b t ^ 2 = 1 - chordX b t ^ 2 := Real.sq_sqrt (by linarith)
  have hq : q.1 2 ^ 2 = profile 3 (q.1 0) (q.1 1) := q.2
  obtain ⟨hu, hh⟩ := profile_nonneg_iff.1 (hq ▸ sq_nonneg (q.1 2))
  have hb : 0 ≤ (q.1 0 - Surface.holeCentre 3 b) ^ 2 + q.1 1 ^ 2 - holeRadius 3 ^ 2 := hh b
  rw [hq0] at hu hb
  have hlo : chordLow t ≤ q.1 1 := (pow_le_pow_iff_left₀ h0.le hq1 two_ne_zero).1 (by linarith)
  have hhi' : q.1 1 ≤ chordHigh b t := Real.le_sqrt_of_sq_le (by linarith)
  set s := (chordHigh b t - chordLow t) / 2 with hs
  have hs0 : 0 < s := by linarith
  have hF := chordFactor_pos b t hlo
  have hF0 := (Real.sqrt_pos.2 hF).ne'
  have hprof : q.1 2 ^ 2 =
      (chordHigh b t - q.1 1) * (q.1 1 - chordLow t) * chordFactor b t (q.1 1) := by
    rw [hq, hq0, profile_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), chordFactor]
    rw [show (1 : ℝ) - chordX b t ^ 2 - q.1 1 ^ 2 = chordHigh b t ^ 2 - q.1 1 ^ 2 by linarith]
    change _ * (((chordX b t - Surface.holeCentre 3 b) ^ 2 + q.1 1 ^ 2 - holeRadius 3 ^ 2) *
      ∏ j ∈ Finset.univ.erase b,
        ((chordX b t - Surface.holeCentre 3 j) ^ 2 + q.1 1 ^ 2 - holeRadius 3 ^ 2)) = _
    linear_combination ((chordHigh b t ^ 2 - q.1 1 ^ 2) * ∏ j ∈ Finset.univ.erase b,
      ((chordX b t - Surface.holeCentre 3 j) ^ 2 + q.1 1 ^ 2 - holeRadius 3 ^ 2)) * hd
  set a := ((chordLow t + chordHigh b t) / 2 - q.1 1) / s with ha
  set e := q.1 2 / (s * √(chordFactor b t (q.1 1))) with he
  have hn : ‖(⟨a, e⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, one_pow,
      ha, he]
    field_simp
    rw [Real.sq_sqrt hF.le, hprof, hs]
    ring
  set u : Circle := ⟨⟨a, e⟩, mem_sphere_zero_iff_norm.2 hn⟩
  refine ⟨u, Subtype.ext (PiLp.ext fun i => ?_)⟩
  have hy : chordY b t u = q.1 1 := by
    show (chordLow t + chordHigh b t) / 2 - s * a = q.1 1
    rw [ha, mul_div_cancel₀ _ hs0.ne']
    ring
  have hz : e * s * √(chordFactor b t (q.1 1)) = q.1 2 := by
    rw [he]
    field_simp
  fin_cases i
  · simpa [chordLoop, chordParam] using hq0.symm
  · simpa [chordLoop, chordParam] using hy
  · simpa [chordLoop, chordParam, hy] using hz

/-- The boundary curve of a hole has the points where the factor of the hole vanishes. -/
theorem range_holeLoop (b : Fin g) :
    (range (holeLoop g b) : Set (carrier g)) = holeCircle g b := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨u, rfl⟩
    show (_ - Surface.holeCentre g b) ^ 2 + _ ^ 2 - holeRadius g ^ 2 = 0
    simp [holeLoop, Surface.holeParam]
    linear_combination holeRadius g ^ 2 * re_sq_add_im_sq u
  have hr := (holeRadius_pos b).ne'
  have h : (q.1 0 - Surface.holeCentre g b) ^ 2 + q.1 1 ^ 2 - holeRadius g ^ 2 = 0 := hq
  have h2 : q.1 2 = 0 := by
    have hq2 : q.1 2 ^ 2 = profile g (q.1 0) (q.1 1) := q.2
    rwa [profile_eq_zero_iff.2 (.inr ⟨b, hq⟩), sq_eq_zero_iff] at hq2
  refine ⟨⟨⟨(q.1 0 - Surface.holeCentre g b) / holeRadius g, q.1 1 / holeRadius g⟩,
    mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    field_simp
    linear_combination h
  · fin_cases i <;> simp [holeLoop, Surface.holeParam, h2] <;> field_simp
    ring

/-- In space, the double of a vertical segment is the circle of `holeChord`. -/
theorem image_riseCircle {k : Fin g} {d : ℝ} (hd : |d| < holeRadius g) :
    ((↑) : carrier g → E3) '' riseCircle g k d = range (holeChord g k d) := by
  ext q
  rw [mem_range_holeChord_iff hd]
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    refine ⟨x.2, h0, h1.lt_of_ne' fun e => ?_⟩
    have hh : 0 ≤ (x.1 0 - Surface.holeCentre g k) ^ 2 + x.1 1 ^ 2 - holeRadius g ^ 2 :=
      (profile_nonneg_iff.1 ((x.2 : _ = _) ▸ sq_nonneg (x.1 2))).2 k
    rw [h0, e, add_sub_cancel_left] at hh
    linarith [low_pos (g := g) hd]
  · rintro ⟨hq, h0, h1⟩
    exact ⟨⟨q, hq⟩, ⟨h0, h1.le⟩, rfl⟩

/-- The disc with holes has the zeros of the profile as its frontier. -/
theorem frontier_profile_nonneg (hg : 0 < g) :
    frontier {z : ℂ | 0 ≤ profile g z.re z.im} = {z | profile g z.re z.im = 0} := by
  obtain ⟨hr, -⟩ := holeRadius_bounds hg
  have hc : Continuous fun z : ℂ => profile g z.re z.im := by
    unfold profile
    fun_prop
  refine Subset.antisymm ((frontier_le_subset_eq continuous_const hc).trans fun z hz => hz.symm)
    fun z hz => ?_
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hz.ge, ?_⟩
  obtain ⟨o, ho⟩ := profile_eq_zero_iff_gap.1 hz
  cases o with
  | none =>
    have h : z ∈ frontier (closedBall (0 : ℂ) 1) := by
      rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
      simp only [boundaryGap] at ho
      linarith
    refine closure_mono (compl_subset_compl.2 fun w hw => ?_)
      (frontier_eq_closure_inter_closure.subset h).2
    have := boundaryGap_nonneg_iff.1 hw none
    simp only [boundaryGap] at this
    rw [mem_closedBall_zero_iff]
    linarith
  | some k =>
    refine closure_mono (s := ball (Surface.holeCentre g k : ℂ) (holeRadius g)) ?_ ?_
    · intro w hw hw'
      have := boundaryGap_nonneg_iff.1 hw' (some k)
      rw [mem_ball, dist_eq_norm] at hw
      simp only [boundaryGap] at this
      linarith
    · rw [closure_ball _ hr.ne', mem_closedBall, dist_eq_norm]
      simp only [boundaryGap] at ho
      linarith

/-- One of the two trapezoids. -/
def sideHole (s : ℝ) : Set ℂ := {q | |s * q.re - 2| < 1 / 2 ∧ |q.im| < s * q.re / 8}

/-- The two open trapezoids, by side. -/
theorem mem_openHoles_iff {q : ℂ} : q ∈ openHoles ↔ q ∈ sideHole 1 ∨ q ∈ sideHole (-1) := by
  simp only [openHoles, sideHole, mem_ofPred_eq, one_mul, neg_one_mul]
  rcases le_total 0 q.re with h | h
  · rw [abs_of_nonneg h]
    exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' => by linarith [abs_nonneg q.im]⟩
  · rw [abs_of_nonpos h]
    exact ⟨Or.inr, fun h' => h'.resolve_left fun h'' => by linarith [abs_nonneg q.im]⟩

/-- A closed trapezoid is the closure of the open one. -/
theorem closure_sideHole {s : ℝ} (hs : s = 1 ∨ s = -1) :
    closure (sideHole s) = tunnelHole s := by
  refine Subset.antisymm (closure_minimal (fun q hq => ⟨hq.1.le, hq.2.le⟩) ?_) fun q hq => ?_
  · exact (isClosed_le ((continuous_const.mul Complex.continuous_re).sub continuous_const).abs
      continuous_const).inter (isClosed_le Complex.continuous_im.abs
        ((continuous_const.mul Complex.continuous_re).div_const 8))
  obtain ⟨hlo, hhi⟩ := abs_le.1 hq.1
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let γ : ℝ → ℂ := fun t => (1 - t) • q + (t * (2 * s)) • (1 : ℂ)
  have hlim : Tendsto γ (𝓝[Ioo 0 1] 0) (𝓝 q) := by
    have h0 : γ 0 = q := by simp [γ]
    exact h0 ▸ ((by fun_prop : Continuous γ).tendsto 0).mono_left nhdsWithin_le_nhds
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot one_pos
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ⟨ht0, ht1⟩ => ?_)
  have e1 : s * (γ t).re = (1 - t) * (s * q.re) + 2 * t := by
    simp [γ]
    linear_combination (2 * t) * hss
  have e2 : (γ t).im = (1 - t) * q.im := by simp [γ]
  show |s * (γ t).re - 2| < 1 / 2 ∧ |(γ t).im| < s * (γ t).re / 8
  rw [e1, e2, abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
  exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, by nlinarith [hq.2]⟩

/-- **The handlebody of genus three as the solid torus with tunnels.**  The hole `b` becomes the
hole of the torus, the boundary circles of the other two the equators of the tunnels, and the
places away from those two holes stay away from the tunnels. -/
theorem exists_tunnelChart (b : Fin 3) :
    ∃ (Ψ : E3 → ℂ × ℝ) (p n : Fin 3), p ≠ b ∧ n ≠ b ∧ p ≠ n ∧
      ContinuousOn Ψ (smoothHandlebody 3) ∧ BijOn Ψ (smoothHandlebody 3) tunnelBody ∧
      (∀ q ∈ smoothHandlebody 3, Ψ q ∈ frontier tunnelBody ↔ q ∈ carrier 3) ∧
      (∀ q ∈ smoothHandlebody 3,
        (∀ k, k ≠ b → 2 * holeRadius 3 ≤ |q 0 - Surface.holeCentre 3 k|) → (Ψ q).1 ∉ closedHoles) ∧
      (∀ x : carrier 3, Ψ x ∈ tunnelHole 1 ×ˢ {0} ↔ x ∈ holeCircle 3 p) ∧
      ∀ x : carrier 3, Ψ x ∈ tunnelHole (-1) ×ˢ {0} ↔ x ∈ holeCircle 3 n := by
  obtain ⟨D, p, n, hp, hn, hpn, hrim, hmid, hpos, hneg⟩ := exists_homeomorph_planeModel b
  obtain ⟨h, hhc, hbij, hcar, hfix, hfar⟩ := exists_lensBox (g := 3) three_pos
  have hr := holeRadius_pos b
  have hk : ∀ k, k = b ∨ k = p ∨ k = n := fun k => by omega
  let K : ℂ × ℝ ≃ₜ ℂ × ℝ := D.prodCongr (Homeomorph.refl ℝ)
  have hball : D '' ball (Surface.holeCentre 3 p : ℂ) (holeRadius 3) = sideHole 1 ∧
      D '' ball (Surface.holeCentre 3 n : ℂ) (holeRadius 3) = sideHole (-1) := by
    constructor <;> ext w <;> rw [← D.preimage_symm, mem_preimage, mem_ball, dist_eq_norm]
    · simpa [sideHole] using hpos (D.symm w)
    · simpa [sideHole] using hneg (D.symm w)
  have himg : K '' ({z : ℂ | 0 ≤ profile 3 z.re z.im} ×ˢ Icc (-1 : ℝ) 1) = tunnelBody := by
    ext y
    rw [← K.preimage_symm, mem_preimage]
    show 0 ≤ profile 3 (D.symm y.1).re (D.symm y.1).im ∧ y.2 ∈ Icc (-1 : ℝ) 1 ↔
      y ∈ ringBody ∧ y.1 ∉ openHoles
    rw [boundaryGap_nonneg_iff, mem_ringBody_iff, mem_openHoles_iff, abs_le, ← hball.1,
      ← hball.2, ← D.preimage_symm, mem_preimage, mem_preimage]
    simp only [Option.forall, boundaryGap, sub_nonneg, mem_ball, dist_eq_norm, not_or, not_lt]
    have e1 := hrim (D.symm y.1)
    have e2 := hmid (D.symm y.1)
    rw [D.apply_symm_apply, ← squareNorm_le_iff] at e1
    rw [D.apply_symm_apply, ← squareNorm_lt_iff, ← not_iff_not, not_lt, not_lt] at e2
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨e2.1 (h2 b), e1.1 h1⟩, h3⟩, h2 p, h2 n⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      refine ⟨⟨e1.2 h2, fun k => ?_⟩, h3⟩
      rcases hk k with rfl | rfl | rfl
      exacts [e2.2 h1, h4, h5]
  have hclosed : ∀ {k s}, D '' ball (Surface.holeCentre 3 k : ℂ) (holeRadius 3) = sideHole s →
      (s = 1 ∨ s = -1) → ∀ z, D z ∈ tunnelHole s ↔ ‖z - Surface.holeCentre 3 k‖ ≤ holeRadius 3 :=
    fun he hs z => by
      rw [← closure_sideHole hs, ← he, ← D.image_closure, closure_ball _ hr.ne',
        D.injective.mem_set_image, mem_closedBall, dist_eq_norm]
  have hrimimg : ∀ {k s}, D '' ball (Surface.holeCentre 3 k : ℂ) (holeRadius 3) = sideHole s →
      (s = 1 ∨ s = -1) → ∀ x : carrier 3,
        (K (h x) ∈ tunnelHole s ×ˢ {(0 : ℝ)} ↔ x ∈ holeCircle 3 k) := fun {k s} he hs x => by
    have hin : x.1 ∈ smoothHandlebody 3 := (x.2 : _ = _).le
    show D (h x).1 ∈ tunnelHole s ∧ (h x).2 = 0 ↔ hole 3 k (x.1 0) (x.1 1) = 0
    rw [hclosed he hs]
    have hnorm : ∀ w : ℂ, hole 3 k w.re w.im = 0 ↔ ‖w - Surface.holeCentre 3 k‖ = holeRadius 3 :=
      fun w => by
        rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, ← sub_eq_zero (b := holeRadius 3 ^ 2),
          Complex.sq_norm, Complex.normSq_apply]
        simp [hole, Surface.holeCentre, holeRadius, sq]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : holeRadius 3 ≤ ‖(h x).1 - Surface.holeCentre 3 k‖ := by
        have := boundaryGap_nonneg_iff.1 (hbij.mapsTo hin).1 (some k)
        simpa [boundaryGap] using this
      have hw : hole 3 k (h x).1.re (h x).1.im = 0 := (hnorm _).2 (le_antisymm h1 h3)
      have h0 : profile 3 (h x).1.re (h x).1.im = 0 := profile_eq_zero_iff.2 (.inr ⟨k, hw⟩)
      have hy : !₂[(h x).1.re, (h x).1.im, 0] ∈ smoothHandlebody 3 := by
        show (0 : ℝ) ^ 2 ≤ profile 3 (h x).1.re (h x).1.im
        simp [h0]
      have hxy : (!₂[(h x).1.re, (h x).1.im, 0] : E3) = x :=
        hbij.injOn hy hin ((hfix _ hy (by simp) (by simpa using h0)).trans
          (Prod.ext (Complex.ext (by simp) (by simp)) h2.symm))
      rw [← hxy]
      simpa using hw
    · intro hx
      have h0 : profile 3 (x.1 0) (x.1 1) = 0 := profile_eq_zero_iff.2 (.inr ⟨k, hx⟩)
      rw [hfix x hin (sq_eq_zero_iff.1 ((x.2 : _ = _).trans h0)) h0]
      exact ⟨((hnorm ⟨x.1 0, x.1 1⟩).1 hx).le, rfl⟩
  refine ⟨K ∘ h, p, n, hp, hn, hpn, K.continuous.comp_continuousOn hhc,
    himg ▸ (K.injective.injOn.bijOn_image).comp hbij, fun q hq => ?_, fun q hq hfq => ?_, ?_, ?_⟩
  · rw [← himg, ← K.image_frontier, comp_apply, K.injective.mem_set_image, hcar q hq,
      frontier_prod_eq, frontier_Icc (by norm_num), frontier_profile_nonneg three_pos,
      isClosed_Icc.closure_eq]
    obtain ⟨hP, hI⟩ := hbij.mapsTo hq
    constructor
    · rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · rcases h' with e | e <;> simp [show (h q).2 = _ from e]
      · exact .inl h'
    · rintro (h' | h')
      · exact .inr ⟨h', hI⟩
      · refine .inl ⟨subset_closure hP, ?_⟩
        rcases (abs_eq zero_le_one).1 h' with e | e <;> simp [e]
  · intro hc
    have hD : ∀ {k s}, D '' ball (Surface.holeCentre 3 k : ℂ) (holeRadius 3) = sideHole s →
        (s = 1 ∨ s = -1) → k ≠ b → (K (h q)).1 ∈ tunnelHole s → False :=
        fun {k s} he hs hkb hcl => by
      refine (hfar q hq k ?_).not_ge ((hclosed he hs _).1 hcl)
      have h2 := hfq k hkb
      nlinarith [sq_abs (q 0 - Surface.holeCentre 3 k), sq_nonneg (q 1)]
    replace hc : (K (h q)).1 ∈ closedHoles := hc
    obtain ⟨h1, h2⟩ := hc
    rcases le_total 0 (K (h q)).1.re with h' | h'
    · rw [abs_of_nonneg h'] at h1 h2
      exact hD hball.1 (.inl rfl) hp ⟨by simpa using h1, by simpa using h2⟩
    · rw [abs_of_nonpos h'] at h1 h2
      exact hD hball.2 (.inr rfl) hn ⟨by simpa using h1, by simpa using h2⟩
  · exact hrimimg hball.1 (.inl rfl)
  · exact hrimimg hball.2 (.inr rfl)

/-- **The disc over a chord.**  The double of a vertical segment from a hole to the rim bounds a
disc in the smooth handlebody over that segment. -/
theorem exists_chordLens {k : Fin g} {d : ℝ} (hd : |d| < holeRadius g) :
    ∃ L : closedBall (0 : ℂ) 1 → E3, Continuous L ∧ Injective L ∧
      (∀ z, L z ∈ smoothHandlebody g) ∧ (∀ z, L z 0 = Surface.holeCentre g k + d) ∧
      (∀ z, L z ∈ carrier g ↔ ‖(z : ℂ)‖ = 1) ∧
      L '' {z | ‖(z : ℂ)‖ = 1} = (↑) '' riseCircle g k d := by
  have hz : ∀ z : closedBall (0 : ℂ) 1, |(z : ℂ).re| ≤ 1 ∧
      (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := fun z => by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 := Complex.sq_norm (z : ℂ)
    rw [Complex.normSq_apply] at h2
    exact ⟨(Complex.abs_re_le_norm _).trans h1, by nlinarith [norm_nonneg (z : ℂ)]⟩
  let L : closedBall (0 : ℂ) 1 → E3 := fun z => holeChordPoint g k d (z : ℂ).re (z : ℂ).im
  have hs := chordSpread_pos (i := k) hd
  have hfac : ∀ z, L z 2 ^ 2 =
        chordSpread g k d ^ 2 * chordRest g k d (z : ℂ).re * (z : ℂ).im ^ 2 ∧
      profile g (L z 0) (L z 1) =
        chordSpread g k d ^ 2 * chordRest g k d (z : ℂ).re * (1 - (z : ℂ).re ^ 2) := fun z => by
    simp only [L, holeChordPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      profile_chord hd (hz z).1, mul_pow, Real.sq_sqrt (chordRest_pos hd (hz z).1).le]
    constructor <;> ring
  have hpos : ∀ z : closedBall (0 : ℂ) 1,
      0 < chordSpread g k d ^ 2 * chordRest g k d (z : ℂ).re := fun z =>
    mul_pos (pow_pos hs 2) (chordRest_pos hd (hz z).1)
  have hmem : ∀ z, L z ∈ carrier g ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    show L z 2 ^ 2 = profile g (L z 0) (L z 1) ↔ _
    rw [(hfac z).1, (hfac z).2, mul_right_inj' (hpos z).ne', ← sq_eq_sq₀ (norm_nonneg _)
      zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> linarith
  refine ⟨L, ?_, fun z w h => ?_, fun z => ?_, fun z => by simp [L, holeChordPoint], hmem, ?_⟩
  · simp only [L, holeChordPoint, chordRest]
    fun_prop
  · obtain ⟨h1, h2⟩ := holeChordPoint_injOn hd (hz z).1 (hz w).1 h
    exact Subtype.ext (Complex.ext h1 h2)
  · show L z 2 ^ 2 ≤ profile g (L z 0) (L z 1)
    rw [(hfac z).1, (hfac z).2]
    exact mul_le_mul_of_nonneg_left (by linarith [(hz z).2]) (hpos z).le
  · rw [image_riseCircle hd, ← Circle.range_toClosedBall, ← range_comp]
    rfl

end HandleCalculus.DiagramModels

end
