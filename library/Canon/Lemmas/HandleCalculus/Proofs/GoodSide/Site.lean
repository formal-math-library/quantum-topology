/-
The good side of a slide site.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Restrict
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteGlue

/-!
# The good side of a slide site

The base of a slide site has as sublevel a compact set which contains the tubes of both families
and a given compact part of the region. For each family it has a function with the germ of the
base along its frontier which is a good domain there and has the germ of the family up to a
constant. So one side is good for both families.

## Main results

* `HandleCalculus.Site.IsSlideSite.exists_isGoodSide`.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Site

open Canon Cerf Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {m : ℕ}
  {T T' S : Fin m → ℝ × ℂ → M} {i j : Fin m} {Φ : ℂ × ℝ → M} {δ b L : ℝ} {g : ℝ → ℝ}
  {R A : M → ℝ}

/-- The base glued from that of the site and that of the tubes. -/
structure IsSiteBase (T : Fin m → ℝ × ℂ → M) (Φ : ℂ × ℝ → M) (δ b L : ℝ) (R : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R
  eq_site : ∀ z ∈ siteBox (δ / 4), R (Φ z) = siteBase δ b L z
  eq_tube : ∀ l s w, ‖w‖ ≤ √((1 + b) / 2) → T l (s, w) ∉ Φ '' siteCore δ →
    R (T l (s, w)) = outBase b L w
  pos_outside : ∀ x, x ∉ Φ '' siteBox (δ / 4) → x ∉ tubeDomain T √((1 + b) / 2) → 0 < R x

/-- The second function glued from the shape of a graph and that of the tubes. -/
structure IsSiteShape (T : Fin m → ℝ × ℂ → M) (Φ : ℂ × ℝ → M) (δ b : ℝ) (g : ℝ → ℝ)
    (A : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A
  eq_site : ∀ z ∈ siteBox (δ / 4), A (Φ z) = shape g b z.1.re z.1.im
  eq_tube : ∀ l s w, ‖w‖ ≤ √((1 + b) / 2) → T l (s, w) ∉ Φ '' siteCore δ →
    A (T l (s, w)) = w.re ^ 2

/-- A family of tubes over the graph `g` in a slide site, elsewhere the first family. -/
structure IsGraphTubes (T S : Fin m → ℝ × ℂ → M) (i : Fin m) (Φ : ℂ × ℝ → M) (g : ℝ → ℝ) :
    Prop where
  isTubes : IsTubes S
  eq_of_ne : ∀ l, l ≠ i → S l = T l
  graph : ∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
    S i (x / 16, w) = Φ (⟨x, g x + w.re / 8⟩, w.im / 8)
  away : ∀ s w, ‖w‖ ≤ 1 →
    (∀ (x : ℝ) (k : ℤ), |x| < 8 → s = x / 16 + k * (2 * π) → g x = -3) → S i (s, w) = T i (s, w)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The first family is over the line. -/
theorem IsSlideSite.isGraphTubes_line (h : IsSlideSite T T' i j Φ) :
    IsGraphTubes T T i Φ fun _ => -3 :=
  ⟨h.isTubes, fun _ _ => rfl, fun x w hx hw => (h.line x w hx hw).1, fun _ _ _ _ => rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The second family is over the slide graph. -/
theorem IsSlideSite.isGraphTubes_slideGraph (h : IsSlideSite T T' i j Φ) :
    IsGraphTubes T T' i Φ slideGraph := by
  refine ⟨h.isTubes', h.eq_of_ne, fun x w hx hw => (h.line x w hx hw).2, fun s w hw hs => ?_⟩
  by_cases hk : ∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * π)|
  · exact h.away s w hw hk
  · push Not at hk
    obtain ⟨k, hk⟩ := hk
    have hx : |16 * (s - k * (2 * π))| < 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith
    have e : s = 16 * (s - k * (2 * π)) / 16 + k * (2 * π) := by ring
    have hg := hs _ k hx e
    rw [e, apply_add_int (h.isTubes'.periodic i), apply_add_int (h.isTubes.periodic i),
      (h.line _ w hx hw).1, (h.line _ w hx hw).2, hg]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The squared radius of the walls about the tubes. -/
theorem sqrt_radius (hP : IsSiteParam δ b L) :
    √((1 + b) / 2) < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ √((1 + b) / 2) ↔ ‖w‖ ^ 2 ≤ (1 + b) / 2 :=
  ⟨(sqrt_lt' one_pos).2 (by linarith [hP.radius.2]),
    fun w => le_sqrt (norm_nonneg w) (by linarith [hP.radius.1])⟩

variable (h : IsSlideSite T T' i j Φ) (hP : IsSiteParam δ b L)
include h hP

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the base of the site is not positive near the boundary of the box one is on a tube. -/
theorem mem_box_or_tube {z : ℂ × ℝ} (hz : z ∈ slideDomain) (hb : siteBase δ b L z ≤ 0) :
    z ∈ openBox (δ / 4) ∨ ∃ l s w, ‖w‖ ^ 2 < (1 + b) / 2 ∧ T l (s, w) = Φ z := by
  obtain ⟨hy, ht, hr, hx⟩ := bounds_of_siteBase_nonpos hP hb
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  have hn : 1 / 2 + δ / 4 < ‖z.1‖ := by
    have e : ‖z.1‖ ^ 2 = z.1.re ^ 2 + z.1.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have := norm_nonneg z.1
    nlinarith
  rcases lt_or_ge |z.1.re| (8 - δ / 4) with hx' | hx'
  · exact Or.inl ⟨hn, hx', by linarith, by linarith⟩
  · have hlt := hx.resolve_left (by linarith)
    set w : ℂ := ⟨8 * (z.1.im + 3), 8 * z.2⟩
    have hw : ‖w‖ ^ 2 < (1 + b) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [w]
      linarith
    have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, hP.radius.2]
    refine Or.inr ⟨i, z.1.re / 16, w, hw, (h.line z.1.re w hz.2.1 hw1).1.trans ?_⟩
    congr 1
    refine Prod.ext (Complex.ext rfl ?_) ?_
    · show -3 + 8 * (z.1.im + 3) / 8 = z.1.im
      ring
    · show 8 * z.2 / 8 = z.2
      ring

/-- A site has a base. -/
theorem exists_isSiteBase [T2Space M] [CompactSpace M] :
    ∃ R, IsSiteBase T Φ δ b L R := by
  obtain ⟨hr, hr2⟩ := sqrt_radius hP
  have hs : ∀ z ∈ slideDomain, z ∉ siteBox (δ / 4) → Φ z ∉ tubeDomain T √((1 + b) / 2) →
      siteBase δ b L z ∈ Ioi 0 := fun z hz hzb hzT => by
    rw [mem_Ioi]
    by_contra! hle
    rcases mem_box_or_tube h hP hz hle with hb | ⟨l, s, w, hw, e⟩
    · exact hzb (openBox_subset _ hb)
    · exact hzT (mem_iUnion.2 ⟨l, (s, w),
        ⟨trivial, mem_closedBall_zero_iff.2 ((hr2 w).2 hw.le)⟩, e⟩)
  have ho : ∀ w : ℂ, √((1 + b) / 2) < ‖w‖ → ‖w‖ < 1 → outBase b L w ∈ Ioi 0 := fun w hw _ => by
    rw [mem_Ioi]
    by_contra! hle
    exact not_le.2 hw ((hr2 w).2 (norm_sq_lt_of_outBase_nonpos hP hle).le)
  obtain ⟨R, hR, h₁, h₂, h₃⟩ := h.exists_glue hP.margin hr (S := Ioi 0)
    (contDiff_siteBase δ b L).contDiffOn (contDiff_outBase b L)
    (fun x w hx _ hw => (site_eq_out (g := fun _ => -3) hP isSiteGraph_line hx.le hw).1)
    (convex_Ioi 0) (c := 1) (by norm_num) hs ho
  exact ⟨R, hR, h₁, h₂, h₃⟩

/-- A site has for each graph a second function. -/
theorem exists_isSiteShape [T2Space M] [CompactSpace M] (hg : IsSiteGraph g) :
    ∃ A, IsSiteShape T Φ δ b g A := by
  obtain ⟨A, hA, h₁, h₂, -⟩ := h.exists_glue hP.margin (sqrt_radius hP).1 (S := univ)
    (Fs := fun z => shape g b z.1.re z.1.im) (Fo := fun w => w.re ^ 2)
    (fun z hz => (contDiffAt_shape_re_im hg hz b).contDiffWithinAt)
    (Complex.reCLM.contDiff.pow 2)
    (fun x w hx _ hw => (site_eq_out hP hg hx.le hw).2)
    convex_univ (c := 0) (mem_univ _) (fun _ _ _ _ => mem_univ _) fun _ _ _ => mem_univ _
  exact ⟨A, hA, h₁, h₂⟩

variable (hR : IsSiteBase T Φ δ b L R)
include hR

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the base is not positive one is inside the box or inside the wall of a tube and off the
core of the box. -/
theorem site_or_tube {x : M} (hx : R x ≤ 0) : (∃ z ∈ openBox (δ / 4), Φ z = x) ∨
    ∃ l s w, ‖w‖ ^ 2 < (1 + b) / 2 ∧ T l (s, w) = x ∧ x ∉ Φ '' siteCore δ := by
  obtain ⟨hr, hr2⟩ := sqrt_radius hP
  have hη : 0 < δ / 4 := by linarith [hP.margin.1]
  have off : ∀ z ∈ siteBox (δ / 4), z ∉ openBox (δ / 4) → Φ z = x → ∀ l s w, ‖w‖ ≤ 1 →
      T l (s, w) = x → x ∉ Φ '' siteCore δ := by
    rintro z hz hzo rfl l s w hw e ⟨z', hz', e'⟩
    obtain rfl := h.injOn (siteBox_subset hη hz'.1) (siteBox_subset hη hz) e'
    rcases h.mem_siteCore_or hP.margin (siteBox_subset hη hz) hw e with hc | ⟨x', hx', -, rfl⟩
    · exact hzo hc.2
    · exact not_le.2 hx' hz'.2
  by_cases hK : x ∈ Φ '' siteBox (δ / 4)
  · obtain ⟨z, hz, rfl⟩ := hK
    by_cases hzo : z ∈ openBox (δ / 4)
    · exact Or.inl ⟨z, hzo, rfl⟩
    rcases mem_box_or_tube h hP (siteBox_subset hη hz) (hR.eq_site z hz ▸ hx) with
      hb | ⟨l, s, w, hw, e⟩
    · exact absurd hb hzo
    · exact Or.inr ⟨l, s, w, hw, e, off z hz hzo rfl l s w
        (((hr2 w).2 hw.le).trans hr.le) e⟩
  by_cases hT : x ∈ tubeDomain T √((1 + b) / 2)
  · obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hT
    have hn : T l (s, w) ∉ Φ '' siteCore δ := fun ⟨z, hz, e⟩ => hK ⟨z, hz.1, e⟩
    rw [hR.eq_tube l s w (mem_closedBall_zero_iff.1 hw) hn] at hx
    exact Or.inr ⟨l, s, w, norm_sq_lt_of_outBase_nonpos hP hx, rfl, hn⟩
  · exact absurd hx (not_le.2 (hR.pos_outside x hK hT))

variable (hg : IsSiteGraph g) (hA : IsSiteShape T Φ δ b g A)
include hg hA

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the base is not positive the second function is small. -/
theorem abs_siteShape_lt {x : M} (hx : R x ≤ 0) : |A x| < L / 4 := by
  have key : ∀ a, 0 ≤ a → a ≤ 20000000 → |a| < L / 4 := fun a h0 h1 => by
    rw [abs_of_nonneg h0]
    exact (hP.deep a h0 h1).2.1
  rcases site_or_tube h hP hR hx with ⟨z, hz, rfl⟩ | ⟨l, s, w, hw, rfl, hn⟩
  · rw [hA.eq_site z (openBox_subset _ hz)]
    obtain ⟨a, c, -⟩ :=
      slideDomain_bounds (siteBox_subset (by linarith [hP.margin.1]) (openBox_subset _ hz))
    have := shape_mem hg hP.radius.2 a.le c.le
    exact key _ this.1 this.2
  · rw [hA.eq_tube l s w ((sqrt_radius hP).2 w |>.2 hw.le) hn]
    refine key _ (sq_nonneg _) ?_
    have : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, hP.radius.2]
    nlinarith [abs_le.1 ((Complex.abs_re_le_norm w).trans this)]

variable (hS : IsGraphTubes T S i Φ g)
include hS

omit [IsManifold (𝓡 3) ∞ M] in
/-- On thin tubes the height is that of the tube less the depth. -/
theorem blend_tube {l : Fin m} {s : ℝ} {w : ℂ} (hw : ‖w‖ ^ 2 ≤ b) :
    blend L (R (S l (s, w))) (A (S l (s, w))) = ‖w‖ ^ 2 - L ∧ R (S l (s, w)) < 0 := by
  obtain ⟨hr, hr2⟩ := sqrt_radius hP
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, hP.radius.2]
  have hwr : ‖w‖ ≤ √((1 + b) / 2) := (hr2 w).2 (by linarith [hP.radius.2])
  by_cases hsp : ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * π) ∧ l = i ∧ g x ≠ -3
  · obtain ⟨x, k, hx, rfl, rfl, hgx⟩ := hsp
    have hx3 : |x| < 3 := not_le.1 fun hx3 => hgx (hg.outer x hx3)
    rw [apply_add_int (hS.isTubes.periodic l), hS.graph x w hx hw1]
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw1)
    have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw1)
    have hgm := hg.mem x
    have hz : ((⟨x, g x + w.re / 8⟩ : ℂ), w.im / 8) ∈ siteBox (δ / 4) := by
      refine ⟨?_, show |x| ≤ _ by linarith,
        abs_le.2 ⟨by show _ ≤ g x + w.re / 8; linarith [hgm.1],
          by show g x + w.re / 8 ≤ _; linarith [hgm.2]⟩,
        abs_le.2 ⟨by show _ ≤ w.im / 8; linarith, by show w.im / 8 ≤ _; linarith⟩⟩
      rw [Complex.norm_def, Complex.normSq_apply]
      refine le_sqrt_of_sq_le ?_
      rcases le_or_gt |x| 2 with hx2 | hx2
      · have := hg.inner x hx2
        rcases hg.centre with e | e <;> rw [this, e] <;> nlinarith [mul_self_nonneg x]
      · nlinarith [sq_abs x, mul_self_nonneg (g x + w.re / 8)]
    rw [hR.eq_site _ hz, hA.eq_site _ hz]
    exact siteHeight_near_graph hP hg hw
  push Not at hsp
  have e : S l (s, w) = T l (s, w) := by
    rcases eq_or_ne l i with rfl | hl
    · exact hS.away s w hw1 fun x k hx hs => hsp x k hx hs rfl
    · rw [hS.eq_of_ne l hl]
  rw [e]
  by_cases hn : T l (s, w) ∈ Φ '' siteCore δ
  · obtain ⟨z, hz, ez⟩ := hn
    rw [← ez, hR.eq_site z hz.1, hA.eq_site z hz.1]
    rcases h.eq_of_tube_eq (siteBox_subset (by linarith) hz.1) hw1 ez.symm with
      ⟨-, rfl⟩ | ⟨hl, x, k, hx, hs, rfl⟩
    · exact siteHeight_near_circle hP hg hw
    · rw [show (-3 : ℝ) = g x from (hsp x k hx hs hl).symm]
      exact siteHeight_near_graph hP hg hw
  · rw [hR.eq_tube l s w hwr hn, hA.eq_tube l s w hwr hn]
    exact outHeight_of_le hP hw

variable [T2Space M] in
/-- A critical point of the height off the tubes of a radius `ρ` is non-degenerate and low and
its value is negative. -/
theorem critical_blend {ρ : ℝ} (hρ : 0 ≤ ρ) {x : M} (hx : R x ≤ 0)
    (hout : x ∉ tubeDomain S ρ)
    (hc : IsCriticalPoint (𝓡 3) (fun z => blend L (R z) (A z)) x) :
    IsNondegenerateCriticalPoint (𝓡 3) (fun z => blend L (R z) (A z)) x ∧
      IsLowCritical (fun z => blend L (R z) (A z)) x ∧ blend L (R x) (A x) < 0 := by
  obtain ⟨hr, hr2⟩ := sqrt_radius hP
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  set G := fun z => blend L (R z) (A z)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
    hR.contMDiff.add ((contMDiff_const.sub
      ((contDiff_forget L).contMDiff.comp hR.contMDiff)).mul hA.contMDiff)
  have core : ∀ l s, S l (s, (0 : ℂ)) ≠ x := fun l s e =>
    hout (mem_iUnion.2 ⟨l, (s, 0), ⟨trivial, mem_closedBall_zero_iff.2 (by simpa using hρ)⟩, e⟩)
  rcases site_or_tube h hP hR hx with ⟨z, hz, rfl⟩ | ⟨l, s, w, hw, rfl, hn⟩
  · have hzd := siteBox_subset (by linarith : (0 : ℝ) < δ / 4) (openBox_subset _ hz)
    set y : E3 := siteCoords.symm z with hy
    have hyz : siteCoords y = z := siteCoords.apply_symm_apply z
    have hym : y ∈ siteCoords ⁻¹' slideDomain := by rwa [mem_preimage, hyz]
    have hev : G ∘ (Φ ∘ siteCoords) =ᶠ[𝓝 y] fun p => siteHeight g δ b L (siteCoords p) := by
      filter_upwards [siteCoords.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_openBox (δ / 4)).mem_nhds (hyz ▸ hz))] with p hp
      simp only [comp_apply, G, siteHeight, hR.eq_site _ (openBox_subset _ hp),
        hA.eq_site _ (openBox_subset _ hp)]
    rw [show Φ z = (Φ ∘ siteCoords) y by simp [hyz]] at hc ⊢
    have h0 := (isCriticalPoint_iff_of_param (isOpen_slideDomain.preimage siteCoords.continuous)
      h.contMDiffOn_param h.injOn_param h.bijective_param hG hym).1 hc
    rw [hev.fderiv_eq] at h0
    have hsd : DifferentiableAt ℝ (siteHeight g δ b L) z :=
      (((contDiff_siteBase δ b L).contDiffAt.add ((contDiffAt_const.sub
        ((contDiff_forget L).contDiffAt.comp z (contDiff_siteBase δ b L).contDiffAt)).mul
          (contDiffAt_shape_re_im hg hzd b))).differentiableAt (by simp))
    have hd : HasFDerivAt (siteHeight g δ b L) (0 : ℂ × ℝ →L[ℝ] ℝ) z := by
      have h1 := ((hyz.symm ▸ hsd : DifferentiableAt ℝ (siteHeight g δ b L) (siteCoords y))).comp y
        siteCoords.differentiableAt
      have h2 := h1.hasFDerivAt
      rw [comp_def, h0] at h2
      have h3 := h2.comp z siteCoords.symm.hasFDerivAt
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).congr_fderiv (by simp)
      simp
    obtain ⟨ht, hcase⟩ := critical_siteHeight hP hg hzd hd
    have hz8 := slideDomain_bounds hzd
    rcases hcase with hσ | hq | ⟨h1, heq, ha, ha', hs1, hq1⟩
    · exfalso
      refine core i (z.1.re / 16) ?_
      rw [hS.graph _ _ hz8.1 (by simp)]
      congr 1
      exact Prod.ext (Complex.ext rfl (by simp [hσ])) (by simp [ht])
    · exfalso
      refine core j (Complex.arg z.1) ?_
      rw [hS.eq_of_ne j h.ne.symm, h.planar _ _ (by simp)]
      congr 1
      refine Prod.ext ?_ (by simp [planarTube, ht])
      have hn : ‖z.1‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]; exact hq
      have := Complex.norm_mul_exp_arg_mul_I z.1
      simp only [hn, Complex.ofReal_one, one_mul] at this
      simpa [planarTube, Circle.coe_exp] using this
    · have hy0 : y 0 = 0 := by
        have := congrArg Prod.snd hyz
        simpa [siteCoords_apply, ht] using this
      have hy1 : y 1 = 0 := by
        have := congrArg (fun p : ℂ × ℝ => p.1.re) hyz
        simpa [siteCoords_apply, h1] using this
      have hy2 : y 2 = z.1.im := by
        have := congrArg (fun p : ℂ × ℝ => p.1.im) hyz
        simpa [siteCoords_apply] using this
      obtain ⟨hneg, d, hd0, h2, hpos⟩ := saddle_siteHeight hP hg hy0 hy1 (hy2 ▸ heq) (hy2 ▸ ha)
        (hy2 ▸ ha') (hy2 ▸ hs1) (hy2 ▸ hq1)
      obtain ⟨hnd, hlow⟩ := isNondegenerate_isLow_of_param
        (isOpen_slideDomain.preimage siteCoords.continuous) h.contMDiffOn_param h.injOn_param
        h.bijective_param hG hym hev h0 hd0 h2 hpos
      exact ⟨hnd, hlow, hev.eq_of_nhds.trans_lt hneg⟩
  · exfalso
    have hw1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w, hP.radius.2]
    have hT := h.isTubes
    set y : E3 := tubeCoords.symm (s, w) with hy
    have hy0 : y 0 = s := by rw [← tubeCoords_fst y]; simp [hy]
    have hmem : y ∈ periodWindow s := by simp [periodWindow, hy0, pi_pos]
    have hev : G ∘ windowMap T l =ᶠ[𝓝 y] fun p => outHeight b L (tubeCoords p).2 := by
      have hyw : (tubeCoords y).2 = w :=
        congrArg Prod.snd (tubeCoords.apply_symm_apply (s, w))
      have hcl : IsClosed (Φ '' siteCore δ) → ∀ᶠ p in 𝓝 y, windowMap T l p ∉ Φ '' siteCore δ :=
        fun hcl => (contMDiff_windowMap hT l).continuous.continuousAt.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds (by simpa [hy, windowMap] using hn))
      have hcmp : IsClosed (Φ '' siteCore δ) :=
        (h.isCompact_image (isCompact_siteCore δ)
          (inter_subset_left.trans (siteBox_subset (by linarith)))).isClosed
      filter_upwards [hcl hcmp, tubeCoords.continuous.snd.norm.continuousAt.eventually
        (eventually_lt_nhds (show ‖(tubeCoords y).2‖ < √((1 + b) / 2) by
          rw [hyw, lt_sqrt (norm_nonneg w)]; exact hw))] with p hp hp'
      exact congrArg₂ (blend L) (hR.eq_tube l _ _ hp'.le hp) (hA.eq_tube l _ _ hp'.le hp)
    rw [← windowMap_symm_apply (T := T) l s w, ← hy] at hc
    have h0 := (isCriticalPoint_iff_of_param (isOpen_periodWindow s)
      (contMDiff_windowMap hT l).contMDiffOn
      (injOn_windowMap (fun _ _ _ _ e => (hT.injective _ _ _ _ _ _ e).2) s)
      (fun p _ => bijective_mfderiv_windowMap hT l p) hG hmem).1 hc
    rw [hev.fderiv_eq] at h0
    have hod : ContDiff ℝ ∞ (outHeight b L) :=
      (contDiff_outBase b L).add ((contDiff_const.sub
        ((contDiff_forget L).comp (contDiff_outBase b L))).mul (Complex.reCLM.contDiff.pow 2))
    have hd : HasFDerivAt (outHeight b L) (0 : ℂ →L[ℝ] ℝ) w := by
      have h1 : HasFDerivAt (fun p : E3 => outHeight b L (tubeCoords p).2) (0 : E3 →L[ℝ] ℝ) y := by
        rw [← h0]
        exact ((hod.comp (contDiff_snd.comp tubeCoords.contDiff)).differentiable
          (by simp) y).hasFDerivAt
      have hin : HasFDerivAt (fun v : ℂ => tubeCoords.symm (s, v))
          ((tubeCoords.symm : ℝ × ℂ →L[ℝ] E3).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
        tubeCoords.symm.hasFDerivAt.comp w ((hasFDerivAt_const s w).prodMk (hasFDerivAt_id w))
      refine ((h1.comp w hin).congr_of_eventuallyEq
        (Eventually.of_forall fun v => ?_)).congr_fderiv (by simp)
      show outHeight b L v = outHeight b L (tubeCoords (tubeCoords.symm (s, v))).2
      rw [ContinuousLinearEquiv.apply_symm_apply]
    obtain rfl := eq_zero_of_critical_outHeight hP hw1.le hd
    have hsp : ∀ (x : ℝ) (k : ℤ), |x| < 8 → s = x / 16 + k * (2 * π) → l = i → g x = -3 := by
      rintro x k hx8 rfl rfl
      by_contra hgx
      have hx3 : |x| < 3 := not_le.1 fun hx3 => hgx (hg.outer x hx3)
      refine hn ⟨(⟨x, -3 + (0 : ℂ).re / 8⟩, (0 : ℂ).im / 8), ?_, ?_⟩
      · have hn3 : (3 : ℝ) ≤ ‖(⟨x, -3⟩ : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm ⟨x, -3⟩
        simp only [siteCore, siteBox, mem_inter_iff, mem_ofPred_eq, Complex.zero_re,
          Complex.zero_im, zero_div, add_zero, abs_zero]
        refine ⟨⟨by linarith, by linarith, ?_, by linarith⟩, by linarith⟩
        norm_num; linarith
      · rw [apply_add_int (hT.periodic l), (h.line x 0 hx8 (by simp)).1]
    refine core l s ?_
    rcases eq_or_ne l i with rfl | hl
    · exact hS.away s 0 (by simp) fun x k hx8 hs => hsp x k hx8 hs rfl
    · rw [hS.eq_of_ne l hl]

/-- The height, with the function of the tubes put in near them, has the sublevel of the base as
a good domain, the germ of the base along its frontier and that of the tubes, up to a constant,
about them. -/
theorem exists_isGoodDomain [T2Space M] {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1)
    (hρb : ρ ^ 2 < b) {gS : M → ℝ} (hgS : IsTubeFun S ρ gS) :
    tubeDomain S ρ ⊆ {x | R x ≤ 0} ∧ ∃ G : M → ℝ, IsGoodDomain G {x | R x ≤ 0} ∧
      (∀ x ∈ frontier {x | R x ≤ 0}, G =ᶠ[𝓝 x] R) ∧
      ∀ x ∈ tubeDomain S ρ, G =ᶠ[𝓝 x] fun z => gS z + (ρ ^ 2 - L) := by
  classical
  have hST := hS.isTubes
  have hL : 0 < L := by linarith [hP.depth]
  set c := ρ ^ 2 - L
  set G₀ := fun x => blend L (R x) (A x)
  set D := tubeDomain S ρ
  have hDR : D ⊆ {x | R x ≤ 0} := by
    rintro _ hx
    obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    exact (blend_tube h hP hR hg hA hS
      ((pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw) 2).trans hρb.le)).2.le
  refine ⟨hDR, fun x => if x ∈ D then gS x + c else G₀ x, ?_⟩
  set G := fun x => if x ∈ D then gS x + c else G₀ x
  have hDc : IsClosed D := isClosed_iUnion_of_finite fun l =>
    (isCompact_tube_image (hST.contMDiff l).continuous (hST.periodic l) ρ).isClosed
  have hout : ∀ x ∉ D, G =ᶠ[𝓝 x] G₀ := fun x hx => by
    filter_upwards [hDc.isOpen_compl.mem_nhds hx] with y hy using if_neg hy
  have hin : ∀ x ∈ D, G =ᶠ[𝓝 x] fun z => gS z + c := by
    intro x hx
    obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    have hwb : w ∈ {v : ℂ | ‖v‖ ^ 2 < b} :=
      (pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw) 2).trans_lt hρb
    filter_upwards [(isOpen_tube_image hST l
      (isOpen_lt (continuous_norm.pow 2) continuous_const)).mem_nhds
      ⟨(s, w), ⟨trivial, hwb⟩, rfl⟩] with y hy
    by_cases hyD : y ∈ D
    · exact if_pos hyD
    obtain ⟨⟨s', w'⟩, ⟨-, hw'⟩, rfl⟩ := hy
    have hlt : ρ < ‖w'‖ := not_le.1 fun hle => hyD
      (mem_iUnion.2 ⟨l, (s', w'), ⟨trivial, mem_closedBall_zero_iff.2 hle⟩, rfl⟩)
    have hw1 : ‖w'‖ < 1 := by
      have : ‖w'‖ ^ 2 < b := hw'
      nlinarith [norm_nonneg w', hP.radius.2]
    rw [show G (S l (s', w')) = G₀ (S l (s', w')) from if_neg hyD,
      show G₀ (S l (s', w')) = ‖w'‖ ^ 2 - L from (blend_tube h hP hR hg hA hS (le_of_lt hw')).1,
      hgS.eq_germ l s' w' hw1, tubeGerm_eq (by nlinarith [hρ.1])]
    simp only [c]
    ring
  have hsmG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G₀ :=
    hR.contMDiff.add ((contMDiff_const.sub
      ((contDiff_forget L).contMDiff.comp hR.contMDiff)).mul hA.contMDiff)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := fun x => by
    by_cases hx : x ∈ D
    · exact ((hgS.contMDiff x).add contMDiffAt_const).congr_of_eventuallyEq (hin x hx)
    · exact (hsmG x).congr_of_eventuallyEq (hout x hx)
  have hval : ∀ x, G x ≤ 0 ↔ R x ≤ 0 := fun x => by
    by_cases hx : x ∈ D
    · refine iff_of_true ?_ (hDR hx)
      rw [show G x = gS x + c from if_pos hx]
      have h1 : gS x ≤ 0 := (Set.ext_iff.1 (hgS.eq_sublevel hρ) x).1 hx
      have : c < 0 := by simp only [c]; nlinarith [hρ.1, hρ.2, hP.depth]
      linarith
    · rw [show G x = G₀ x from if_neg hx]
      exact blend_nonpos_iff hL fun h' => abs_siteShape_lt h hP hR hg hA h'
  have hgd := hgS.isGoodDomain hST hρ
  have hcrit : ∀ x, R x ≤ 0 → IsCriticalPoint (𝓡 3) G x →
      IsNondegenerateCriticalPoint (𝓡 3) G x ∧ IsLowCritical G x ∧ G x < 0 := by
    intro x hx hcx
    by_cases hxD : x ∈ D
    · have e : G =ᶠ[𝓝 x] fun z => c + gS z := (hin x hxD).trans
        (Eventually.of_forall fun z => add_comm _ _)
      have hc' := (isCriticalPoint_iff_of_eventuallyEq e).1 hcx
      have hg' := (isCriticalPoint_const_add_iff hgS.contMDiff c x).1 hc'
      have hnd : IsNondegenerateCriticalPoint (𝓡 3) (fun z => c + gS z) x := by
        simpa using isNondegenerateCriticalPoint_affine (hgd.nondegenerate x hxD hg') c
          one_ne_zero
      refine ⟨hnd.congr_of_eventuallyEq e, ?_, ?_⟩
      · obtain ⟨-, P, hP'⟩ := (isLowCritical_const_add_iff hgS.contMDiff c x).2
          (hgd.low x hxD hg')
        exact ⟨hcx, P, fun v hv => by rw [chartHessian_congr_of_eventuallyEq e]; exact hP' v hv⟩
      · rw [e.eq_of_nhds]
        have h1 : gS x ≤ 0 := (Set.ext_iff.1 (hgS.eq_sublevel hρ) x).1 hxD
        have : c < 0 := by simp only [c]; nlinarith [hρ.1, hρ.2, hP.depth]
        linarith
    · have e := hout x hxD
      obtain ⟨hnd, hlow, hneg⟩ := critical_blend h hP hR hg hA hS (by linarith [hρ.1]) hx hxD
        ((isCriticalPoint_iff_of_eventuallyEq e).1 hcx)
      refine ⟨hnd.congr_of_eventuallyEq e, ?_, e.eq_of_nhds.trans_lt hneg⟩
      obtain ⟨-, P, hP'⟩ := hlow
      exact ⟨hcx, P, fun v hv => by rw [chartHessian_congr_of_eventuallyEq e]; exact hP' v hv⟩
  refine ⟨⟨hsm, Set.ext fun x => (hval x).symm, fun x hx hc => ?_,
    fun x hx hc => (hcrit x hx hc).1, fun x hx hc => (hcrit x hx hc).2.1⟩, fun x hx => ?_, hin⟩
  · exact (hcrit x ((hval x).1 hx.le) hc).2.2.ne hx
  · have h0 : R x = 0 := frontier_le_subset_eq hR.contMDiff.continuous continuous_const hx
    have hxD : x ∉ D := fun hxD => by
      obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxD
      exact (blend_tube h hP hR hg hA hS
        ((pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw) 2).trans
          hρb.le)).2.ne h0
    filter_upwards [hout x hxD, hR.contMDiff.continuous.continuousAt.eventually
      (eventually_gt_nhds (show -L / 4 < R x by rw [h0]; linarith))] with y h₁ h₂
    rw [h₁]
    simp [G₀, blend, forget_eq_one hL h₂.le]

omit h hP hR hg hA hS in
/-- For every radius one side is good for both families of tubes of a slide site; it contains a
given compact part of it and the first tubes of any given radius below one. -/
theorem IsSlideSite.exists_isGoodSide [T2Space M] [CompactSpace M] (h : IsSlideSite T T' i j Φ)
    {C : Set (ℂ × ℝ)} (hC : IsCompact C) (hCd : C ⊆ slideDomain) {r : ℝ} (hr : r < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ U : Set M, tubeDomain T r ∪ Φ '' C ⊆ U ∧ ∀ g g', IsTubeFun T ρ g → IsTubeFun T' ρ g' →
      IsGoodSide g (tubeDomain T ρ) U ∧ IsGoodSide g' (tubeDomain T' ρ) U := by
  set b := (max ρ r ^ 2 + 1) / 2
  have hm : ρ ≤ max ρ r ∧ r ≤ max ρ r ∧ max ρ r < 1 :=
    ⟨le_max_left _ _, le_max_right _ _, max_lt hρ.2 hr⟩
  have hb : b ∈ Ioo (1 / 4 : ℝ) 1 ∧ ρ ^ 2 < b := by
    have h0 : 0 < ρ := by linarith [hρ.1]
    have h1 : max ρ r ^ 2 < 1 := by nlinarith
    have h2 : ρ ^ 2 ≤ max ρ r ^ 2 := pow_le_pow_left₀ h0.le hm.1 2
    exact ⟨⟨by simp only [b]; nlinarith, by simp only [b]; linarith⟩, by simp only [b]; linarith⟩
  obtain ⟨δ, hδ, hCδ⟩ : ∃ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ z ∈ C, 1 / 2 + δ ≤ ‖z.1‖ ∧
      |z.1.re| ≤ 8 - δ ∧ |z.1.im| ≤ 8 - δ ∧ |z.2| ≤ 1 - δ := by
    obtain ⟨η, hη, hη'⟩ := hC.exists_forall_le' (a := (0 : ℝ)) (f := fun z : ℂ × ℝ =>
      min (min (‖z.1‖ - 1 / 2) (8 - |z.1.re|)) (min (8 - |z.1.im|) (1 - |z.2|)))
      (by fun_prop) fun z hz => by
        obtain ⟨a, c, d, e⟩ := hCd hz
        simp only [lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine ⟨min η (1 / 8), ⟨lt_min hη (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun z hz => ?_⟩
    have := hη' z hz
    simp only [le_min_iff] at this
    have := min_le_left η (1 / 8 : ℝ)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨L₀, hL₀⟩ := exists_isDeep 20000000
  set L := max L₀ 1000
  have hP : IsSiteParam δ b L :=
    ⟨hδ, hb.1, le_max_right _ _, hL₀ L (le_max_left _ _)⟩
  obtain ⟨R, hR⟩ := exists_isSiteBase h hP
  obtain ⟨A, hA⟩ := exists_isSiteShape h hP isSiteGraph_line
  obtain ⟨A', hA'⟩ := exists_isSiteShape h hP isSiteGraph_slideGraph
  have key := fun g₀ (hg₀ : IsTubeFun T ρ g₀) =>
    exists_isGoodDomain h hP hR isSiteGraph_line hA h.isGraphTubes_line hρ hb.2 hg₀
  have key' := fun g₀ (hg₀ : IsTubeFun T' ρ g₀) =>
    exists_isGoodDomain h hP hR isSiteGraph_slideGraph hA' h.isGraphTubes_slideGraph hρ hb.2 hg₀
  obtain ⟨g₀, hg₀⟩ := exists_isTubeFun h.isTubes hρ
  obtain ⟨-, G₀, hG₀, hG₀f, -⟩ := key g₀ hg₀
  obtain ⟨U, hU⟩ := hG₀.exists_isGoodSide
  obtain ⟨-, -, -, -, hDU⟩ := id hU
  refine ⟨U, union_subset ?_ ?_, fun g g' hg hg' => ⟨?_, ?_⟩⟩
  · refine fun x hx => hDU ?_
    obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine (blend_tube h hP hR isSiteGraph_line hA h.isGraphTubes_line ?_).2.le
    have h1 := pow_le_pow_left₀ (norm_nonneg w) ((mem_closedBall_zero_iff.1 hw).trans hm.2.1) 2
    have h2 : max ρ r ^ 2 < 1 := by nlinarith [hρ.1]
    simp only [b]
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    refine hDU ?_
    show R (Φ z) ≤ 0
    obtain ⟨hn, hx, hy, ht⟩ := hCδ z hz
    rw [hR.eq_site z ⟨by linarith [hδ.1], by linarith [hδ.1], by linarith [hδ.1],
      by linarith [hδ.1]⟩, siteBase, siteWalls, endWeight_eq_zero hP.margin'.2 hx,
      sideWall_eq_zero hP.margin'.2 hy, holeWall_eq_zero hδ.1 (by
        have e : z.1.re ^ 2 + z.1.im ^ 2 = ‖z.1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [e]; exact pow_le_pow_left₀ (by linarith [hδ.1]) hn 2),
      sideWall_eq_zero hP.margin'.1 ht]
    nlinarith [sq_abs z.2, abs_nonneg z.2, hδ.1, hP.depth]
  · obtain ⟨hsub', G, hG, hGf, hGg⟩ := key g hg
    exact (hU.of_eventuallyEq_frontier hG₀ hG fun x hx =>
      (hGf x hx).trans (hG₀f x hx).symm).restrict hsub' hGg
  · obtain ⟨hsub', G, hG, hGf, hGg⟩ := key' g' hg'
    exact (hU.of_eventuallyEq_frontier hG₀ hG fun x hx =>
      (hGf x hx).trans (hG₀f x hx).symm).restrict hsub' hGg

end HandleCalculus.Site

end
