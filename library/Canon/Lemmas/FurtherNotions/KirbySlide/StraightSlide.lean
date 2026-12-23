/-
A handle slide in straight position.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.ShellCone
import Canon.Lemmas.FurtherNotions.KirbySlide.PieceBands
import Canon.Lemmas.FurtherNotions.KirbySlide.RadialStrip
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideTube
import Canon.Lemmas.FurtherNotions.KirbySlide.UprightBox
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.TangleStack

/-!
# Handle slides in straight position

A slide of a component `J` of a framed link over a component `K` takes place in a thick piece of the
plane.  In the front boundary of 1-handles this piece is brought into a position in which the slide
is read off a picture: the strands that change lie in an upright box away from the 1-handles, and
outside this box a thin tube round `K`, which contains the new component, crosses the spheres in the
1-handles radially.

## Main definitions and results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide`: slides in this position.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_straightSlide_of_isPiece`: every slide is
  brought into this position by an isotopy.

## Implementation notes

The isotopy is a composite of four: the first makes the box upright, the second makes the bands
radial at one page, the third makes a tube round `K` radial along its core, and the last one makes
this tube thin outside the box.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

namespace KirbySlide

open RelativeHandlebody

/-- The two curves of a handle slide before the slide. -/
def slideCurves : Fin 2 → ℝ → ℂ :=
  ![slideStrand, fun s => slideTube (s, 0)]

/-- The two curves of a handle slide after the slide. -/
def slidCurves : Fin 2 → ℝ → ℂ :=
  ![slideLoop, fun s => slideTube (s, 0)]

/-- A closed curve off the core of the tube and the core of the tube. -/
theorem isLoopFamily_tube {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hm : ∀ s, c s ∈ slideRegion)
    (h1 : ∀ s, c (s + 1) = c s) (hd : ∀ s, deriv c s ≠ 0)
    (hi : ∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k) (hn : ∀ s s', c s ≠ slideTube (s', 0)) :
    IsLoopFamily slideRegion ![c, fun s => slideTube (s, 0)] where
  contDiff := Fin.forall_fin_two.2 ⟨hc,
    contDiff_slideTube.comp (contDiff_id.prodMk contDiff_const)⟩
  mem := Fin.forall_fin_two.2 ⟨hm, fun s => slideTube_mem (s, 0)⟩
  add_one := Fin.forall_fin_two.2 ⟨h1, fun s => slideTube_add_one s 0⟩
  deriv_ne_zero := Fin.forall_fin_two.2 ⟨hd, fun s => by
    have h1 : HasDerivAt (fun s : ℝ => slideTube (s, 0)) (fderiv ℝ slideTube (s, 0) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) s
        (contDiff_slideTube.differentiable (by simp) (s, 0)).hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
    show deriv (fun s : ℝ => slideTube (s, 0)) s ≠ 0
    rw [h1.deriv]
    exact (map_ne_zero_iff _ (injective_fderiv_slideTube _)).2 (by simp)⟩
  exists_eq_add := Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun s s' h => ⟨rfl, hi s s' h⟩, fun s s' h => absurd h (hn s s')⟩,
      Fin.forall_fin_two.2 ⟨fun s s' h => absurd h.symm (hn s' s),
        fun _ _ h => ⟨rfl, (slideTube_eq_slideTube h).2⟩⟩⟩

/-- The two curves before the slide are disjoint simple closed curves in the region of the slide. -/
theorem isLoopFamily_slideCurves : IsLoopFamily slideRegion slideCurves :=
  isLoopFamily_tube contDiff_slideStrand slideStrand_mem slideStrand_add_one
    deriv_slideStrand_ne_zero (fun _ _ => slideStrand_eq_slideStrand)
    fun s _ => slideStrand_ne s (by simp)

/-- The two curves after the slide are disjoint simple closed curves in the region of the slide. -/
theorem isLoopFamily_slidCurves : IsLoopFamily slideRegion slidCurves :=
  isLoopFamily_tube contDiff_slideLoop slideLoop_mem slideLoop_add_one deriv_slideLoop_ne_zero
    (fun _ _ => slideLoop_eq_slideLoop) fun s _ => slideLoop_ne s (by simp)

/-- The box of a handle slide. -/
def slideBox : Set (ℂ × ℝ) :=
  {y | |y.1.re| ≤ 3 / 4 ∧ |y.1.im| ≤ 139 / 500 ∧ |y.2| ≤ 1}

/-- The rectangle with half sides `3 / 4` and `11 / 20` lies in the disc of radius `19 / 20`. -/
theorem mem_closedBall_of_abs_le {z : ℂ} (h1 : |z.re| ≤ 3 / 4) (h2 : |z.im| ≤ 11 / 20) :
    z ∈ closedBall (0 : ℂ) (19 / 20) := by
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]

/-- The box of a handle slide lies over the disc of radius `19 / 20`, at heights from `-1` to `1`.
-/
theorem slideBox_subset : slideBox ⊆ closedBall 0 (19 / 20) ×ˢ Icc (-1) 1 := fun _ hy =>
  ⟨mem_closedBall_of_abs_le hy.1 (hy.2.1.trans (by norm_num)), abs_le.1 hy.2.2⟩

/-- The parts of the tube where it is not squeezed to its core. -/
theorem slideTube_mem_closedBall {s x : ℝ} (hs : 1 / 2 ≤ Real.cos (2 * Real.pi * s))
    (hx : |x| ≤ 4 / 5) : slideTube (s, x) ∈ closedBall (0 : ℂ) (19 / 20) := by
  have hk : ∀ k : ℤ, slideTube (s - k, x) = slideTube (s, x) := fun k => by
    have h : Function.Periodic (fun s => slideTube (s, x)) 1 := fun s => slideTube_add_one s x
    simpa using h.sub_int_mul_eq k (x := s)
  have h1 : |s - round s| ≤ 1 / 4 := by
    by_contra! h
    have h2 : Real.cos (2 * Real.pi * |s - round s|) = Real.cos (2 * Real.pi * s) := by
      rw [← Real.cos_abs, abs_mul, abs_abs, ← abs_mul, Real.cos_abs, mul_sub,
        mul_comm _ (round s : ℝ), Real.cos_sub_int_mul_two_pi]
    have h3 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := 2 * Real.pi * |s - round s|) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, abs_sub_round s])
    linarith
  rw [← hk (round s), slideTube_of_abs_le h1 (by linarith [(abs_le.1 hx).1])
    (by linarith [(abs_le.1 hx).2])]
  refine mem_closedBall_of_abs_le ?_ ?_
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
    exact abs_le.2 ⟨by linarith [(abs_le.1 hx).2], by linarith [(abs_le.1 hx).1]⟩
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
    exact abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩

/-- The tube is not squeezed in the box. -/
theorem cos_of_mem_slideBox {s x t : ℝ} (h : (slideTube (s, x), t) ∈ slideBox) :
    7 / 10 ≤ Real.cos (2 * Real.pi * s) := by
  set z := slideTube (s, x) with hz
  have h1 : |z.re| ≤ 3 / 4 := h.1
  have h2 : |5 / 11 * z.im| ≤ 139 / 1100 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [(show |z.im| ≤ 139 / 500 from h.2.1)]
  have h3 : slideTube (5 / 11 * z.im, 1 / 2 - 2 * z.re) = z := by
    rw [slideTube_of_abs_le (h2.trans (by norm_num)) (by linarith [(abs_le.1 h1).2])
      (by linarith [(abs_le.1 h1).1])]
    exact (congrArg₂ (fun a b : ℝ => (a : ℂ) + b * Complex.I) (by ring) (by ring)).trans
      (Complex.re_add_im z)
  obtain ⟨-, k, hk⟩ := slideTube_eq_slideTube (h3.trans hz)
  have hk : s = 5 / 11 * z.im + k := hk
  have hπ := Real.pi_pos
  have h4 : Real.cos (Real.pi / 4 + 3 / 1100 * Real.pi) ≤
      Real.cos (2 * Real.pi * |5 / 11 * z.im|) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  have h5 : Real.cos (2 * Real.pi * |5 / 11 * z.im|) = Real.cos (2 * Real.pi * s) := by
    rw [← Real.cos_abs, abs_mul, abs_abs, ← abs_mul, Real.cos_abs, hk, mul_add,
      mul_comm _ (k : ℝ), Real.cos_add_int_mul_two_pi]
  have h6 : 3 / 1100 * Real.pi ≤ 43 / 5000 := by linarith [Real.pi_lt_d2]
  have h7 := Real.one_sub_sq_div_two_le_cos (x := 3 / 1100 * Real.pi)
  have h8 := Real.sin_le (x := 3 / 1100 * Real.pi) (by positivity)
  have h9 : 1413 / 1000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [h5, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, ← mul_sub] at h4
  refine le_trans ?_ h4
  have h10 : 991 / 1000 ≤ Real.cos (3 / 1100 * Real.pi) - Real.sin (3 / 1100 * Real.pi) := by
    linarith [pow_le_pow_left₀ (by positivity) h6 2]
  linarith [mul_le_mul h9 h10 (by norm_num) (Real.sqrt_nonneg 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {P : ℂ × ℝ → M}
  {C : FramedLink I M}

/-- The tube of a handle slide. -/
theorem IsPiece.isTube (h : IsPiece P (wideThick slideRegion) C)
    (hE : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ E) :
    IsTube I fun z => P (slideTube (z.1, z.2.1), z.2.2) := by
  have hmem : ∀ z : ℝ × ℝ × ℝ, |z.2.2| < 1 →
      (slideTube (z.1, z.2.1), z.2.2) ∈ wideThick slideRegion := fun z h =>
    mem_wideThick.2 ⟨slideTube_mem _, h.trans one_lt_two⟩
  refine ⟨fun s x t => congrArg (fun w => P (w, t)) (slideTube_add_one s x), fun z h1 h2 => ?_,
    fun z z' h1 h2 h1' h2' e => ?_⟩
  · let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    let T : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hd : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (slideTube (z.1, z.2.1), z.2.2))
        (((fderiv ℝ slideTube (z.1, z.2.1)).comp A).prod T) z :=
      HasFDerivAt.prodMk (((contDiff_slideTube.differentiable (by simp) _).hasFDerivAt).comp z
        A.hasFDerivAt) T.hasFDerivAt
    have hi : Injective (((fderiv ℝ slideTube (z.1, z.2.1)).comp A).prod T) := fun v w h => by
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (injective_fderiv_slideTube _ h3)
      exact Prod.ext h5 (Prod.ext h6 h4)
    refine IsLocalDiffeomorphAt.comp I M (f := fun z : ℝ × ℝ × ℝ => (slideTube (z.1, z.2.1), z.2.2))
      (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun y => ?_) hd
        ⟨hi, ?_⟩) (h.isLocalDiffeomorphAt hE (hmem z h2))
    · exact ((contDiff_slideTube.comp A.contDiff).prodMk T.contDiff).contDiffAt
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (((fderiv ℝ slideTube (z.1, z.2.1)).comp A).prod T).toLinearMap) (by simp)).1 hi
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (h.injOn (hmem z h2) (hmem z' h2') e)
    obtain ⟨h5, h6⟩ := slideTube_eq_slideTube h3
    exact ⟨(Prod.ext h5 h4).symm, h6⟩

end KirbySlide

namespace RelativeHandlebody

open KirbySlide

variable {s t : ℕ}

/-- Bands that agree near their cores with radial ones are radial as well. -/
theorem Region.IsRadialAt.of_eventuallyEq {R : Region} {n : ℕ} {g g' : Fin n → ℝ × ℝ → R.Front}
    {φ : AttachingMap} {c σ : ℝ} (h : R.IsRadialAt g φ c σ)
    (hg : ∀ i s, g' i =ᶠ[𝓝 (s, 0)] g i) : R.IsRadialAt g' φ c σ := by
  intro i s v hv hvt
  rw [(hg i s).self_of_nhds] at hvt
  obtain ⟨a, ρ, h1, h2, h3, h4, h5⟩ := h i s v hv hvt
  refine ⟨a, ρ, h1, h2, h3, h4, ?_⟩
  filter_upwards [h5, hg i s] with q h6 h7
  rwa [h7]

/-- **A handle slide in straight position.**  The slide takes place in a piece of the front boundary
beside the other components of the link.  The piece is an upright box round the strands that change,
and the bands and the tube round the second curve cross the page of the given radius radially. -/
structure OneHandlebody.StraightSlide (V : OneHandlebody s t) where
  /-- The radius of the cut. -/
  radius : ℝ
  /-- The piece in which the slide takes place. -/
  piece : ℂ × ℝ → V.region.Front
  /-- The other components of the link. -/
  others : FramedLink (𝓡 3) V.region.Front
  /-- The number of the other components. -/
  count : ℕ
  /-- The bands of the other components. -/
  bands : Fin count → ℝ × ℝ → V.region.Front
  /-- The centre of the box. -/
  centre : Space
  /-- The size of the box. -/
  scale : ℝ
  radius_mem : radius ∈ Ioo (1 / 2 : ℝ) 2
  isPiece : IsPiece piece (wideThick slideRegion) others
  isBandFamily : IsBandFamily (𝓡 3) bands
  others_eq : (others : Set V.region.Front) = bandSet bands
  scale_pos : 0 < scale
  mem_trace : ∀ y ∈ slideBox, centre + scale • boxVector y ∈ V.region.trace {piece y}
  mem_cut : ∀ y ∈ slideBox, centre + scale • boxVector y ∈ V.cut (cutRadius fun _ => radius)
  isRadialAt : ∀ φ ∈ V.region.feet, V.region.IsRadialAt
    (Fin.append bands fun i => uprightBand piece (slideCurves i)) φ radius
      (RibbonGraphB.outward (V.legSide φ))
  isRadialZone : ∀ s x, |x| ≤ 4 / 5 → piece (slideTube (s, x), 0) ∈ V.region.pages {radius} →
    ∃ φ ∈ V.region.feet, ∃ s₁ s₂, s ∈ Ioo s₁ s₂ ∧
      Icc s₁ s₂ ⊆ {s | Real.cos (2 * Real.pi * s) < 1 / 2} ∧ V.region.IsRadialZone φ radius
        (RibbonGraphB.outward (V.legSide φ)) (4 / 5)
          (fun z => piece (slideTube (z.1, z.2.1), z.2.2)) s₁ s₂

/-- The parallels of the second curve of a slide in straight position are radial, too. -/
theorem OneHandlebody.StraightSlide.isRadialStrip {V : OneHandlebody s t} (S : V.StraightSlide)
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) : V.region.IsRadialStrip φ S.radius
      (RibbonGraphB.outward (V.legSide φ)) (3 / 4)
        fun z => S.piece (slideTube (z.1, z.2.1), z.2.2) :=
  Region.isRadialStrip_of_isRadialZone (σ := fun φ => RibbonGraphB.outward (V.legSide φ))
    S.radius_mem.2.le (fun s x hx h => by
      obtain ⟨φ, hφ, s₁, s₂, hs, -, hz⟩ := S.isRadialZone s x (hx.trans (by norm_num)) h
      exact ⟨φ, hφ, s₁, s₂, hs, hz.mono (by norm_num)⟩) hφ

/-- A slide in a piece of the front boundary is brought into straight position by an isotopy. -/
theorem OneHandlebody.exists_straightSlide_of_isPiece {V : OneHandlebody s t}
    {x₀ : V.region.Front} {P : ℂ × ℝ → V.region.Front} {C : FramedLink (𝓡 3) V.region.Front}
    (hP : IsPiece P (wideThick slideRegion) C) {o : Manifold.Orientation (𝓡 3) V.region.Front}
    {v : Orientation ℝ (ℂ × ℝ) (Fin (Module.finrank ℝ (ℂ × ℝ)))}
    (hPo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o P 0)
    (ho : ∀ p y, p + boxVector y ∈ V.region.outside →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o
        (fun y => V.region.point x₀ (p + boxVector y)) y) :
    ∃ (S : V.StraightSlide) (f : V.region.Front → V.region.Front), IsIsotopyEnd (𝓡 3) univ f ∧
      S.piece = f ∘ P ∧ (S.others : Set V.region.Front) = f '' C := by
  have hF : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ Space := boxVector.finrank_eq
  let σ : AttachingMap → ℝ := fun φ => RibbonGraphB.outward (V.legSide φ)
  -- the box
  let K : Set (ℂ × ℝ) := closedBall 0 (19 / 20) ×ˢ Icc (-1) 1
  have hK : IsCompact K := (isCompact_closedBall 0 _).prod isCompact_Icc
  obtain ⟨a, b, ha, hab, hb, p₀, δ, f₁, hδ, hf₁, hbox⟩ := exists_uprightBox (x₀ := x₀) hP
    (O := ball 0 1 ×ˢ Ioo (-2) 2) (isOpen_ball.prod isOpen_Ioo) (by simp)
    (((convex_ball 0 1).prod (convex_Ioo _ _)).starConvex (by simp))
    (prod_mono (ball_subset_closedBall.trans closedBall_subset_slideRegion) Subset.rfl) hK
    (prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num)))
    hPo ho
  have hbox' : ∀ y ∈ K, ∀ c ∈ Ioo a b, p₀ + δ • boxVector y ∈ V.cut (cutRadius fun _ => c) ∧
      f₁ (P y) ∉ V.region.pages {c} ∧ V.region.point x₀ (p₀ + δ • boxVector y) = f₁ (P y) := hbox
  obtain ⟨C₁, hC₁, -⟩ := hf₁.exists_image C
  have hP₁ := hP.isIsotopyEnd_comp hf₁ hC₁
  -- the bands become radial
  obtain ⟨n, g, hg, hCg⟩ := C₁.exists_bands
  have hCg : (C₁ : Set V.region.Front) = bandSet g := hCg
  let G : Fin (n + 2) → ℝ × ℝ → V.region.Front :=
    Fin.append g fun i => uprightBand (f₁ ∘ P) (slideCurves i)
  have hG : IsBandGerm (𝓡 3) G := by
    refine (TangleStack.isBandFamily_append hg (hP₁.isBandFamily isLoopFamily_slideCurves)
      ?_).isBandGerm
    rw [← hCg, bandSet_uprightBand]
    refine hP₁.disjoint.mono_right (image_mono ?_)
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    exact mem_wideThick.2 ⟨isLoopFamily_slideCurves.mem i s, (abs_le.2 ht).trans_lt one_lt_two⟩
  obtain ⟨r, hr, f₂, hf₂, -, -, hrad₁, hrad₂⟩ := exists_isRadial V x₀ hG ha hab hb
  have hr' := Ioo_subset_Ioo ha hb hr
  have hσ : ∀ φ, |σ φ| = 1 := fun φ => by
    simp only [σ, RibbonGraphB.outward]
    split_ifs <;> simp
  have hrad : ∀ φ ∈ V.region.feet, V.region.IsRadialAt (fun i => f₂ ∘ G i) φ r (σ φ) :=
    fun φ hφ => by
      by_cases h : φ ∈ standardFeet s 0 ∪ V.handles
      · have e : σ φ = 1 := by simp [σ, RibbonGraphB.outward, legSide, h]
        rw [e]
        exact hrad₁ φ h
      · have e : σ φ = -1 := by simp [σ, RibbonGraphB.outward, legSide, h]
        rw [e]
        exact hrad₂ φ ⟨hφ, h⟩
  have hf₂K : ∀ y ∈ K, f₂ (f₁ (P y)) = f₁ (P y) := fun y hy => hf₂.eq_of_notMem fun h => by
    obtain ⟨c, hc, h'⟩ := mem_iUnion₂.1 h
    exact (hbox' y hy c hc).2.1 h'
  obtain ⟨hg₂, C₂, hC₂, -⟩ := KirbyFullness.exists_isotopicB_of_isIsotopyEnd hf₂ hg hCg
  have hC₂' : (C₂ : Set V.region.Front) = f₂ '' C₁ := by rw [hC₂, bandSet_comp, hCg]
  have hP₂ := hP₁.isIsotopyEnd_comp hf₂ hC₂'
  -- the tube becomes radial
  let P₂ : ℂ × ℝ → V.region.Front := f₂ ∘ f₁ ∘ P
  let Q₃ : ℝ × ℝ × ℝ → V.region.Front := fun z => P₂ (slideTube (z.1, z.2.1), z.2.2)
  have hQ₃ : IsTube (𝓡 3) Q₃ := hP₂.isTube hF
  have hclamp : ∀ s : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| < 1 / 2 := fun s =>
    (continuous_snd.abs.tendsto (s, (0 : ℝ))).eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hid : ∀ t : ℝ, |t| < 1 / 2 → widthClamp 1 t = t := fun t ht =>
    widthClamp_of_abs_le one_pos (by linarith)
  have h3 : ∀ φ ∈ V.region.feet,
      V.region.IsRadialAt (fun _ : Fin 1 => fun q => Q₃ (q.1, 0, q.2)) φ r (σ φ) := fun φ hφ => by
    refine Region.IsRadialAt.of_eventuallyEq (g := fun _ => f₂ ∘ G (Fin.natAdd n 1))
      (fun _ => hrad φ hφ _) fun _ s => ?_
    filter_upwards [hclamp s] with q hq
    simp only [G, comp_apply, Fin.append_right, uprightBand, hid _ hq]
    rfl
  have hmem : ∀ s x t, |t| < 2 → (slideTube (s, x), t) ∈ wideThick slideRegion :=
    fun s x t ht => mem_wideThick.2 ⟨slideTube_mem _, ht⟩
  have hKW : K ⊆ wideThick slideRegion := fun y hy => mem_wideThick.2
    ⟨closedBall_subset_slideRegion (closedBall_subset_closedBall (by norm_num) hy.1),
      (abs_le.2 hy.2).trans_lt one_lt_two⟩
  let J : Set (ℂ × ℝ) := range slideStrand ×ˢ {0}
  have hJ : IsCompact J := (Function.Periodic.compact_of_continuous (c := 1) slideStrand_add_one
    one_ne_zero contDiff_slideStrand.continuous).prod isCompact_singleton
  have hJs : ∀ s, (slideStrand s, (0 : ℝ)) ∈ J := fun s => ⟨⟨s, rfl⟩, rfl⟩
  have hJW : J ⊆ wideThick slideRegion := by
    rintro ⟨_, _⟩ ⟨⟨s, rfl⟩, rfl⟩
    exact mem_wideThick.2 ⟨slideStrand_mem s, by simp⟩
  let A : Set V.region.Front := C₂ ∪ P₂ '' (J ∪ K)
  have hA : IsClosed A := C₂.isClosed_coe.union ((hJ.union hK).image_of_continuousOn
    (hP₂.contMDiffOn.continuousOn.mono (union_subset hJW hKW))).isClosed
  obtain ⟨f₃, hf₃, hf₃0, hf₃r⟩ := exists_isRadialTube hQ₃ hr' (fun φ _ => hσ φ) h3 hA
    fun s hs => by
      rintro (h | ⟨y, hy | hy, e⟩)
      · exact disjoint_left.1 hP₂.disjoint h ⟨_, hmem s 0 0 (by simp), rfl⟩
      · obtain ⟨s', hs'⟩ := hy.1
        refine slideStrand_ne s' (p := (s, 0)) (by simp) ?_
        rw [hs', hP₂.injOn (hJW hy) (hmem s 0 0 (by simp)) e]
      · rw [← show P₂ y = Q₃ (s, 0, 0) from e, show P₂ y = f₁ (P y) from hf₂K y hy] at hs
        exact (hbox' y hy r hr).2.1 hs
  have hf₃A : ∀ x ∈ A, f₃ x = x := fun x hx => hf₃.eq_of_notMem (not_not.2 hx)
  have hf₃C : (C₂ : Set V.region.Front) = f₃ '' C₂ := by
    rw [image_congr fun x hx => hf₃A x (Or.inl hx), image_id']
  have hP₃ := hP₂.isIsotopyEnd_comp hf₃ hf₃C
  -- the tube becomes thin
  let Q₄ : ℝ × ℝ × ℝ → V.region.Front := f₃ ∘ Q₃
  have hQ₄ : IsTube (𝓡 3) Q₄ := hP₃.isTube hF
  have hQ₄0 : ∀ s t, |t| < 1 → Q₄ (s, 0, t) = Q₃ (s, 0, t) := hf₃0
  have hf₃K : ∀ y ∈ K, f₃ (P₂ y) = f₁ (P y) := fun y hy =>
    (hf₃A _ (Or.inr ⟨y, Or.inr hy, rfl⟩)).trans (hf₂K y hy)
  have hoff : ∀ s x, |x| ≤ 4 / 5 → Q₄ (s, x, 0) ∈ V.region.pages {r} →
      Real.cos (2 * Real.pi * s) < 1 / 2 := fun s x hx h => not_le.1 fun hs => by
    have h1 : (slideTube (s, x), (0 : ℝ)) ∈ K := ⟨slideTube_mem_closedBall hs hx, by simp⟩
    refine (hbox' _ h1 r hr).2.1 ?_
    rwa [← hf₃K _ h1]
  obtain ⟨ε, hε, hε1, hzone⟩ := exists_isRadialZone (σ := σ)
    (U := {s | Real.cos (2 * Real.pi * s) < 1 / 2}) hQ₄ hr'
    (fun φ hφ s v hv hvt => hf₃r φ hφ s v hv (by rwa [← hQ₄0 s 0 (by simp)]))
    (isOpen_lt (Real.continuous_cos.comp (continuous_const.mul continuous_id)) continuous_const)
    (fun s hs k => by
      rwa [mem_ofPred_eq, mul_add, mul_comm _ (k : ℝ), Real.cos_add_int_mul_two_pi])
    fun s => hoff s 0 (by norm_num)
  obtain ⟨f₄, hf₄, hf₄1, hf₄2⟩ := hQ₄.exists_squeeze hε hε1
  have hf₄W : ∀ {x}, x ∈ Q₄ '' {z | |z.2.1| < 1 ∧ |z.2.2| < 1} → ∃ s x' t, |x'| < 1 ∧ |t| < 1 ∧
      x = (f₃ ∘ P₂) (slideTube (s, x'), t) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, _, _, hz.1, hz.2, rfl⟩
  have hf₄C : ∀ x ∈ (C₂ : Set V.region.Front), f₄ x = x := fun x hx => hf₄.eq_of_notMem fun h => by
    obtain ⟨s, x', t, h1, h2, rfl⟩ := hf₄W h
    exact disjoint_left.1 hP₃.disjoint hx ⟨_, hmem s x' t (h2.trans one_lt_two), rfl⟩
  have hP₄ := hP₃.isIsotopyEnd_comp hf₄ (C' := C₂) (by rw [image_congr hf₄C, image_id'])
  have hbox₄ : ∀ y ∈ slideBox, f₄ (f₃ (P₂ y)) = f₁ (P y) := fun y hy => by
    rw [← hf₃K y (slideBox_subset hy)]
    by_cases h : f₃ (P₂ y) ∈ Q₄ '' {z | |z.2.1| < 1 ∧ |z.2.2| < 1}
    · obtain ⟨s, x', t, h1, h2, e⟩ := hf₄W h
      obtain rfl : y = (slideTube (s, x'), t) :=
        hP₃.injOn (hKW (slideBox_subset hy)) (hmem s x' t (h2.trans one_lt_two)) e
      exact hf₄1 s x' t (cos_of_mem_slideBox hy) h1 h2
    · exact hf₄.eq_of_notMem h
  have hJ₄ : ∀ s : ℝ, uprightBand (f₄ ∘ f₃ ∘ P₂) slideStrand =ᶠ[𝓝 (s, 0)]
      f₂ ∘ uprightBand (f₁ ∘ P) slideStrand := fun s => by
    obtain ⟨K₃, hK₃, hK₃', hK₃f⟩ := hf₃.exists_isCompact
    obtain ⟨K₄, hK₄, hK₄', hK₄f⟩ := hf₄.exists_isCompact
    have h1 : Continuous (uprightBand P₂ slideStrand) :=
      ((hP₂.isBandFamily isLoopFamily_slideCurves).1 0).continuous
    have h2 : uprightBand P₂ slideStrand (s, 0) = P₂ (slideStrand s, 0) := by
      rw [uprightBand, hid 0 (by norm_num)]
    have h3 : P₂ (slideStrand s, 0) ∈ A := Or.inr ⟨_, Or.inl (hJs s), rfl⟩
    have h4 : P₂ (slideStrand s, 0) ∉ K₄ := fun h => by
      obtain ⟨s', x', t, h4, h5, h6⟩ := hf₄W (hK₄ h)
      rw [← hf₃A _ h3] at h6
      exact slideStrand_ne s (p := (s', x')) (abs_lt.1 h4).2 (congrArg Prod.fst
        (hP₃.injOn (hJW (hJs s)) (hmem s' x' t (h5.trans one_lt_two)) h6))
    filter_upwards [(h1.tendsto (s, 0)).eventually ((hK₃'.isClosed.isOpen_compl.inter
      hK₄'.isClosed.isOpen_compl).mem_nhds (by rw [h2]; exact ⟨fun h => hK₃ h h3, h4⟩))] with q hq
    have h5 : f₃ (uprightBand P₂ slideStrand q) = uprightBand P₂ slideStrand q := hK₃f _ hq.1
    have h6 : f₄ (uprightBand P₂ slideStrand q) = uprightBand P₂ slideStrand q := hK₄f _ hq.2
    exact (congrArg f₄ h5).trans h6
  refine ⟨⟨r, f₄ ∘ f₃ ∘ P₂, C₂, n, fun i q => f₂ (g i q), p₀, δ, hr', hP₄, hg₂, hC₂, hδ,
    fun y hy => ?_, fun y hy => (hbox' y (slideBox_subset hy) r hr).1, fun φ hφ => ?_,
    fun s x hx h => ?_⟩, f₄ ∘ f₃ ∘ f₂ ∘ f₁, ?_, rfl, ?_⟩
  · have h := hbox' y (slideBox_subset hy) r hr
    exact (Region.mem_trace_iff_point (x₀ := x₀) (cut_le_outside
      (isCut_cutRadius fun _ _ => hr') h.1)).2 (h.2.2.trans (hbox₄ y hy).symm)
  · refine (hrad φ hφ).of_eventuallyEq fun i => ?_
    refine Fin.addCases (fun i s => ?_) (Fin.forall_fin_two.2 ⟨fun s => ?_, fun s => ?_⟩) i
    · simp only [G, Fin.append_left]
      exact .of_forall fun _ => rfl
    · simp only [G, Fin.append_right]
      exact hJ₄ s
    · simp only [G, Fin.append_right]
      filter_upwards [hclamp s] with q hq
      simp only [comp_apply, uprightBand, hid _ hq]
      have h1 := hf₄2 q.1 0 q.2 (by norm_num) hq.le
      rw [mul_zero] at h1
      exact h1.trans (hQ₄0 q.1 q.2 (hq.trans (by norm_num)))
  · have h1 : f₄ (Q₄ (s, x, 0)) ∈ V.region.pages {r} := h
    rw [hf₄2 s x 0 hx (by norm_num)] at h1
    have h2 : |squeeze ε s * x| ≤ 4 / 5 := by
      rw [abs_mul, abs_of_pos (hε.trans_le (squeeze_mem hε1 s).1)]
      exact (mul_le_of_le_one_left (abs_nonneg x) (squeeze_mem hε1 s).2).trans hx
    have h3 : squeeze ε s = ε := factor_of_ge (hoff s _ h2 h1).le
    obtain ⟨φ, hφ, s₁, s₂, hs, hsU, hz⟩ := hzone s (squeeze ε s * x) (by
      rw [h3, abs_mul, abs_of_pos hε]
      nlinarith) h1
    exact ⟨φ, hφ, s₁, s₂, hs, hsU, hz.squeeze hε hf₄2 hsU⟩
  · exact ((hf₄.comp (hf₃.comp (hf₂.comp hf₁))).mono (subset_univ _))
  · rw [image_comp, image_comp, image_comp, ← hC₁, ← hC₂', ← hf₃C, image_congr hf₄C, image_id']

end RelativeHandlebody

end FurtherNotions

end
