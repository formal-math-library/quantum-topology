/-
The pictures of a crossing change as planar levels.
-/
import Canon.Lemmas.Lasagna.Twist.Crossing
import Canon.Lemmas.Lasagna.Twist.Winding.LinkParts
import Canon.Lemmas.Lasagna.Twist.Winding.Levels
import Canon.Lemmas.Lasagna.Twist.Winding.Oval

/-!
# The pictures as levels

Off the vertical line a crossing picture is a planar level of minus `graphLevel`.  The oval is a
framed circle that is a planar level right of `re w = -1`, and levels in disjoint parts of a chart
are put together to one.  So a picture with the line and the oval is the level of minus
`straightLevel`.

## Main results

* `Lasagna.SphereLink.isPlanarLevel_graph`: a graph in a chart.
* `Lasagna.SphereLink.HasCrossingPicture.isPlanarLevel`: the picture.
* `Lasagna.Winding.exists_ovalLink`: the oval.
* `Lasagna.SphereLink.IsPlanarLevel.glue`: levels put together.
* `Lasagna.SphereLink.IsPlanarLevel.union_oval`: the line with the oval.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Winding

/-- The part of the slice off the vertical line over `1`. -/
def axisDomain : Set Slice := {p | p.1 ≠ 1}

/-- The part of the slice left of `re w = -1`. -/
def linePart : Set Slice := {p | p.1.re < -1}

/-- The part of the slice right of `re w = -1`. -/
def ovalPart : Set Slice := {p | -1 < p.1.re}

/-- The domain is open. -/
theorem isOpen_axisDomain : IsOpen axisDomain :=
  isOpen_ne.preimage continuous_fst

/-- The left part is open. -/
theorem isOpen_linePart : IsOpen linePart :=
  isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const

/-- A graph level is smooth. -/
theorem contDiff_graphLevel (c : ℝ) : ContDiff ℝ ∞ (graphLevel c) :=
  (Complex.reCLM.contDiff.add contDiff_const).sub
    (contDiff_const.mul (contDiff_heightBump.comp Complex.imCLM.contDiff))

/-- The derivative of a graph level. -/
theorem fderiv_graphLevel (c : ℝ) (w u : ℂ) :
    fderiv ℝ (graphLevel c) w u = u.re - u.im * (c * deriv heightBump w.im) := by
  have hk : DifferentiableAt ℝ heightBump w.im := contDiff_heightBump.differentiable (by simp) _
  rw [show graphLevel c = fun z : ℂ => (z.re + 4) - c * heightBump z.im from rfl,
    fderiv_separated (a := fun x => x + 4) (b := fun y => c * heightBump y)
      (differentiableAt_id.add_const 4) (hk.const_mul c), deriv_const_mul _ hk]
  simp

/-- The straightened level is smooth. -/
theorem contDiff_straightLevel : ContDiff ℝ ∞ straightLevel :=
  (contDiff_cubic.comp Complex.reCLM.contDiff).sub
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((Complex.reCLM.contDiff.add contDiff_const).div_const _))).mul
        (contDiff_heightBump.comp Complex.imCLM.contDiff))

/-- Right of `-1` the straightened level is the band at time `0`. -/
theorem straightLevel_eventuallyEq {w : ℂ} (hw : -1 < w.re) :
    straightLevel =ᶠ[𝓝 w] bandLevel 0 := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
  rw [straightLevel, bandLevel, Real.smoothTransition.one_of_one_le
    (by rw [div_one]; linarith [show -1 < z.re from hz])]
  ring

/-- Left of `-1` the straightened level has the signs of the straight line. -/
theorem sign_straightLevel {w : ℂ} (hw : w.re < -1) :
    Real.sign (straightLevel w) = Real.sign (w.re + 4) := by
  obtain ⟨k0, k1⟩ := heightBump_mem w.im
  have t0 := Real.smoothTransition.nonneg ((w.re + 3) / 1)
  have t1 := Real.smoothTransition.le_one ((w.re + 3) / 1)
  rcases le_or_gt w.re (-3) with h3 | h3
  · rw [straightLevel, Real.smoothTransition.zero_of_nonpos (by rw [div_one]; linarith), mul_zero,
      zero_mul, sub_zero, cubic]
    have hq : 0 < w.re ^ 2 - 2 * w.re + 2 := by nlinarith [sq_nonneg (w.re - 1)]
    rcases lt_trichotomy (w.re + 4) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h hq)]
    · rw [h, zero_mul]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h hq)]
  · rw [Real.sign_of_pos (show 0 < w.re + 4 by linarith), Real.sign_of_pos]
    simp only [straightLevel, cubic]
    nlinarith [mul_pos (show 0 < w.re + 3 by linarith) (show 0 < -1 - w.re by linarith),
      mul_pos (mul_pos (show 0 < w.re + 3 by linarith) (show 0 < -1 - w.re by linarith))
        (show 0 < 1 - w.re by linarith), mul_le_one₀ t1 k0 k1]

/-- A level of the band at an end is regular at its zeros. -/
theorem fderiv_bandLevel_ne_zero_of_end {s : ℝ} (hs : s = 0 ∨ s = 1) {w : ℂ}
    (h : bandLevel s w = 0) : fderiv ℝ (bandLevel s) w ≠ 0 := fun hd => by
  have hmem : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  have e := (bandLevel_eq_of_critical hmem h hd).1
  rcases hs with rfl | rfl
  · exact saddleTime_mem.1.ne e
  · exact saddleTime_mem.2.ne' e

/-- The straightened level is regular at its zeros. -/
theorem fderiv_straightLevel_ne_zero {w : ℂ} (h : straightLevel w = 0) :
    fderiv ℝ straightLevel w ≠ 0 := by
  rcases straightLevel_eq_zero_iff.1 h with hw | ⟨hw, h'⟩
  · have he : straightLevel =ᶠ[𝓝 w] fun z => cubic z.re - (0 : ℝ) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show w.re < -3 by linarith)] with z hz
      rw [straightLevel, Real.smoothTransition.zero_of_nonpos
        (by rw [div_one]; linarith [show z.re < -3 from hz]), mul_zero, zero_mul]
    intro h0
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (he.fderiv_eq.symm.trans h0)
    simp only [fderiv_separated (a := cubic) (b := fun _ => (0 : ℝ))
      (contDiff_cubic.differentiable (by simp) _) (differentiableAt_const _),
      deriv_cubic, hw, Complex.one_re, Complex.one_im, zero_apply] at h1
    norm_num at h1
  · rw [(straightLevel_eventuallyEq hw).fderiv_eq]
    exact fderiv_bandLevel_ne_zero_of_end (.inl rfl)
      (by rw [bandLevel, h']; ring)

/-- The points of a graph, as zeros of its level. -/
theorem eq_graphPoint_iff {c : ℝ} {p : Slice} :
    (∃ y, p = graphPoint c y) ↔ p.2 = 0 ∧ graphLevel c p.1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨rfl, ?_⟩
    simp [graphLevel, graphPoint]
  · rintro ⟨h2, h1⟩
    refine ⟨p.1.im, Prod.ext (Complex.ext ?_ ?_) h2⟩
    · simp only [graphLevel] at h1
      simp [graphPoint]
      linarith
    · simp [graphPoint]

/-- The velocity of a graph. -/
theorem deriv_graphPoint (c y : ℝ) :
    deriv (graphPoint c) y = (((c * deriv heightBump y : ℝ) : ℂ) + Complex.I, (0 : ℝ)) := by
  have hk := (contDiff_heightBump.differentiable (by simp) y).hasDerivAt
  have h : HasDerivAt (graphPoint c) _ y :=
    ((((hk.const_mul c).const_add (-4)).ofReal_comp).add
      (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I)).prodMk (hasDerivAt_const y (0 : ℝ))
  rw [h.deriv]
  simp

end Winding

namespace SphereLink

open Winding

variable {q : Slice → S3} {K : SphereLink} {c : ℝ}

/-- **A graph is a planar level.**  If in the chart the link is the graph, directed along the
imaginary axis and framed vertically, it is the level of minus `graphLevel`. -/
theorem isPlanarLevel_graph {V : Set Slice}
    (hc : ∀ p ∈ V, q p ∈ K.carrier ↔ ∃ y, p = graphPoint c y)
    (ht : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∈ q '' V → (v ∈ K.tangents ↔ ∃ l : ℝ, 0 < l ∧
      ∃ y, graphPoint c y ∈ V ∧ v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨graphPoint c y, l • deriv (graphPoint c) y⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)))
    (hf : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∈ q '' V → (v ∈ K.framing ↔
      ∃ y, graphPoint c y ∈ V ∧ v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨graphPoint c y, ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice))) :
    K.IsPlanarLevel q V fun w => -graphLevel c w := by
  have hd : ∀ w u : ℂ, fderiv ℝ (fun z => -graphLevel c z) w u =
      -(u.re - u.im * (c * deriv heightBump w.im)) := fun w u => by
    rw [fderiv_fun_neg, neg_apply, fderiv_graphLevel]
  have hg : ∀ y, ((graphPoint c y).1, (0 : ℝ)) = graphPoint c y := fun y =>
    Prod.ext rfl (eq_graphPoint_iff.1 ⟨y, rfl⟩).1.symm
  refine ⟨fun p hp => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hc p hp, eq_graphPoint_iff, neg_eq_zero]
  · rw [ht v hv]
    constructor
    · rintro ⟨l, hl, y, hy, rfl⟩
      refine ⟨(graphPoint c y).1, l • (deriv (graphPoint c) y).1, (hg y).symm ▸ hy, ?_, ?_, ?_,
        ?_⟩
      · simp [(eq_graphPoint_iff.1 ⟨y, rfl⟩).2]
      · rw [hd, deriv_graphPoint]
        simp [graphPoint]
      · rw [hd, deriv_graphPoint]
        simp [graphPoint]
        nlinarith [mul_self_nonneg (c * deriv heightBump y)]
      · refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
        rw [deriv_graphPoint]
        refine Prod.ext rfl ?_
        exact smul_zero l
    · rintro ⟨w, u, hw, hw0, hu, hl, rfl⟩
      obtain ⟨y, hy⟩ := (eq_graphPoint_iff (p := ((w, 0) : Slice))).2 ⟨rfl, neg_eq_zero.1 hw0⟩
      rw [hd] at hu hl
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, zero_add] at hl
      have hy' : w.im = y := by
        have e := congrArg (fun x : Slice => x.1.im) hy
        simpa [graphPoint] using e
      rw [neg_eq_zero, sub_eq_zero, hy'] at hu
      rw [hy'] at hl
      have hpos : 0 < u.im * (1 + (c * deriv heightBump y) ^ 2) := by
        rw [hu] at hl
        linear_combination hl
      refine ⟨u.im, pos_of_mul_pos_left hpos (by positivity), y, hy ▸ hw, congrArg _ ?_⟩
      rw [deriv_graphPoint, ← hy]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext (Complex.ext ?_ ?_) ?_)) <;> simp [hu]
  · rw [hf v hv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(graphPoint c y).1, (hg y).symm ▸ hy, by simp [(eq_graphPoint_iff.1 ⟨y, rfl⟩).2], rfl⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      obtain ⟨y, hy⟩ := (eq_graphPoint_iff (p := ((w, 0) : Slice))).2 ⟨rfl, neg_eq_zero.1 hw0⟩
      exact ⟨y, hy ▸ hw, by rw [← hy]⟩

/-- **A crossing picture is a planar level** off the vertical line. -/
theorem HasCrossingPicture.isPlanarLevel (h : HasCrossingPicture K q c) (hq : Injective q) :
    K.IsPlanarLevel q axisDomain fun w => -graphLevel c w := by
  refine isPlanarLevel_graph (fun p hp => ?_) (fun v hv => ?_) fun v hv => ?_
  · rw [h.mem_carrier hq, or_iff_right hp]
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [h.mem_tangents v ⟨p, hpv⟩]
    constructor
    · rintro ⟨l, hl, ⟨r, rfl⟩ | ⟨y, rfl⟩⟩
      · exact absurd (congrArg Prod.fst (hq hpv)) hp
      · exact ⟨l, hl, y, (hq hpv : p = graphPoint c y) ▸ hp, rfl⟩
    · rintro ⟨l, hl, y, -, rfl⟩
      exact ⟨l, hl, Or.inr ⟨y, rfl⟩⟩
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [h.mem_framing v ⟨p, hpv⟩]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨y, rfl⟩)
      · exact absurd (congrArg Prod.fst (hq hpv)) hp
      · exact ⟨y, (hq hpv : p = graphPoint c y) ▸ hp, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact Or.inr ⟨y, rfl⟩

/-- **Levels put together.**  If the union `U` of `K` and `M` has their levels in two disjoint
parts of the chart, holding all of their points there, and the zeros lie in the parts, it is the
level in the whole chart. -/
theorem IsPlanarLevel.glue {M U : SphereLink} {V V₁ V₂ : Set Slice} {h : ℂ → ℝ}
    (hq : InjOn q V) (hV₁ : V₁ ⊆ V) (hV₂ : V₂ ⊆ V)
    (hK : K.IsPlanarLevel q V₁ h) (hM : M.IsPlanarLevel q V₂ h)
    (hKV : ∀ p ∈ V, q p ∈ K.carrier → p ∈ V₁) (hMV : ∀ p ∈ V, q p ∈ M.carrier → p ∈ V₂)
    (hh : ∀ w, ((w, 0) : Slice) ∈ V → h w = 0 → ((w, 0) : Slice) ∈ V₁ ∪ V₂)
    (ht : U.tangents = K.tangents ∪ M.tangents) (hf : U.framing = K.framing ∪ M.framing) :
    U.IsPlanarLevel q V h := by
  have hUc : U.carrier = K.carrier ∪ M.carrier := by
    rw [OrientedFramedLink.carrier, ht, image_union]
    rfl
  have hfc : ∀ (L : SphereLink) v, v ∈ L.framing → v.proj ∈ L.carrier := fun L v hv => by
    obtain ⟨n, P, ν, -, -, hp, -, hT, hF⟩ := L.exists_parametrization'
    rw [hF] at hv
    obtain ⟨i, t, rfl⟩ := hv
    exact ⟨_, by rw [hT]; exact ⟨i, t, 1, one_pos, rfl⟩, (hp i t).symm⟩
  have hback : ∀ {p : Slice} {W : Set Slice}, p ∈ V → W ⊆ V → q p ∈ q '' W → p ∈ W := by
    rintro p W hp hW ⟨x, hx, e⟩
    exact hq (hW hx) hp e ▸ hx
  refine ⟨fun p hp => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hUc]
    constructor
    · rintro (hp' | hp')
      · exact (hK.mem_carrier p (hKV p hp hp')).1 hp'
      · exact (hM.mem_carrier p (hMV p hp hp')).1 hp'
    · rintro ⟨h2, h0⟩
      have hp0 : ((p.1, 0) : Slice) = p := by rw [← h2]
      rcases hh p.1 (hp0.symm ▸ hp) h0 with h' | h' <;> rw [hp0] at h'
      · exact Or.inl ((hK.mem_carrier p h').2 ⟨h2, h0⟩)
      · exact Or.inr ((hM.mem_carrier p h').2 ⟨h2, h0⟩)
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [ht]
    constructor
    · rintro (hv' | hv')
      · have h1 := hKV p hp ⟨v, hv', hpv.symm⟩
        obtain ⟨w, u, hw, hrest⟩ := (hK.mem_tangents v ⟨p, h1, hpv⟩).1 hv'
        exact ⟨w, u, hV₁ hw, hrest⟩
      · have h1 := hMV p hp ⟨v, hv', hpv.symm⟩
        obtain ⟨w, u, hw, hrest⟩ := (hM.mem_tangents v ⟨p, h1, hpv⟩).1 hv'
        exact ⟨w, u, hV₂ hw, hrest⟩
    · rintro ⟨w, u, hw, hw0, hu, hl, rfl⟩
      rcases hh w hw hw0 with h' | h'
      · exact Or.inl ((hK.mem_tangents _ ⟨_, h', rfl⟩).2 ⟨w, u, h', hw0, hu, hl, rfl⟩)
      · exact Or.inr ((hM.mem_tangents _ ⟨_, h', rfl⟩).2 ⟨w, u, h', hw0, hu, hl, rfl⟩)
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [hf]
    constructor
    · rintro (hv' | hv')
      · have h1 := hKV p hp (hpv ▸ hfc K v hv')
        obtain ⟨w, hw, hrest⟩ := (hK.mem_framing v ⟨p, h1, hpv⟩).1 hv'
        exact ⟨w, hV₁ hw, hrest⟩
      · have h1 := hMV p hp (hpv ▸ hfc M v hv')
        obtain ⟨w, hw, hrest⟩ := (hM.mem_framing v ⟨p, h1, hpv⟩).1 hv'
        exact ⟨w, hV₂ hw, hrest⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      rcases hh w hw hw0 with h' | h'
      · exact Or.inl ((hK.mem_framing _ ⟨_, h', rfl⟩).2 ⟨w, h', hw0, rfl⟩)
      · exact Or.inr ((hM.mem_framing _ ⟨_, h', rfl⟩).2 ⟨w, h', hw0, rfl⟩)

/-- A level in a domain is one in every smaller domain. -/
theorem IsPlanarLevel.restrict {V W : Set Slice} {f : ℂ → ℝ} (h : K.IsPlanarLevel q V f)
    (hq : InjOn q V) (hW : W ⊆ V) : K.IsPlanarLevel q W f := by
  have hback : ∀ {w : ℂ}, ((w, 0) : Slice) ∈ V → q (w, 0) ∈ q '' W → ((w, 0) : Slice) ∈ W := by
    rintro w hw ⟨x, hx, e⟩
    exact hq (hW hx) hw e ▸ hx
  refine ⟨fun p hp => h.mem_carrier p (hW hp), fun v hv => ?_, fun v hv => ?_⟩
  · rw [h.mem_tangents v (image_mono hW hv)]
    refine exists_congr fun w => exists_congr fun u => ⟨?_, ?_⟩
    · rintro ⟨hw, h1, h2, h3, rfl⟩
      exact ⟨hback hw hv, h1, h2, h3, rfl⟩
    · exact fun ⟨hw, hrest⟩ => ⟨hW hw, hrest⟩
  · rw [h.mem_framing v (image_mono hW hv)]
    refine exists_congr fun w => ⟨?_, fun ⟨hw, hrest⟩ => ⟨hW hw, hrest⟩⟩
    rintro ⟨hw, h1, rfl⟩
    exact ⟨hback hw hv, h1, rfl⟩

end SphereLink

namespace Winding

/-- **The oval as a framed link**: a planar level right of `-1`, with its points there. -/
theorem exists_ovalLink {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (hinj : Injective q) (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) :
    ∃ M : SphereLink, M.carrier = q '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
      M.IsPlanarLevel q ovalPart fun w => -straightLevel w := by
  have hγ : ∀ θ, HasDerivAt (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice))
      (deriv ovalPoint θ, (0 : ℝ)) θ := fun θ =>
    ((contDiff_ovalPoint.differentiable (by simp) θ).hasDerivAt).prodMk (hasDerivAt_const θ (0 : ℝ))
  obtain ⟨M, hMt, hMf⟩ := exists_link_of_curve hq hinj himm
    (γ := fun θ => (ovalPoint θ, (0 : ℝ))) (w := fun _ => ((0 : ℂ), (1 : ℝ)))
    (contDiff_ovalPoint.prodMk contDiff_const) contDiff_const
    (fun θ => by simp [periodic_ovalPoint θ]) (fun _ => rfl)
    (fun θ h => deriv_ovalPoint_ne_zero θ (congrArg Prod.fst ((hγ θ).deriv ▸ h)))
    (fun θ c h => by simpa [(hγ θ).deriv] using congrArg Prod.snd h)
    fun s t h => ovalPoint_eq_ovalPoint (congrArg Prod.fst h)
  have hc : M.carrier = q '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨t, a, -, rfl⟩ := (hMt v).1 hv
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, (hMt _).2 ⟨t, 1, one_pos, rfl⟩, rfl⟩
  have hzero : ∀ {w : ℂ}, -1 < w.re → (-straightLevel w = 0 ↔ w ∈ range ovalPoint) := fun {w} hw => by
    rw [mem_range_ovalPoint_iff, neg_eq_zero, (straightLevel_eventuallyEq hw).self_of_nhds]
    exact (and_iff_right hw).symm
  have hd : ∀ θ u, fderiv ℝ (fun z => -straightLevel z) (ovalPoint θ) u =
      -(16 * ovalStretch θ *
        (u.re * (deriv ovalPoint θ).im - u.im * (deriv ovalPoint θ).re)) := fun θ u => by
    rw [fderiv_fun_neg, neg_apply, (straightLevel_eventuallyEq
      (show -1 < (ovalPoint θ).re from (mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩).1)).fderiv_eq,
      fderiv_bandLevel_ovalPoint]
  refine ⟨M, hc, fun p hp => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hc, hinj.mem_set_image, hzero hp]
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨rfl, θ, rfl⟩
    · rintro ⟨h2, θ, hθ⟩
      exact ⟨θ, Prod.ext hθ h2.symm⟩
  · rw [hMt]
    constructor
    · rintro ⟨θ, a, ha, rfl⟩
      have hmem : -1 < (ovalPoint θ).re := (mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩).1
      refine ⟨ovalPoint θ, a • deriv ovalPoint θ, hmem, (hzero hmem).2 ⟨θ, rfl⟩, ?_, ?_, ?_⟩
      · rw [hd]; simp; ring_nf; simp
      · rw [hd]
        have hne := deriv_ovalPoint_ne_zero θ
        have := Complex.normSq_pos.2 hne
        rw [Complex.normSq_apply] at this
        simp
        nlinarith [mul_pos (mul_pos (ovalStretch_pos θ) ha) this]
      · simp [(hγ θ).deriv]
    · rintro ⟨w, u, hw, hw0, hu, hl, rfl⟩
      obtain ⟨θ, rfl⟩ := (hzero hw).1 hw0
      rw [hd, neg_eq_zero, mul_eq_zero, or_iff_right (by positivity [ovalStretch_pos θ]),
        sub_eq_zero] at hu
      rw [hd] at hl
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, zero_add] at hl
      set d := deriv ovalPoint θ
      have hn : 0 < d.re * d.re + d.im * d.im := by
        have := Complex.normSq_pos.2 (deriv_ovalPoint_ne_zero θ)
        rwa [Complex.normSq_apply] at this
      refine ⟨θ, (u.re * d.re + u.im * d.im) / (d.re * d.re + d.im * d.im), div_pos ?_ hn, ?_⟩
      · nlinarith [ovalStretch_pos θ]
      · refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
        rw [(hγ θ).deriv]
        refine Prod.ext (Complex.ext ?_ ?_) ?_
        · simp only [Prod.smul_mk, Complex.smul_re, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
          linear_combination d.im * hu
        · simp only [Prod.smul_mk, Complex.smul_im, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
          linear_combination -d.re * hu
        · simp
  · rw [hMf]
    constructor
    · rintro ⟨θ, rfl⟩
      have hmem : -1 < (ovalPoint θ).re := (mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩).1
      exact ⟨ovalPoint θ, hmem, (hzero hmem).2 ⟨θ, rfl⟩, rfl⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      obtain ⟨θ, rfl⟩ := (hzero hw).1 hw0
      exact ⟨θ, rfl⟩

end Winding

namespace SphereLink

open Winding

/-- **The straight line with the oval.**  A level of the straight line over `-4` and the oval make
the level of the straightened band. -/
theorem IsPlanarLevel.union_oval {q : Slice → S3} {K M U : SphereLink} {V : Set Slice}
    (hK : K.IsPlanarLevel q V fun w => -graphLevel 0 w) (hV : IsOpen V) (hinj : Injective q)
    (hMc : M.carrier = q '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)))
    (hM : M.IsPlanarLevel q ovalPart fun w => -straightLevel w)
    (ht : U.tangents = K.tangents ∪ M.tangents) (hf : U.framing = K.framing ∪ M.framing) :
    U.IsPlanarLevel q V fun w => -straightLevel w := by
  have hline : K.IsPlanarLevel q (V ∩ linePart) fun w => -straightLevel w :=
    (hK.restrict hinj.injOn inter_subset_left).congr (hV.inter isOpen_linePart) hinj.injOn
      (((contDiff_graphLevel 0).differentiable (by simp)).neg)
      ((contDiff_straightLevel.differentiable (by simp)).neg)
      (fun w hw => by
        show Real.sign (-straightLevel w) = Real.sign (-graphLevel 0 w)
        rw [Real.sign_neg, Real.sign_neg, sign_straightLevel (show w.re < -1 from hw.2),
          graphLevel, zero_mul, sub_zero])
      fun w _ h0 => by
        rw [fderiv_fun_neg]
        exact neg_ne_zero.2 (fderiv_straightLevel_ne_zero (neg_eq_zero.1 h0))
  refine IsPlanarLevel.glue hinj.injOn inter_subset_left inter_subset_left
    (V₁ := V ∩ linePart) (V₂ := V ∩ ovalPart) hline (hM.restrict hinj.injOn inter_subset_right)
    (fun p hp hpK => ⟨hp, ?_⟩) (fun p hp hpM => ⟨hp, ?_⟩) (fun w hw hw0 => ?_) ht hf
  · have h := (hK.mem_carrier p hp).1 hpK
    simp only [graphLevel, neg_eq_zero] at h
    show p.1.re < -1
    linarith [h.2]
  · rw [hMc, hinj.mem_set_image] at hpM
    obtain ⟨θ, rfl⟩ := hpM
    exact (mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩).1
  · rcases straightLevel_eq_zero_iff.1 (neg_eq_zero.1 hw0) with h | ⟨h, -⟩
    · exact Or.inl ⟨hw, show w.re < -1 by linarith⟩
    · exact Or.inr ⟨hw, h⟩

end SphereLink

end Lasagna

end
