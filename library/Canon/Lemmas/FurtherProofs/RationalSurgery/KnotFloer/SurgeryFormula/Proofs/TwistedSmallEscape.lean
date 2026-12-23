/-
The escape from the strips of the twisted surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegionsMeet
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallCrossing

/-!
# The escape from the strips

For a small translation the strips lie in a tube about the first curve that misses the middle
halves of the bands of the tunnels and any closed set off the curve, and they miss the band of the
meridian between the heights `-5 / 8` and `1 / 4`.  A point of a strip off the lower circles and
one of the two upper families is joined off these to a point outside: near the corner of a window
along the radius of the tube, where the slot lies off the lower circles, and elsewhere along a
strand of the lower circles, where the graphs are flat.

## Main definitions

* `KnotFloer.SurgeryFormula.halfBands`: the middle halves of the bands of the tunnels.

## Main results

* `KnotFloer.SurgeryFormula.band_notMem_stripRegion`: the band of the meridian.
* `KnotFloer.SurgeryFormula.exists_strip_escape`: the escape.
* `KnotFloer.SurgeryFormula.exists_fibre_escape`: the escape from a tunnel.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- The middle halves of the bands of the tunnels. -/
def halfBands (F : WindingFrame S (t + 1)) : Set S :=
  ⋃ j ∈ ({F.μ}ᶜ : Set (Fin (t + 1))), F.band j '' {p | |p.2| ≤ 1 / 2}

variable {F : WindingFrame S (t + 1)}

/-- A point of the middle half of another band is in the set. -/
theorem band_mem_halfBands {j : Fin (t + 1)} (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2) :
    F.band j p ∈ halfBands F :=
  mem_iUnion₂.2 ⟨j, hj, p, hp, rfl⟩

/-- The middle halves are closed. -/
theorem isClosed_halfBands [T2Space S] : IsClosed (halfBands F) := by
  refine (toFinite _).isClosed_biUnion fun j _ => ?_
  suffices h : F.band j '' {p | |p.2| ≤ 1 / 2} =
      F.band j '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2)) by
    rw [h]
    exact ((isCompact_Icc.prod isCompact_Icc).image (F.isBand j).contMDiff.continuous).isClosed
  refine Subset.antisymm ?_ (image_mono fun p hp => abs_le.2 hp.2)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(toIcoMod Real.two_pi_pos 0 p.1, p.2),
    ⟨⟨(toIcoMod_mem_Ico _ _ _).1, by linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 p.1).2]⟩,
      abs_le.1 hp⟩, ?_⟩
  rw [show toIcoMod Real.two_pi_pos 0 p.1 =
      p.1 + ((-toIcoDiv Real.two_pi_pos 0 p.1 : ℤ) : ℝ) * (2 * π) by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring]
  exact (F.isBand j).periodic_int _ _ _

/-- **A tube about the core** over a closed periodic set of parameters misses a closed set that
the core misses there. -/
theorem exists_band_tube {G : ℝ × ℝ → S} (hG : IsBand G) {Y : Set ℝ} (hY : IsClosed Y)
    (hYp : ∀ y ∈ Y, ∀ k : ℤ, y + k * (2 * π) ∈ Y) {Z : Set S} (hZ : IsClosed Z)
    (hoff : ∀ y ∈ Y, G (y, 0) ∉ Z) :
    ∃ r > 0, ∀ y ∈ Y, ∀ u, |u| ≤ r → G (y, u) ∉ Z := by
  have hopen : ∀ y ∈ Y ∩ Icc 0 (2 * π), ∀ᶠ z in 𝓝 ((0 : ℝ), y), G (z.2, z.1) ∉ Z := fun y hy =>
    (hG.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
      (x := ((0 : ℝ), y)) |>.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds (hoff y hy.1))
  obtain ⟨g, hg, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc.inter_left hY).eventually_forall_of_forall_eventually
      (P := fun u y => G (y, u) ∉ Z) hopen)
  refine ⟨g / 2, half_pos hg, fun y hy u hu => ?_⟩
  set k := toIcoDiv Real.two_pi_pos 0 y
  have hk : toIcoMod Real.two_pi_pos 0 y = y + ((-k : ℤ) : ℝ) * (2 * π) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 y
  rw [hk] at hmem
  rw [← hG.periodic_int (-k) y u]
  exact hball (by rw [Real.dist_eq, sub_zero]; linarith) _
    ⟨hYp y hy _, hmem.1, by linarith [hmem.2]⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ ρ : ℝ} {γ δ : Circle → S}
  {G : ℝ × ℝ → S}

/-- A point of a strip has height less than `r` in the tube. -/
theorem notMem_stripRegion {r : ℝ} (hG : IsBand G) (hr : r ≤ 1) {x : ℝ × ℝ} (hx : |x.2| < 1)
    (hxr : r ≤ |x.2|) : G x ∉ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r := by
  rintro ⟨w, y, hy, -, -, -, hyr⟩
  rw [(hG.injective y x (hyr.trans_le hr) hx hy).1] at hyr
  exact hyr.not_ge hxr

/-- **The strips miss the band of the meridian** between the heights `-5 / 8` and `1 / 4`. -/
theorem band_notMem_stripRegion (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G) {r : ℝ} (hr : r ≤ 1)
    (hθ₀ : 1 / 4 < cornerHeight m a c) {s θ : ℝ} (hθ : θ ∈ Ioc (-(5 / 8) : ℝ) (1 / 4)) :
    F.band F.μ (s, θ) ∉ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r := by
  rintro ⟨w, x, hx, hzone, hlo, -, hxr⟩
  have e := congrArg ι hx
  rw [hG.apply_eq x (hxr.trans_le hr), W.level_band _ (show |((s, θ) : ℝ × ℝ).2| < 1 from
    abs_lt.2 ⟨by simp only; linarith [hθ.1], by simp only; linarith [hθ.2]⟩)] at e
  obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 e
  simp only at hk
  have hδ := W.pos
  have hθ' : δ₀ * (-(5 / 8)) < δ₀ * θ ∧ δ₀ * θ ≤ δ₀ * (1 / 4) :=
    ⟨mul_lt_mul_of_pos_left hθ.1 hδ, mul_le_mul_of_nonneg_left hθ.2 hδ.le⟩
  have hθ₀' : δ₀ * (1 / 4) < δ₀ * cornerHeight m a c := mul_lt_mul_of_pos_left hθ₀ hδ
  rcases le_or_gt w k with h | h
  · have h' : (w : ℝ) * (2 * π) ≤ k * (2 * π) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) Real.two_pi_pos.le
    linarith [hzone.2]
  · have h1 : (k : ℝ) + 1 ≤ w := by exact_mod_cast h
    have h' := mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
    linarith

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- In the middle half of a tunnel a family of graphs over the cores with a curve that misses it
is the graph. -/
theorem band_mem_circleSet_iff {A : Fin (t + 1) → Circle → S} {f : ℝ → ℝ}
    (hf : Periodic f (2 * π)) (hfb : ∀ r, |f r| ≤ 1 / 2)
    (hA : ∀ i, i ≠ F.μ → ∀ r, A i (Circle.exp r) = F.band i (r, f r)) {j : Fin (t + 1)}
    (hj : j ≠ F.μ) (hne : ∀ x : ℝ × ℝ, |x.2| ≤ 1 / 2 → ∀ v, F.band j x ≠ A F.μ v) (s : ℝ) {w : ℝ}
    (hw : |w| ≤ 1 / 2) : F.band j (s, w) ∈ circleSet A ↔ w = f s := by
  refine ⟨fun hm => ?_, fun he => mem_iUnion.2 ⟨j, Circle.exp s, by rw [hA j hj, he]⟩⟩
  obtain ⟨i, v, hv⟩ := mem_iUnion.1 hm
  rcases eq_or_ne i F.μ with rfl | hi
  · exact absurd hv.symm (hne (s, w) hw v)
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  rw [hA i hi] at hv
  have hr1 : |f r| < 1 := (hfb r).trans_lt (by norm_num)
  obtain rfl := F.band_disjoint i j _ _ hr1 (hw.trans_lt (by norm_num)) hv
  obtain ⟨h2, l, hl⟩ := (F.isBand i).injective (r, f r) (s, w) hr1
    (hw.trans_lt (by norm_num)) hv
  simp only at h2 hl
  rw [← h2, show r = s + (l : ℤ) * (2 * π) by linarith, hf.int_mul]

omit [RiemannSurface S] in
/-- **The escape from a tunnel**: a point of the middle half off the lower circles and a graph is
joined off these along its fibre to an edge of the half. -/
theorem exists_fibre_escape {C : Set S} {j : Fin (t + 1)} {s v f : ℝ} (hv : |v| < 1 / 2)
    (hf : ∀ w : ℝ, |w| ≤ 1 / 2 → (F.band j (s, w) ∈ C ↔ w = f))
    (hoff : F.band j (s, v) ∉ circleSet F.lower ∪ C) :
    ∃ w : ℝ, |w| = 1 / 2 ∧
      F.band j (s, w) ∈ connectedComponentIn (circleSet F.lower ∪ C)ᶜ (F.band j (s, v)) := by
  have key : ∀ w : ℝ, |w| = 1 / 2 → (∀ w' ∈ uIcc v w, w' ≠ f) →
      F.band j (s, w) ∈ connectedComponentIn (circleSet F.lower ∪ C)ᶜ (F.band j (s, v)) := by
    intro w hw hne
    refine (isPreconnected_uIcc.image (fun w' => F.band j (s, w'))
      ((F.isBand j).contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn
      ⟨v, left_mem_uIcc, rfl⟩ ?_ ⟨w, right_mem_uIcc, rfl⟩
    rintro _ ⟨w', hw', rfl⟩ hm
    have hw2 : |w'| ≤ 1 / 2 := by
      obtain ⟨a1, a2⟩ := abs_lt.1 hv
      obtain ⟨b1, b2⟩ := abs_le.1 hw.le
      exact abs_le.2 ⟨(le_min a1.le b1).trans hw'.1, hw'.2.trans (max_le a2.le b2)⟩
    rcases hm with hm | hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      refine hoff (Or.inl (mem_iUnion.2 ⟨i, ?_⟩))
      exact ((F.isRadial j).mem_iff i (s, v) (hv.trans (by norm_num))).2
        (((F.isRadial j).mem_iff i (s, w') (hw2.trans_lt (by norm_num))).1 hi)
    · exact hne w' hw' ((hf w' hw2).1 hm)
  have hvf : v ≠ f := fun h => hoff (Or.inr ((hf v hv.le).2 h))
  obtain ⟨v1, v2⟩ := abs_lt.1 hv
  rcases lt_or_gt_of_ne hvf with hlt | hgt
  · exact ⟨_, by norm_num, key (-(1 / 2)) (by norm_num) fun w hw =>
      (lt_of_le_of_lt (hw.2.trans (max_le le_rfl v1.le)) hlt).ne⟩
  · exact ⟨_, by norm_num, key (1 / 2) (by norm_num) fun w hw =>
      (lt_of_lt_of_le hgt ((le_min le_rfl v2.le).trans hw.1)).ne'⟩

/-- **The escape from the strips.**  For a closed set off the first curve there are a height and a
bound on the translations below which the tube misses it and the middle halves, and a point of
the strips off the lower circles and either upper family is joined off these to a point outside
the strips and the middle halves. -/
theorem exists_strip_escape (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η
      (fun j θ => b + turnLevel q n ε j θ) γ) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G) {Z : Set S} (hZ : IsClosed Z)
    (hZγ : Disjoint Z (range γ)) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, (∀ x : ℝ × ℝ, |x.2| < r₀ → G x ∉ Z ∪ halfBands F) ∧
      ∃ c₁ > 0, ∀ (m a : ℕ) (c φ : ℝ) (δ : Circle → S),
        IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ → -c < c₁ →
        ∀ C, (C = circleSet (shiftedFamily F φ γ) ∨ C = circleSet (fractionalFamily F δ)) →
        ∀ p ∈ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀, p ∉ circleSet F.lower ∪ C →
          ∃ p' ∈ connectedComponentIn (circleSet F.lower ∪ C)ᶜ p,
            p' ∉ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀ ∧ p' ∉ halfBands F := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hγ.strands.pos
  have hδ := hγ.frame.pos
  have hlow : IsCurveFamily F.lower := F.isCurveFamily_lower
  have hlowc : IsClosed (circleSet F.lower) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hlow.continuous j)).isClosed
  have hS := (hγ.strands.isAngleStrands hγ.frame hγ.injective).isSlopeLevel (a₀ := a₀)
    hγ.frame.pos hγ.frame.le_one
  have hax : ∀ s, γ (Circle.exp s) = G (s, 0) :=
    hG.apply_zero hγ.injective hS hγ.curve.apply_eq
  -- the tube about the curve
  obtain ⟨R, hR, htube⟩ := exists_band_tube hG.isBand isClosed_univ (fun _ _ _ => mem_univ _)
    (hZ.union (isClosed_halfBands (F := F))) (fun y _ h => by
      rw [← hax] at h
      rcases h with h | h
      · exact disjoint_left.1 hZγ h (mem_range_self _)
      · obtain ⟨j, hj, x, hx, he⟩ := mem_iUnion₂.1 h
        exact hγ.curve.band_ne hγ.strands hγ.frame hγ.injective hγ.gap hγ.slots hj
          (hx.trans (by norm_num)) _ he)
  -- near the corners the slot lies off the lower circles
  set Y₀ : Set ℝ := (fun y : ℝ => Circle.exp ((q : ℝ) * y - a₀)) ⁻¹'
    (Circle.exp '' Icc (-(δ₀ * (9 / 16))) (-(δ₀ * (1 / 4)))) with hY₀
  obtain ⟨R₂, hR₂, htube₂⟩ := exists_band_tube hG.isBand (Y := Y₀)
    ((isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
      (Circle.exp.continuous.comp (by fun_prop)))
    (fun y hy k => by
      simp only [hY₀, mem_preimage] at hy ⊢
      convert hy using 1
      exact Circle.exp_eq_exp.2 ⟨k * q, by push_cast; ring⟩)
    hlowc (fun y hy h => by
      obtain ⟨x, hx, he⟩ := hy
      obtain ⟨w, hw⟩ := Circle.exp_eq_exp.1 he
      set θ := -x / δ₀ with hθdef
      have hxθ : δ₀ * θ = -x := mul_div_cancel₀ _ hδ.ne'
      have hθ : θ ∈ Icc (1 / 4 : ℝ) (9 / 16) := by
        constructor <;> nlinarith [hx.1, hx.2]
      rw [show y = (a₀ + ((-w : ℤ) : ℝ) * (2 * π) - δ₀ * θ) / q by
          rw [eq_div_iff hq.ne', hxθ]; push_cast; linarith, ← hax,
        hγ.curve.apply_exp_band hγ.strands hγ.frame hγ.injective _
          (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)] at h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have hlev := ((F.isRadial F.μ).mem_iff i (_, θ)
        (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).1 hi
      simp only at hlev
      rw [turnLevel_of_le (by linarith [hθ.2])] at hlev
      obtain ⟨k, hk⟩ := hγ.slots (n * -w)
      refine (hγ.gap.level i _ hlev (2 * k)).not_gt ?_
      rw [show b + slotLevel q ε (n * -w) - (F.s₀ + ((2 * k : ℤ) : ℝ) * π) =
        b + slotLevel q ε (n * -w) - k * (2 * π) - F.s₀ by push_cast; ring]
      exact hk)
  -- the strands of the lower circles near the curve
  obtain ⟨η', P', hle, hP'⟩ := hγ.gap.exists_band
  obtain ⟨⟨rb, L⟩, hst, hrb, hL⟩ : ∃ p : ℝ × ℝ,
      (∀ s, HS.HasStrands G (circleSet F.lower) p.1 p.2 s) ∧
      p.1 ∈ Ioo 0 (min R (δ₀ / (16 * q))) ∧ 0 ≤ p.2 :=
    ((HS.eventually_hasStrands hG.isBand hlow
      ((hγ.curve.isSmoothEmbedding.contMDiff.comp contMDiff_circleExp).of_le (by simp)) hax
      fun k u v he => hγ.curve.crosses_lower hγ.strands hγ.frame hγ.injective hP'
        (fun j => (hγ.slots j).imp fun k hk => hk.trans_le hle) hγ.steep he).and
      (prod_mem_prod (Ioo_mem_nhdsGT (lt_min hR (by positivity))) (eventually_ge_atTop 0))).exists
  simp only at hst hrb hL
  have hrbR : rb < R := hrb.2.trans_le (min_le_left _ _)
  have hrbq : (q : ℝ) * rb < δ₀ / 16 := by
    have := mul_lt_mul_of_pos_left (hrb.2.trans_le (min_le_right _ _)) hq
    rwa [show (q : ℝ) * (δ₀ / (16 * q)) = δ₀ / 16 by field_simp] at this
  set rv := min (min R R₂) (1 / 2)
  have hrv : 0 < rv := lt_min (lt_min hR hR₂) (by norm_num)
  set r₀ := min rv (rb / (4 * (L + 1))) / 2 with hr₀def
  have hr₀ : 0 < r₀ := half_pos (lt_min hrv (div_pos hrb.1 (by positivity)))
  have hr₀v : 2 * r₀ ≤ rv := by
    rw [hr₀def]
    linarith [min_le_left rv (rb / (4 * (L + 1)))]
  have hr₀b : 3 * r₀ < rb ∧ L * (3 * r₀) < rb := by
    have h1 : 8 * r₀ * (L + 1) ≤ rb := by
      have h2 : 2 * r₀ ≤ rb / (4 * (L + 1)) := by
        rw [hr₀def]
        linarith [min_le_right rv (rb / (4 * (L + 1)))]
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    constructor <;> nlinarith [mul_nonneg hr₀.le hL, hrb.1]
  have hrvR : rv ≤ R ∧ rv ≤ R₂ ∧ rv < 1 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hhalf : ∀ x : ℝ × ℝ, |x.2| ≤ R → G x ∉ Z ∪ halfBands F := fun x hx =>
    htube x.1 trivial x.2 hx
  set M := 1 / (L + 1)
  have hM : 0 < M := by positivity
  have hML : M * L < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  obtain ⟨c₁, hc₁, hsmall⟩ := exists_stripHeight_small hγ hε hεq hG.pos (lt_min hM one_pos)
  refine ⟨r₀, ⟨hr₀, by linarith [hrvR.2.2]⟩, fun x hx => hhalf x (by linarith [hrvR.1]),
    c₁, hc₁, fun m a c φ δ D hc C hC => ?_⟩
  have hθ₀ := D.cornerHeight_spec.1
  have hlow1 : ∀ (w : ℤ) (y : ℝ), (q : ℝ) * y ∈ stripZone a₀ δ₀ (cornerHeight m a c) w →
      |stripHeight a₀ δ₀ σ q n m a ε b c ρ w y| < 1 := fun w y hy =>
    ((hsmall m a c φ δ D hc w y).1 hy).trans_le (min_le_right _ _)
  -- the family is one graph in each zone
  obtain ⟨h, hh, hCh, hhd⟩ : ∃ h : ℤ → ℝ → ℝ, (∀ w, Differentiable ℝ (h w)) ∧
      (∀ (w : ℤ) (x : ℝ × ℝ), (q : ℝ) * x.1 ∈ stripZone a₀ δ₀ (cornerHeight m a c) w →
        |x.2| ≤ R → |x.2| < 1 → (G x ∈ C ↔ x.2 = h w x.1)) ∧
      ∀ (w : ℤ) (y : ℝ), (q : ℝ) * y ∈
        Ioo (a₀ + (w - 1) * (2 * π) + δ₀ / 2) (a₀ + w * (2 * π) - δ₀ / 2) →
          |deriv (h w) y| ≤ M := by
    have hother : ∀ {A : Fin (t + 1) → Circle → S} {f : ℝ → ℝ}, (∀ s, |f s| ≤ 1 / 2) →
        (∀ j, j ≠ F.μ → ∀ s, A j (Circle.exp s) = F.band j (s, f s)) →
        ∀ x : ℝ × ℝ, |x.2| ≤ R → G x ∈ circleSet A → G x ∈ range (A F.μ) := by
      intro A f hf hA x hx hm
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · obtain ⟨u, hu⟩ := hj
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [hA j hne] at hu
        exact absurd (Or.inr (hu ▸ band_mem_halfBands hne (p := (s, f s)) (hf s))) (hhalf x hx)
    rcases hC with rfl | rfl
    · refine ⟨fun _ _ => 0, fun _ => differentiable_const _, fun w x _ hxR hx1 => ⟨fun hm => ?_,
        fun he => ?_⟩, fun w y _ => by simp [hM.le]⟩
      · refine D.first_only hG hx1 ?_
        rw [← shiftedFamily_self (F := F) φ γ]
        exact hother (fun s => ((shiftHeight_spec φ).2.2 s).trans (by norm_num))
          (fun j hj => shiftedFamily_exp φ γ hj) x hxR hm
      · refine mem_iUnion.2 ⟨F.μ, Circle.exp x.1, ?_⟩
        rw [shiftedFamily_self, D.first_apply hG]
        exact congrArg G (Prod.ext rfl he.symm)
    · refine ⟨stripHeight a₀ δ₀ σ q n m a ε b c ρ,
        fun w => (D.contDiff_stripHeight w).differentiable (by simp),
        fun w x hz hxR hx1 => ⟨fun hm => ?_, fun he => ?_⟩,
        fun w y hy => ((hsmall m a c φ δ D hc w y).2 hy).le.trans (min_le_left _ _)⟩
      · refine D.eq_stripHeight_of_mem hG hlow1 hz hx1 ?_
        rw [← fractionalFamily_self (F := F) δ]
        exact hother (fun s => (translateHeight_spec.2.2 s).trans (by norm_num))
          (fun j hj => fractionalFamily_exp δ hj) x hxR hm
      · refine mem_iUnion.2 ⟨F.μ, Circle.exp x.1, ?_⟩
        rw [fractionalFamily_self, D.second_apply hG (hlow1 w x.1 hz), ← he]
  rintro _ ⟨w, x, rfl, hzone, hlo, -, hxr⟩ hoff
  have hfin : ∀ x' : ℝ × ℝ, r₀ ≤ |x'.2| → |x'.2| ≤ rv →
      G x' ∉ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀ ∧ G x' ∉ halfBands F := fun x' h1 h2 =>
    ⟨notMem_stripRegion hG.isBand (by linarith [hrvR.2.2]) (h2.trans_lt hrvR.2.2) h1,
      fun hm => hhalf x' (h2.trans hrvR.1) (Or.inr hm)⟩
  rcases le_or_gt (a₀ + w * (2 * π) - δ₀ * (9 / 16)) ((q : ℝ) * x.1) with hθ | hθ
  · -- along the radius of the tube
    have hY : x.1 ∈ Y₀ := by
      refine ⟨q * x.1 - a₀ - w * (2 * π), ⟨by linarith, ?_⟩,
        Circle.exp_eq_exp.2 ⟨-w, by push_cast; ring⟩⟩
      have := mul_lt_mul_of_pos_left hθ₀.1 hδ
      linarith [hzone.2]
    have key : ∀ e : ℝ, |e| = rv → (∀ u ∈ uIcc x.2 e, u ≠ h w x.1) →
        ∃ p' ∈ connectedComponentIn (circleSet F.lower ∪ C)ᶜ (G x),
          p' ∉ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀ ∧ p' ∉ halfBands F := fun e he hne => by
      refine ⟨G (x.1, e), (isPreconnected_uIcc.image (fun u => G (x.1, u))
        (hG.isBand.contMDiff.continuous.comp
          (by fun_prop)).continuousOn).subset_connectedComponentIn
        ⟨x.2, left_mem_uIcc, rfl⟩ ?_ ⟨e, right_mem_uIcc, rfl⟩, hfin _ ?_ ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ hm
        have hu' : |u| ≤ rv := by
          obtain ⟨h1, h2⟩ := hu
          obtain ⟨a1, a2⟩ := abs_lt.1 hxr
          obtain ⟨b1, b2⟩ := abs_le.1 he.le
          exact abs_le.2 ⟨(le_min (by linarith) b1).trans h1,
            h2.trans (max_le (by linarith) b2)⟩
        rcases hm with hm | hm
        · exact htube₂ x.1 hY u (hu'.trans hrvR.2.1) hm
        · exact hne u hu ((hCh w (x.1, u) hzone (hu'.trans hrvR.1)
            (hu'.trans_lt hrvR.2.2)).1 hm)
      · rw [he]
        linarith
      · rw [he]
    have hxne : x.2 ≠ h w x.1 := fun e => hoff (Or.inr ((hCh w x hzone
      (by linarith [hrvR.1]) (by linarith [hrvR.2.2])).2 e))
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · refine key (-rv) (by rw [abs_neg, abs_of_pos hrv]) fun u hu =>
        ne_of_lt (lt_of_le_of_lt ?_ hlt)
      exact hu.2.trans (max_le le_rfl (by linarith [(abs_lt.1 hxr).1]))
    · refine key rv (abs_of_pos hrv) fun u hu => (ne_of_lt (lt_of_lt_of_le hgt ?_)).symm
      exact le_trans (le_min le_rfl (by linarith [(abs_lt.1 hxr).2])) hu.1
  · -- along a strand of the lower circles
    have hbox : ∀ y, |y - x.1| < rb → (q : ℝ) * y ∈
        Ioo (a₀ + (w - 1) * (2 * π) + δ₀ / 2) (a₀ + w * (2 * π) - δ₀ / 2) := fun y hy => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hy
      have h3 := mul_lt_mul_of_pos_left h1 hq
      have h4 := mul_lt_mul_of_pos_left h2 hq
      constructor <;> linarith
    have hzone' : ∀ y, |y - x.1| < rb →
        (q : ℝ) * y ∈ stripZone a₀ δ₀ (cornerHeight m a c) w := fun y hy =>
      ⟨(hbox y hy).1.le, by
        have := mul_lt_mul_of_pos_left hθ₀.2 hδ
        linarith [(hbox y hy).2]⟩
    have hLip : ∀ y, |y - x.1| < rb → |h w y - h w x.1| ≤ M * |y - x.1| := fun y hy =>
      (convex_Ioo (x.1 - rb) (x.1 + rb)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hh w z) (fun z hz => hhd w z (hbox z (abs_lt.2
          ⟨by linarith [hz.1], by linarith [hz.2]⟩)))
        ⟨by linarith [hrb.1], by linarith [hrb.1]⟩
        ⟨by linarith [(abs_lt.1 hy).1], by linarith [(abs_lt.1 hy).2]⟩
    obtain ⟨p', h1, h2, -, hp'⟩ := HS.exists_edge (A := circleSet F.lower) (C := C) (p := x)
      hG.isBand.contMDiff.continuous.continuousOn (hst x.1) hM.le hLip hML
      (fun z hz hz' => hCh w z (hzone' _ hz) (hz'.le.trans hrbR.le)
        (hz'.trans (lt_of_lt_of_le hrb.2 ((min_le_right _ _).trans (by
          rw [div_le_one (by positivity)]
          nlinarith [hγ.frame.le_one, show (1 : ℝ) ≤ q by exact_mod_cast hγ.strands.pos])))))
      hr₀ hr₀b.1 hr₀b.2 hL hxr.le hoff
    exact ⟨G p', hp', hfin p' h1.le (h2.trans hr₀v)⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
