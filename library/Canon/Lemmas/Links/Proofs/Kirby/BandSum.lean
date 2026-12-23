import Canon.Lemmas.Links.Proofs.Kirby.BandSum.OfChart
import Canon.Lemmas.Links.Proofs.Kirby.BandSum.ToChart

/-!
# Two definitions of a band sum

`Kirby.IsBandSum` is a relation between a band and the images of three knots. `Canon.IsBandSum` is
a relation between a chart of space that makes the band flat and three closed curves with framings
that are vertical in the chart. For knots in space they agree, with one exception: in
`Canon.IsBandSum` the sum may cross the sides of the band. The file `BandSum.Crossing` has a band
sum of this kind.

## Main results

* `Published.Links.BandSum.exists_isBandSum_iff`: the comparison.
* `Published.Links.BandSum.isBandSum_iff_isVerticalFraming`: the comparison for a given chart and
  given framings.
-/

noncomputable section

open Set Filter Function Canon Kirby
open scoped Topology ContDiff Manifold Real

namespace Published.Links.BandSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The curve of a knot is an embedded loop. -/
theorem isEmbeddedLoop_loop (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsEmbeddedLoop (loop K) where
  smooth := K.toPeriodOne.smooth (0 : Fin 1)
  periodic := K.toPeriodOne.periodic (0 : Fin 1)
  deriv_ne_zero := K.toPeriodOne.deriv_ne_zero (0 : Fin 1)
  eq_imp s t e := (K.toPeriodOne.eq_imp (0 : Fin 1) (0 : Fin 1) s t e).2

/-- The velocity of a loop in the opposite direction. -/
theorem deriv_comp_sign (γ : ℝ → E3) (r t : ℝ) :
    deriv (fun t ↦ γ (r * t)) t = r • deriv γ (r * t) :=
  deriv_comp_mul_left r γ t

/-- An embedded loop run through in either direction. -/
theorem isEmbeddedLoop_comp_sign {γ : ℝ → E3} (h : IsEmbeddedLoop γ) {r : ℝ} (hr : r = 1 ∨ r = -1) :
    IsEmbeddedLoop fun t ↦ γ (r * t) where
  smooth := h.smooth.comp (contDiff_const.mul contDiff_id)
  periodic t := by
    rcases hr with rfl | rfl
    · simpa using h.periodic t
    · simp only [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring]
      exact h.periodic.sub_eq _
  deriv_ne_zero t := by
    rw [deriv_comp_sign]
    exact smul_ne_zero (by rcases hr with rfl | rfl <;> norm_num) (h.deriv_ne_zero _)
  eq_imp s t e := by
    obtain ⟨k, hk⟩ := h.eq_imp _ _ e
    rcases hr with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩

/-- A framed loop run through in either direction. -/
theorem isFramedLoop_comp_sign {γ u : ℝ → E3} (h : IsFramedLoop γ u) {r : ℝ}
    (hr : r = 1 ∨ r = -1) : IsFramedLoop (fun t ↦ γ (r * t)) fun t ↦ u (r * t) := by
  have hγ := isEmbeddedLoop_comp_sign
    ⟨h.smooth, h.simple.periodic, h.deriv_ne_zero, h.simple.eq_imp⟩ hr
  refine ⟨⟨hγ.smooth.continuous, hγ.periodic, hγ.eq_imp⟩, hγ.smooth, hγ.deriv_ne_zero,
    h.isFraming.smooth.comp (contDiff_const.mul contDiff_id), fun t ↦ ?_, fun t c ↦ ?_⟩
  · rcases hr with rfl | rfl
    · simpa using h.isFraming.periodic t
    · rw [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring]
      exact h.isFraming.periodic.sub_eq _
  · rw [deriv_comp_sign, smul_smul]
    exact h.isFraming.ne_smul_deriv _ _

/-- A summand of a band sum with a field may be run through in the opposite direction. -/
theorem isFramedLoop_of_comp_sign {γ u : ℝ → E3} {r : ℝ} (hr : r = 1 ∨ r = -1)
    (h : IsFramedLoop (fun t ↦ γ (r * t)) fun t ↦ u (r * t)) : IsFramedLoop γ u := by
  have hrr (t : ℝ) : r * (r * t) = t := by rcases hr with rfl | rfl <;> ring
  simpa only [hrr] using isFramedLoop_comp_sign h hr

/-- A loop has the same image in either direction. -/
theorem range_comp_sign (γ : ℝ → E3) {r : ℝ} (hr : r = 1 ∨ r = -1) :
    range (fun t ↦ γ (r * t)) = range γ :=
  (show Surjective fun t : ℝ ↦ r * t from fun t ↦
    ⟨r * t, by rcases hr with rfl | rfl <;> simp⟩).range_comp γ

/-- Summands of a band sum with a field may be run through in the opposite direction. -/
theorem isBandSum_of_comp_sign {φ F : E3 → E3} {γ₁ γ₂ γ : ℝ → E3} {r₁ r₂ : ℝ}
    (hr₁ : r₁ = 1 ∨ r₁ = -1) (hr₂ : r₂ = 1 ∨ r₂ = -1)
    (h : Canon.IsBandSum φ (fun t ↦ γ₁ (r₁ * t)) (fun t ↦ F (γ₁ (r₁ * t))) (fun t ↦ γ₂ (r₂ * t))
      (fun t ↦ F (γ₂ (r₂ * t))) γ fun t ↦ F (γ t)) :
    Canon.IsBandSum φ γ₁ (fun t ↦ F (γ₁ t)) γ₂ (fun t ↦ F (γ₂ t)) γ fun t ↦ F (γ t) := by
  have hrr {r : ℝ} (hr : r = 1 ∨ r = -1) (t : ℝ) : r * (r * t) = t := by
    rcases hr with rfl | rfl <;> ring
  refine ⟨h.chart, isFramedLoop_of_comp_sign hr₁ h.loop₁, isFramedLoop_of_comp_sign hr₂ h.loop₂,
    h.loop, ?_, ?_, ?_, h.inside, ?_, ?_, ?_, h.vertical, fun t s _ e ↦ congrArg F e,
    fun t s _ e ↦ congrArg F e⟩
  · rw [← range_comp_sign γ₁ hr₁]
    exact h.side₁
  · rw [← range_comp_sign γ₂ hr₂]
    exact h.side₂
  · rw [← range_comp_sign γ₁ hr₁, ← range_comp_sign γ₂ hr₂]
    exact h.disjoint
  · rw [← range_comp_sign γ₁ hr₁, ← range_comp_sign γ₂ hr₂]
    exact h.outside
  · intro t q hq e
    simpa only [hrr hr₁] using h.vertical₁ (r₁ * t) q hq (by simpa only [hrr hr₁] using e)
  · intro t q hq e
    simpa only [hrr hr₂] using h.vertical₂ (r₂ * t) q hq (by simpa only [hrr hr₂] using e)

/-- The curves of a band sum of knots, the summands run through in the direction of the sum. -/
theorem exists_bandCurves {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : Kirby.IsBandSum b K₁ K₂ K) :
    ∃ r₁ r₂ : ℝ, (r₁ = 1 ∨ r₁ = -1) ∧ (r₂ = 1 ∨ r₂ = -1) ∧
      BandCurves (fun t ↦ loop K₁ (r₁ * t)) (fun t ↦ loop K₂ (r₂ * t)) (loop K) b ∧
      ∀ x y : ℝ, x = 0 ∨ x = 1 → y ∈ Ioo 0 1 → b (x, y) ∉ range (loop K) := by
  obtain ⟨⟨hb, hinj, hd, hl, hr⟩, hdis, hsub, hleft, hright, hav⟩ := h
  have hb' : ContDiff ℝ ∞ b := hb.contDiff
  have hmem {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      ((x, y) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
    rcases hx with rfl | rfl <;> simp [Prod.le_def, hy.1, hy.2]
  have havoid (x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
      b (x, y) ∉ range (loop K) := by
    rw [range_loop]
    exact fun h ↦ disjoint_left.1 hav h ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  -- the directions of the summands
  have hdir {J : Knot.Link (𝓡 3) E3 1} {x : ℝ} (hx : x = 0 ∨ x = 1)
      (hJ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ J.carrier ↔ p.1 = x)
      (hJK : J.carrier \ b '' {p | p.1 = x ∧ p.2 ∈ Ioo 0 1} ⊆ K.carrier) :
      ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ s t, loop K s = loop J t →
        ∃ c : ℝ, 0 < c ∧ deriv (loop K) s = c • r • deriv (loop J) t := by
    refine exists_direction (σ := fun y ↦ b (x, y)) (isEmbeddedLoop_loop J) (isEmbeddedLoop_loop K)
      (hb'.comp (contDiff_const.prodMk contDiff_id)) (fun y hy h0 ↦ ?_) (fun y hy z hz e ↦ ?_)
      (fun y hy ↦ ?_) (fun t ht ↦ ?_) fun y hy ↦ havoid x y hx hy
    · have hl : HasDerivAt (fun y : ℝ ↦ ((x, y) : ℝ × ℝ)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
      have hbl : HasDerivAt (fun y ↦ b (x, y)) (fderiv ℝ b (x, y) (0, 1)) y :=
        (hb'.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hl
      rw [hbl.deriv, ← mfderiv_eq_fderiv] at h0
      exact one_ne_zero (congrArg Prod.snd (hd _ (hmem hx hy) (h0.trans (map_zero _).symm)))
    · exact congrArg Prod.snd (hinj (hmem hx hy) (hmem hx hz) e)
    · rw [range_loop]
      exact (hJ _ (hmem hx hy)).2 rfl
    · rw [range_loop]
      refine hJK ⟨loop_mem J t, fun ⟨⟨x', y⟩, ⟨hx', hy⟩, e⟩ ↦ ht ⟨y, hy, ?_⟩⟩
      rw [← e, ← show x' = x from hx']
  obtain ⟨r₁, hr₁, hc₁⟩ := hdir (.inl rfl) hl hleft
  obtain ⟨r₂, hr₂, hc₂⟩ := hdir (.inr rfl) hr hright
  exact ⟨r₁, r₂, hr₁, hr₂,
    { left := isEmbeddedLoop_comp_sign (isEmbeddedLoop_loop K₁) hr₁
      right := isEmbeddedLoop_comp_sign (isEmbeddedLoop_loop K₂) hr₂
      sum := isEmbeddedLoop_loop K
      smooth := hb'
      injOn := hinj
      injective_fderiv := fun p hp ↦ by rw [← mfderiv_eq_fderiv]; exact hd p hp
      mem_left := fun p hp ↦ by rw [range_comp_sign _ hr₁, range_loop]; exact hl p hp
      mem_right := fun p hp ↦ by rw [range_comp_sign _ hr₂, range_loop]; exact hr p hp
      ne := fun s t e ↦ disjoint_left.1 hdis (loop_mem K₁ _) (e ▸ loop_mem K₂ _)
      sum_subset := fun θ ↦ by
        rw [range_comp_sign _ hr₁, range_comp_sign _ hr₂, range_loop, range_loop]
        exact hsub (loop_mem K θ)
      left_subset := fun t ht ↦ range_loop K ▸ hleft ⟨loop_mem K₁ _, ht⟩
      right_subset := fun t ht ↦ range_loop K ▸ hright ⟨loop_mem K₂ _, ht⟩
      left_codirected := fun s t e ↦ by rw [deriv_comp_sign]; exact hc₁ s _ e
      right_codirected := fun s t e ↦ by rw [deriv_comp_sign]; exact hc₂ s _ e }, havoid⟩

/-- **A band sum has a chart and framings.** Let `K` be a band sum of the knots `K₁` and `K₂` in
space in the sense of `Kirby.IsBandSum`. Then a chart of the band and framings of the three knots
present it as a band sum in the sense of `Canon.IsBandSum` that stays between the sides of the
band. -/
theorem exists_chart {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : Kirby.IsBandSum b K₁ K₂ K) :
    ∃ φ u₁ u₂ u, Canon.IsBandSum φ (loop K₁) u₁ (loop K₂) u₂ (loop K) u ∧
      StaysBetween φ K.carrier := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hB, hav⟩ := exists_bandCurves h
  obtain ⟨B⟩ := hB.exists_sides isClosed_empty fun _ _ ↦ notMem_empty _
  obtain ⟨F, -, hF⟩ := exists_field B hB
  exact ⟨B.ψ, _, _, _, isBandSum_of_comp_sign hr₁ hr₂ hF, fun q hq hqK ↦
    lt_one_or_end B hB hav hq (range_loop K ▸ hqK)⟩

/-- **The two definitions of a band sum.** A knot `K` in space is a band sum of the knots `K₁` and
`K₂` along some band, in the sense of `Kirby.IsBandSum`, exactly when a chart of space and framings
of the three knots make it a band sum in the sense of `Canon.IsBandSum` that stays between the two
sides of the band. -/
theorem exists_isBandSum_iff (K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ b, Kirby.IsBandSum b K₁ K₂ K) ↔
      ∃ φ u₁ u₂ u, Canon.IsBandSum φ (loop K₁) u₁ (loop K₂) u₂ (loop K) u ∧
        StaysBetween φ K.carrier :=
  ⟨fun ⟨_, h⟩ ↦ exists_chart h, fun ⟨φ, _, _, _, h, h'⟩ ↦
    ⟨chartBand φ, isBandSum_chartBand h h'⟩⟩

/-- What `Canon.IsBandSum` asks of its chart and its framings: the knots `K₁` and `K₂` run through
the cube of the chart `φ` along the two sides of the band, and `u₁`, `u₂` and `u` are framings of
`K₁`, `K₂` and `K` that are vertical in the plane of the band and agree outside the cube. -/
structure IsVerticalFraming (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (u₁ u₂ u : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  chart : IsBandChart φ
  side₁ : φ ⁻¹' K₁.carrier ∩ bandCube = bandSide (-1)
  side₂ : φ ⁻¹' K₂.carrier ∩ bandCube = bandSide 1
  isFraming₁ : IsFraming (loop K₁) u₁
  isFraming₂ : IsFraming (loop K₂) u₂
  isFraming : IsFraming (loop K) u
  vertical₁ : ∀ t, ∀ q ∈ bandSquare, φ q = loop K₁ t → u₁ t = chart.vertical q
  vertical₂ : ∀ t, ∀ q ∈ bandSquare, φ q = loop K₂ t → u₂ t = chart.vertical q
  vertical : ∀ t, ∀ q ∈ bandSquare, φ q = loop K t → u t = chart.vertical q
  keeps₁ : ∀ t s, loop K t ∉ φ '' bandCube → loop K t = loop K₁ s → u t = u₁ s
  keeps₂ : ∀ t s, loop K t ∉ φ '' bandCube → loop K t = loop K₂ s → u t = u₂ s

/-- **A given chart and given framings** present `K` as a band sum of `K₁` and `K₂` that stays
between the sides of the band, in the sense of `Canon.IsBandSum`, exactly when `K` is a band sum
along the flat rectangle of the chart in the sense of `Kirby.IsBandSum` and the framings are
vertical in the chart. -/
theorem isBandSum_iff_isVerticalFraming {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u₁ u₂ u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.IsBandSum φ (loop K₁) u₁ (loop K₂) u₂ (loop K) u ∧ StaysBetween φ K.carrier ↔
      Kirby.IsBandSum (chartBand φ) K₁ K₂ K ∧ IsVerticalFraming φ K₁ K₂ K u₁ u₂ u := by
  refine ⟨fun ⟨H, hK⟩ ↦ ⟨isBandSum_chartBand H hK, H.chart, by rw [← range_loop, H.side₁],
    by rw [← range_loop, H.side₂], H.loop₁.isFraming, H.loop₂.isFraming, H.loop.isFraming,
    H.vertical₁, H.vertical₂, H.vertical, H.keeps₁, H.keeps₂⟩, fun ⟨hb, F⟩ ↦ ?_⟩
  obtain ⟨hband, hdis, hsub, h₁, h₂, hav⟩ := hb
  have hl (J : Knot.Link (𝓡 3) E3 1) {v : ℝ → E3} (hv : IsFraming (loop J) v) :
      IsFramedLoop (loop J) v :=
    have h := isEmbeddedLoop_loop J
    ⟨⟨h.smooth.continuous, h.periodic, h.eq_imp⟩, h.smooth, h.deriv_ne_zero, hv⟩
  -- the points of the sum in the cube
  have hin {q : E3} (hq : q ∈ bandCube) (hqK : φ q ∈ K.carrier) : |q 0| ≤ 1 ∧ q 2 = 0 := by
    rcases hsub hqK with (h | ⟨p, hp, h⟩) | h
    · have : q ∈ bandSide (-1) := F.side₁ ▸ ⟨h, hq⟩
      exact ⟨by rw [this.1]; norm_num, this.2.2⟩
    · have e := F.chart.injective h
      rw [← e]
      exact ⟨by simpa using (mem_unitSquare_iff.1 hp).1, by simp⟩
    · have : q ∈ bandSide 1 := F.side₂ ▸ ⟨h, hq⟩
      exact ⟨by rw [this.1]; norm_num, this.2.2⟩
  refine ⟨{ chart := F.chart
            loop₁ := hl _ F.isFraming₁
            loop₂ := hl _ F.isFraming₂
            loop := hl _ F.isFraming
            side₁ := by rw [range_loop, F.side₁]
            side₂ := by rw [range_loop, F.side₂]
            disjoint := by rwa [range_loop, range_loop]
            inside := fun q hq ↦ (hin hq.2 (range_loop K ▸ hq.1)).2
            outside := ?_
            vertical₁ := F.vertical₁
            vertical₂ := F.vertical₂
            vertical := F.vertical
            keeps₁ := F.keeps₁
            keeps₂ := F.keeps₂ }, fun q hq hqK ↦ ?_⟩
  · rw [range_loop, range_loop, range_loop]
    have hc {A : Set (ℝ × ℝ)} (hA : A ⊆ Icc 0 1) : chartBand φ '' A ⊆ φ '' bandCube := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, chartBand_mem_cube (hA hp), rfl⟩
    have he (a : ℝ) (ha : a = 0 ∨ a = 1) : {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Ioo 0 1} ⊆ Icc 0 1 := by
      rintro p ⟨hp₁, hp₂⟩
      rcases ha with h | h <;> simp [Prod.le_def, hp₁, h, hp₂.1.le, hp₂.2.le]
    ext x
    refine ⟨fun ⟨hx, hn⟩ ↦ ⟨?_, hn⟩, fun ⟨hx, hn⟩ ↦ ⟨?_, hn⟩⟩
    · exact (hsub hx).elim (fun h ↦ h.elim .inl fun h ↦ absurd (hc subset_rfl h) hn) .inr
    · exact hx.elim (fun h ↦ h₁ ⟨h, fun h' ↦ hn (hc (he 0 (.inl rfl)) h')⟩)
        fun h ↦ h₂ ⟨h, fun h' ↦ hn (hc (he 1 (.inr rfl)) h')⟩
  · obtain ⟨h₀, h₃⟩ := hin hq hqK
    refine h₀.lt_or_eq.imp_right fun h ↦ ⟨h, (hq 1).antisymm (not_lt.1 fun hlt ↦ ?_)⟩
    obtain ⟨h₄, h₅⟩ := abs_lt.1 hlt
    refine disjoint_left.1 hav hqK ⟨((q 0 + 1) / 2, (q 1 + 2) / 4), ⟨?_, ?_, ?_⟩, ?_⟩
    · rcases (abs_eq zero_le_one).1 h with h | h <;> simp [h]
    · simp only; linarith
    · simp only; linarith
    · simp only [chartBand]
      congr 1
      ext k
      fin_cases k <;> simp [h₃] <;> ring

end Published.Links.BandSum
