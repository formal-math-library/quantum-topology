/-
Domains with prescribed vertices in a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains
import Canon.Lemmas.Links2.Domains.Endpoints
import Canon.Published2.Domains.Polygon

/-!
# Domains with prescribed vertices

The proofs use functions on the surface of a multi-diagram that are constant on the regions and have
the corners of a formal combination of generators, `FloerAnalysis.MultiDiagram.IsDomainRelation`.
They read the corners off at the four points of small pencils.  The official notion,
`Published2.Domains.IsMultiDomain`, prescribes the end points of the boundary on every family, read
off in charts that keep the orientation.  For the end points that belong to the combination the two
agree: near a crossing the pencils and the charts have the same quarters.

## Main results

* `Published2.Links.MultiDomain.pencilSum_eq`: the corner does not depend on the pencil.
* `Published2.Links.MultiDomain.exists_chart`: it is the corner in a chart.
* `Published2.Links.MultiDomain.isMultiDomain_indicator_iff`: the official domains that a function
  gives.
* `Published2.Links.MultiDomain.isDomainRelation_iff`: the two notions agree.
-/

noncomputable section

open FloerAnalysis FloerAnalysis.CornerChart HeegaardFloer HeegaardFloer.DivisorLift Complex Metric
  Set Filter Topology
open scoped ComplexConjugate

namespace Published2.Links.MultiDomain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n d : ℕ}
  {c : Fin n → Fin d → Circle → S} {i j : Fin n} {p : S} {κ κ' : ℂ} {δ δ' : ℝ} {N : S → ℤ}
  {ν : Fin n → ℤ}

/-- The point with the coordinate `z` about `p`. -/
def pointAt (p : S) (z : ℂ) : S :=
  (chartAt ℂ p).symm (chartAt ℂ p p + z)

/-- Small coordinates are in the target of the chart. -/
theorem add_mem_target {z : ℂ} (hz : ‖z‖ ≤ radius p) :
    chartAt ℂ p p + z ∈ (chartAt ℂ p).target :=
  (exists_radius p).choose_spec.2 (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left])

/-- The point depends continuously on the coordinate. -/
theorem continuousOn_pointAt : ContinuousOn (pointAt p) (ball 0 (radius p)) :=
  (chartAt ℂ p).continuousOn_symm.comp (by fun_prop) fun _ hz =>
    add_mem_target (mem_ball_zero_iff.1 hz).le

/-- The coordinate of the point with a small coordinate. -/
theorem chartAt_pointAt {z : ℂ} (hz : ‖z‖ ≤ radius p) :
    chartAt ℂ p (pointAt p z) = chartAt ℂ p p + z :=
  (chartAt ℂ p).right_inv (add_mem_target hz)

/-- The point with a small coordinate is near. -/
theorem isNear_pointAt {z : ℂ} (hz : ‖z‖ < δ) (hδ : δ ≤ radius p) : IsNear p δ (pointAt p z) :=
  ⟨(chartAt ℂ p).map_target (add_mem_target (hz.le.trans hδ)), by
    rwa [chartAt_pointAt (hz.le.trans hδ), add_sub_cancel_left]⟩

/-- A curve keeps its side nearer to the point. -/
theorem side_mono {C : Set S} {m : ℤ} (h : HasCornerSide p κ δ C m)
    (hδ : δ' ≤ δ) : HasCornerSide p κ δ' C m :=
  ⟨h.1, fun s hs hn => h.2 s hs ⟨hn.1, hn.2.trans_le hδ⟩⟩

/-- A point of a curve with a small coordinate is on the side of the curve. -/
theorem side_pointAt {C : Set S} {m : ℤ} (h : HasCornerSide p κ δ C m) (hδ : δ ≤ radius p) {z : ℂ}
    (hz : ‖z‖ < δ) (h0 : z ≠ 0) (hC : pointAt p z ∈ C) :
    0 < (m : ℝ) * (z ^ 2 * conj (κ ^ 2)).im := by
  have hc := chartAt_pointAt (hz.le.trans hδ)
  have h₁ := (h.2 _ hC (isNear_pointAt hz hδ)).2 fun e => h0 (by rwa [e, left_eq_add] at hc)
  rwa [sqCoord, hc, add_sub_cancel_left] at h₁

/-- A function constant on the regions takes the same value at the ends of a segment of coordinates
that stays on the wrong side for every curve. -/
theorem apply_eq_of_segment (hN : ContinuousOn N (⋃ l, familySet c l)ᶜ)
    (h : ∀ l, HasCornerSide p κ δ (familySet c l) (ν l)) (hδ : δ ≤ radius p) {u v : ℂ}
    (hu : ‖u‖ < δ) (hv : ‖v‖ < δ) (huv : ∀ z ∈ segment ℝ u v, z ≠ 0 ∧ ∀ l,
      ‖z‖ < δ → pointAt p z ∈ familySet c l → (ν l : ℝ) * (z ^ 2 * conj (κ ^ 2)).im ≤ 0) :
    N (pointAt p u) = N (pointAt p v) := by
  have hn : segment ℝ u v ⊆ ball 0 δ :=
    (convex_ball 0 δ).segment_subset (mem_ball_zero_iff.2 hu) (mem_ball_zero_iff.2 hv)
  refine eq_of_continuousOn_of_isPreconnected hN ((convex_segment u v).isPreconnected.image _
    (continuousOn_pointAt.mono (hn.trans (ball_subset_ball hδ)))) ?_
    (mem_image_of_mem _ (left_mem_segment ℝ u v)) (mem_image_of_mem _ (right_mem_segment ℝ u v))
  rintro _ ⟨z, hz, rfl⟩ hm
  obtain ⟨l, hl⟩ := mem_iUnion.1 hm
  have hzδ := mem_ball_zero_iff.1 (hn hz)
  exact (side_pointAt (h l) hδ hzδ (huv z hz).1 hl).not_ge ((huv z hz).2 l hzδ hl)

/-- A positive combination of two directions with a sharp angle lies between them: the one is on its
left exactly when the other is on its right. -/
theorem im_mul_im_nonpos (hpos : 0 < (κ' * conj κ).re) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s + t) : (s : ℂ) * κ + t * κ' ≠ 0 ∧
      ((s * κ + t * κ') ^ 2 * conj (κ ^ 2)).im * ((s * κ + t * κ') ^ 2 * conj (κ' ^ 2)).im ≤ 0 := by
  have hκ : 0 < normSq κ := normSq_pos.2 fun h => by simp [h] at hpos
  have hκ' : 0 < normSq κ' := normSq_pos.2 fun h => by simp [h] at hpos
  have h₁ : (s * κ + t * κ') * conj κ = ((s * normSq κ : ℝ) : ℂ) + t * (κ' * conj κ) := by
    rw [add_mul, mul_assoc, mul_assoc, Complex.mul_conj, ofReal_mul]
  have h₂ : (s * κ + t * κ') * conj κ' = ((t * normSq κ' : ℝ) : ℂ) + s * conj (κ' * conj κ) := by
    rw [add_mul, mul_assoc, mul_assoc, Complex.mul_conj, ofReal_mul, map_mul, conj_conj]
    ring
  set x := κ' * conj κ
  have h₃ : 0 < s * normSq κ + t * x.re := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      positivity
    · positivity
  have h₄ : 0 ≤ t * normSq κ' + s * x.re := by positivity
  constructor
  · intro h
    rw [h, zero_mul] at h₁
    have := congrArg re h₁
    rw [add_re, ofReal_re, re_ofReal_mul, zero_re] at this
    exact h₃.ne this
  · rw [map_pow, map_pow, ← mul_pow, ← mul_pow, h₁, h₂, sq, sq, mul_im, mul_im]
    simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, conj_re, conj_im,
      zero_add]
    have : 0 ≤ (s * normSq κ + t * x.re) * (t * normSq κ' + s * x.re) * (s * t) * x.im ^ 2 := by
      positivity
    linarith

/-- Along two directions that agree on the sides of all the curves, a function constant on the
regions takes the same values. -/
theorem apply_pointAt_eq (hN : ContinuousOn N (⋃ l, familySet c l)ᶜ)
    (h : ∀ l, HasCornerSide p κ δ (familySet c l) (ν l))
    (h' : ∀ l, HasCornerSide p κ' δ (familySet c l) (ν l)) (hδ : δ ≤ radius p)
    (hpos : 0 < (κ' * conj κ).re) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') {ε : ℂ}
    (hε : ε ^ 2 = 1 ∨ ε ^ 2 = -1) (hκ : ‖ε * (a * κ)‖ < δ) (hκ' : ‖ε * (a' * κ')‖ < δ) :
    N (pointAt p (ε * (a * κ))) = N (pointAt p (ε * (a' * κ'))) := by
  refine apply_eq_of_segment hN h hδ hκ hκ' ?_
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have e : s • (ε * (a * κ)) + t • (ε * (a' * κ')) =
      ε * (((s * a : ℝ) : ℂ) * κ + ((t * a' : ℝ) : ℂ) * κ') := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hst' : 0 < s * a + t * a' := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      rw [hst]
      linarith
    · positivity
  obtain ⟨h0, h₁⟩ := im_mul_im_nonpos hpos (mul_nonneg hs ha.le) (mul_nonneg ht ha'.le) hst'
  rw [e]
  set w := ((s * a : ℝ) : ℂ) * κ + ((t * a' : ℝ) : ℂ) * κ'
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  refine ⟨mul_ne_zero hε0 h0, fun l hl hm => not_lt.1 fun hlt => ?_⟩
  have h₂ := mul_pos hlt (side_pointAt (h' l) hδ hl (mul_ne_zero hε0 h0) hm)
  have h₃ : (ν l : ℝ) * ((ε * w) ^ 2 * conj (κ ^ 2)).im *
      ((ν l : ℝ) * ((ε * w) ^ 2 * conj (κ' ^ 2)).im) =
      (ν l : ℝ) ^ 2 * ((w ^ 2 * conj (κ ^ 2)).im * (w ^ 2 * conj (κ' ^ 2)).im) := by
    rw [mul_pow]
    rcases hε with h | h <;> rw [h]
    · rw [one_mul]
      ring
    · simp only [neg_mul, one_mul, neg_im]
      ring
  rw [h₃] at h₂
  exact h₂.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h₁)

/-- The size of a positive multiple of a direction, turned by a multiple of a quarter turn. -/
theorem norm_turn_mul {ε : ℂ} (hε : ε ^ 2 = 1 ∨ ε ^ 2 = -1) {a : ℝ} (ha : 0 < a) :
    ‖ε * (a * κ)‖ = a * ‖κ‖ := by
  have : ‖ε‖ ^ 2 = 1 := by rcases hε with h | h <;> rw [← norm_pow, h] <;> simp
  rw [norm_mul, (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).1 this, one_mul, norm_mul,
    Complex.norm_of_nonneg ha.le]

/-- The value at a point of the pencil is the value at all the points near `p` in its direction. -/
theorem apply_pencilPoint_eq (hN : ContinuousOn N (⋃ l, familySet c l)ᶜ)
    (h : ∀ l, HasCornerSide p κ δ (familySet c l) (ν l)) (hδ : δ ≤ radius p)
    (hκ : ‖κ‖ * radius p < δ) (hκ0 : κ ≠ 0) {ε : ℂ} (hε : ε ^ 2 = 1 ∨ ε ^ 2 = -1) {a : ℝ}
    (ha : 0 < a) (haκ : a * ‖κ‖ < δ) :
    N (pencilPoint p (ε * κ)) = N (pointAt p (ε * (a * κ))) := by
  have hr := radius_pos p
  have hb : 0 < radius p / (1 + ‖κ‖) := by positivity
  have hbr : radius p / (1 + ‖κ‖) ≤ radius p := div_le_self hr.le (by simp)
  have hε1 := norm_turn_mul (κ := κ) hε one_pos
  rw [ofReal_one, one_mul, one_mul] at hε1
  rw [← apply_pointAt_eq hN h h hδ (by rw [Complex.mul_conj, ofReal_re]; exact normSq_pos.2 hκ0) hb
    ha hε (by rw [norm_turn_mul hε hb]; nlinarith [norm_nonneg κ]) (by rwa [norm_turn_mul hε ha]),
    pencilPoint, pencilCoord, hε1, pointAt]
  congr 3
  ring

/-- The alternating sum of a function over the pencil of `κ`. -/
def pencilSum (N : S → ℤ) (p : S) (κ : ℂ) : ℤ :=
  N (pencilPoint p κ) - N (pencilPoint p (I * κ)) + N (pencilPoint p (-κ)) -
    N (pencilPoint p (-(I * κ)))

/-- Turning the pencil by half a turn does not change the alternating sum. -/
theorem pencilSum_neg : pencilSum N p (-κ) = pencilSum N p κ := by
  rw [pencilSum, pencilSum, mul_neg, neg_neg, neg_neg]
  ring

/-- Along two directions that agree on the sides of all the curves the alternating sums agree. -/
theorem pencilSum_eq (hN : ContinuousOn N (⋃ l, familySet c l)ᶜ)
    (h : ∀ l, HasCornerSide p κ δ (familySet c l) (ν l))
    (h' : ∀ l, HasCornerSide p κ' δ' (familySet c l) (ν l)) (h0 : 0 < δ) (h0' : 0 < δ')
    (hδ : δ ≤ radius p) (hδ' : δ' ≤ radius p)
    (hκ : ‖κ‖ * radius p < δ) (hκ' : ‖κ'‖ * radius p < δ') (hpos : (κ' * conj κ).re ≠ 0) :
    pencilSum N p κ = pencilSum N p κ' := by
  wlog hp : 0 < (κ' * conj κ).re generalizing κ'
  · rw [this (κ' := -κ') (fun l => by simpa only [HasCornerSide, neg_sq] using h' l)
      (by rwa [norm_neg]) (by rwa [neg_mul, neg_re, neg_ne_zero])
      (by rw [neg_mul, neg_re]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) hpos)), pencilSum_neg]
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hp
  have hκ0' : κ' ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨a, ha, haκ, haκ'⟩ : ∃ a : ℝ, 0 < a ∧ a * ‖κ‖ < min δ δ' ∧ a * ‖κ'‖ < min δ δ' := by
    have hm : 0 < min δ δ' := lt_min h0 h0'
    have := norm_pos_iff.2 hκ0
    have := norm_pos_iff.2 hκ0'
    refine ⟨min δ δ' / (‖κ‖ + ‖κ'‖), by positivity, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] <;> nlinarith
  have key {ε : ℂ} (hε : ε ^ 2 = 1 ∨ ε ^ 2 = -1) :
      N (pencilPoint p (ε * κ)) = N (pencilPoint p (ε * κ')) := by
    rw [apply_pencilPoint_eq hN h hδ hκ hκ0 hε ha (haκ.trans_le (min_le_left _ _)),
      apply_pencilPoint_eq hN h' hδ' hκ' hκ0' hε ha (haκ'.trans_le (min_le_right _ _))]
    exact apply_pointAt_eq hN (fun l => side_mono (h l) (min_le_left _ _))
      (fun l => side_mono (h' l) (min_le_right _ _)) ((min_le_left _ _).trans hδ) hp ha ha hε
      (by rwa [norm_turn_mul hε ha]) (by rwa [norm_turn_mul hε ha])
  have k₁ := key (ε := 1) (Or.inl (one_pow 2))
  have k₂ := key (ε := I) (Or.inr I_sq)
  have k₃ := key (ε := -1) (Or.inl (by norm_num))
  have k₄ := key (ε := -I) (Or.inr (by rw [neg_sq, I_sq]))
  rw [one_mul, one_mul] at k₁
  rw [neg_one_mul, neg_one_mul] at k₃
  rw [neg_mul, neg_mul] at k₄
  rw [pencilSum, pencilSum, k₁, k₂, k₃, k₄]

/-- If every curve through `p` is on one side of the direction, the alternating sum is zero. -/
theorem pencilSum_eq_zero (hN : ContinuousOn N (⋃ l, familySet c l)ᶜ)
    (h : ∀ l, HasCornerSide p κ δ (familySet c l) (ν l)) (h0 : 0 < δ) (hδ : δ ≤ radius p)
    (hκ : ‖κ‖ * radius p < δ) (hκ0 : κ ≠ 0) (hcl : ∀ l, IsClosed (familySet c l)) {η : ℝ}
    (hη : η = 1 ∨ η = -1) (hp : ∀ l, p ∈ familySet c l → η * ν l ≤ 0) : pencilSum N p κ = 0 := by
  have h00 : pointAt p 0 = p := by
    rw [pointAt, add_zero, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ l, pointAt p z ∈ familySet c l → p ∈ familySet c l := by
    refine eventually_all.2 fun l => ?_
    by_cases hl : p ∈ familySet c l
    · exact .of_forall fun _ _ => hl
    · refine ((continuousOn_pointAt.continuousAt (ball_mem_nhds 0 (radius_pos p))).eventually
        ((hcl l).isOpen_compl.mem_nhds (by rwa [h00]))).mono fun z hz hz' => absurd hz' hz
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨a, ha, haκ⟩ : ∃ a : ℝ, 0 < a ∧ a * ‖κ‖ < min δ r := by
    have hm : 0 < min δ r := lt_min h0 hr
    have := norm_pos_iff.2 hκ0
    refine ⟨min δ r / (2 * ‖κ‖), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have key {ε : ℂ} (hε : ε ^ 2 = 1) :
      N (pencilPoint p (ε * κ)) = N (pencilPoint p (ε * (η * I) * κ)) := by
    have hε' : (ε * (η * I)) ^ 2 = -1 := by
      rw [mul_pow, mul_pow, I_sq, hε]
      rcases hη with rfl | rfl <;> norm_num
    rw [apply_pencilPoint_eq hN h hδ hκ hκ0 (Or.inl hε) ha (haκ.trans_le (min_le_left _ _)),
      apply_pencilPoint_eq hN h hδ hκ hκ0 (Or.inr hε') ha (haκ.trans_le (min_le_left _ _))]
    refine apply_eq_of_segment hN (fun l => side_mono (h l) (min_le_left δ r))
      ((min_le_left _ _).trans hδ) (by rwa [norm_turn_mul (Or.inl hε) ha])
      (by rwa [norm_turn_mul (Or.inr hε') ha]) ?_
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have e : s • (ε * (a * κ)) + t • (ε * (η * I) * (a * κ)) = ε * a * (s + t * η * I) * κ := by
      rw [Complex.real_smul, Complex.real_smul]
      ring
    rw [e]
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h => by simp [h] at hε)
      (ofReal_ne_zero.2 ha.ne')) fun h => ?_) hκ0, fun l hl hm => ?_⟩
    · have h₁ := congrArg re h
      have h₂ := congrArg im h
      rcases hη with rfl | rfl <;> simp at h₁ h₂ <;> linarith
    · have h₁ := hp l (hr' (by rw [dist_zero_right]; exact hl.trans_le (min_le_right _ _)) l hm)
      have h₂ : (ε * a * (s + t * η * I) * κ) ^ 2 * conj (κ ^ 2) =
          ((a ^ 2 * normSq κ ^ 2 : ℝ) : ℂ) * (s + t * η * I) ^ 2 := by
        rw [map_pow, mul_pow, mul_pow, mul_pow, hε, ofReal_mul, ofReal_pow, ofReal_pow,
          ← Complex.mul_conj]
        ring
      have h₃ : (((s : ℂ) + t * η * I) ^ 2).im = 2 * (s * t * η) := by
        simp [sq]
        ring
      rw [h₂, im_ofReal_mul, h₃]
      have : 0 ≤ a ^ 2 * normSq κ ^ 2 * (s * t) := by positivity
      nlinarith
  have k₁ := key (ε := 1) (one_pow 2)
  have k₂ := key (ε := -1) (by norm_num)
  rw [pencilSum]
  rcases hη with rfl | rfl
  · simp only [one_mul, ofReal_one, neg_mul] at k₁ k₂
    rw [k₁, k₂]
    ring
  · simp only [one_mul, ofReal_neg, ofReal_one, neg_mul, neg_neg] at k₁ k₂
    rw [k₁, k₂]
    ring

/-- The near points are a neighbourhood. -/
theorem isNear_mem_nhds (h0 : 0 < δ) : {x | IsNear p δ x} ∈ 𝓝 p := by
  filter_upwards [chart_source_mem_nhds ℂ p,
    ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).eventually (ball_mem_nhds _ h0)] with x h h'
  exact ⟨h, by rwa [dist_eq_norm] at h'⟩

/-- Two directions with a common point on the right of both are not perpendicular. -/
theorem re_mul_conj_ne_zero {q : ℂ} (h : (q * conj (κ ^ 2)).im < 0)
    (h' : (q * conj (κ' ^ 2)).im < 0) : (κ' * conj κ).re ≠ 0 := by
  intro h0
  have hκ : 0 < normSq κ := normSq_pos.2 fun h' => by simp [h'] at h
  have e : q * conj (κ' ^ 2) * ((normSq κ ^ 2 : ℝ) : ℂ) =
      conj (κ' * conj κ) ^ 2 * (q * conj (κ ^ 2)) := by
    rw [ofReal_pow, ← Complex.mul_conj]
    simp only [map_pow, map_mul, conj_conj]
    ring
  generalize κ' * conj κ = x at h0 e
  have hx : conj x ^ 2 = ((-x.im ^ 2 : ℝ) : ℂ) := by
    rw [sq]
    exact Complex.ext (by simp [h0, sq]) (by rw [ofReal_im]; simp [h0])
  have := congrArg im e
  rw [hx, im_ofReal_mul, im_mul_ofReal] at this
  nlinarith [sq_nonneg x.im, pow_pos hκ 2]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- All the curves are those of one family and those of the others. -/
theorem familySet_union (i : Fin n) :
    familySet c i ∪ ⋃ l ∈ {l | l ≠ i}, familySet c l = ⋃ l, familySet c l := by
  ext x
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨fun h => h.elim (fun h => ⟨i, h⟩) fun ⟨l, h⟩ => ⟨l, h.2⟩, fun ⟨l, h⟩ =>
    (eq_or_ne l i).elim (fun e => Or.inl (e ▸ h)) fun e => Or.inr ⟨l, e, h⟩⟩

omit [ChartedSpace ℂ S] in
/-- A function that is continuous off the curves is constant on the regions. -/
theorem eq_of_continuousOn {C : Set S} (hN : ContinuousOn N Cᶜ) :
    ∀ p ∉ C, ∀ q ∈ connectedComponentIn Cᶜ p, N q = N p :=
  fun _ hx _ hy => eq_of_continuousOn_of_isPreconnected hN isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hy (mem_connectedComponentIn hx)

/-- A function gives a domain in a multi-diagram, when its values on the curves are replaced by
zero, exactly if it is constant on the regions, zero at the basepoints, and has the end points of
such a domain. -/
theorem isMultiDomain_indicator_iff {ι : Type*} {C : ι → Set S} {w : Set S}
    (hw : ∀ p ∈ w, p ∉ ⋃ i, C i) {v : ι → S → ℤ} :
    Domains.IsMultiDomain C w v ((⋃ i, C i)ᶜ.indicator N) ↔
      (∀ p ∉ ⋃ i, C i, ∀ q ∈ connectedComponentIn (⋃ i, C i)ᶜ p, N q = N p) ∧ (∀ p ∈ w, N p = 0) ∧
        ∀ i, Domains.HasEndpoints (C i) (⋃ j ∈ {j | j ≠ i}, C j) N (v i) := by
  refine and_congr Domains.isTwoChain_indicator_iff (and_congr (forall₂_congr fun p hp => ?_)
    (forall_congr' fun i => Domains.hasEndpoints_congr fun p hp => indicator_of_mem ?_ N))
  · rw [indicator_of_mem (hw p hp)]
  · refine fun h => hp ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (eq_or_ne j i).elim (fun e => Or.inl (e ▸ hj)) fun e => Or.inr (mem_biUnion e hj)

variable [RiemannSurface S]

/-- At a crossing the alternating sum over the pencil is that over the quarters of a chart that
keeps the orientation, in which the first family is the real axis and the others are the imaginary
one. -/
theorem exists_chart (hc : ∀ l, CurveFamily.IsCurveFamily (c l))
    (hx : ∀ l l', l ≠ l' → CurveFamily.Crosses (c l) (c l')) (hij : i ≠ j)
    {Ψ₀ : OpenPartialHomeomorph S ℂ} (h : IsCrossingData c i j p κ δ Ψ₀) (hpi : p ∈ familySet c i)
    (hpj : p ∈ familySet c j) : ∃ χ : OpenPartialHomeomorph (univ : Set S) ℂ,
      Manifold3.IsCrossingChart univ (familySet c i) (⋃ l ∈ {l | l ≠ i}, familySet c l) p χ ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (χ.symm z : S)) L 0 ∧ 0 < L.det) ∧
      ∀ N : S → ℤ, ContinuousOn N (⋃ l, familySet c l)ᶜ → pencilSum N p κ =
        N (quadrantPoint χ 0) - N (quadrantPoint χ 1) + N (quadrantPoint χ 2) -
          N (quadrantPoint χ 3) := by
  obtain ⟨k, s, hs⟩ := mem_iUnion.1 hpi
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨k', s', hs'⟩ := mem_iUnion.1 hpj
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective s'
  obtain ⟨r, σ, Ψ, hr0, -, -, -, hΨ, hsub, hΨi, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero (hc i) (hc j) (hx i j hij)
      (hc i).contMDiff (hc j).contMDiff (hs.trans hs'.symm) (U := {x | IsNear p δ x})
      (by rw [hs]; exact isNear_mem_nhds h.delta_pos)
  rw [hs] at hΨ
  obtain ⟨κ', δ', h1, h2, h3, h4, hnear, hA, hB, hO, q0, q1, q2, q3⟩ :=
    exists_corner_data one_ne_zero hΨ
  have hfar : ∀ x ∈ Ψ.source, ∀ l, l ≠ i → l ≠ j → x ∉ familySet c l := fun x hx l hi hj hl =>
    ((h.side l).2 x hl (hsub hx)).1 (by rw [crossSide, if_neg hi, if_neg hj])
  have hside (l : Fin n) : HasCornerSide p κ' δ' (familySet c l) (crossSide i j l) := by
    unfold crossSide
    split_ifs with hli hlj
    · exact hA _ fun x hxl hxs => (hax x hxs).1.1 (hli ▸ hxl)
    · exact hB _ fun x hxl hxs => (hax x hxs).2.1 (hlj ▸ hxl)
    · exact hO _ (disjoint_left.2 fun x hxl hxs => hfar x hxs l hli hlj hxl)
  obtain ⟨hχ, hL⟩ := Domains.exists_chart_of_isStraightening one_ne_zero hΨ (A := familySet c i)
    (B := ⋃ l ∈ {l | l ≠ i}, familySet c l) fun x hx => ⟨(hax x hx).1, by
      rw [← (hax x hx).2]
      refine ⟨fun h => ?_, fun h => mem_biUnion hij.symm h⟩
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact (eq_or_ne l j).elim (fun e => e ▸ hxl) fun e => absurd hxl (hfar x hx l hl e)⟩
  refine ⟨_, hχ, hL, fun N hN => ?_⟩
  rw [pencilSum_eq hN h.side hside h.delta_pos h2 h.delta_le h3 h.kappa_small h4 ?_]
  · have hf := eq_of_continuousOn hN
    rw [← familySet_union i] at hf
    have key {x : S} (hx : x ∈ Ψ.source) {m : ZMod 4}
        (hm : 0 < (-1 : ℝ) ^ ((m.val + 1) / 2) * (Ψ x).re ∧
          0 < (-1 : ℝ) ^ (m.val / 2) * (Ψ x).im) : N x = N (quadrantPoint (onUniv Ψ) m) := by
      rw [← apply_eq_quadrantPoint hf hχ ((Manifold3.mem_sector_iff m (Ψ x)).2 ⟨mem_ball_zero_iff.1
        (hΨ.target_eq ▸ Ψ.map_source hx), hm⟩)]
      exact congrArg N (Ψ.left_inv hx).symm
    have e₁ : (1 : ZMod 4).val = 1 := rfl
    have e₂ : (2 : ZMod 4).val = 2 := rfl
    have e₃ : (3 : ZMod 4).val = 3 := rfl
    rw [pencilSum, key q0.1 (m := 0) (by simpa using q0.2),
      key q1.1 (m := 1) (by simpa [e₁] using q1.2), key q2.1 (m := 2) (by simpa [e₂] using q2.2),
      key q3.1 (m := 3) (by simpa [e₃, pow_succ] using q3.2)]
  · have h0 : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_self one_pos
    have hp0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
    obtain ⟨η, hη, hη'⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ψ.open_target.mem_nhds h0)
      ((Ψ.continuousAt_symm h0).preimage_mem_nhds (by rw [hp0]; exact isNear_mem_nhds h2)))
    obtain ⟨hu, hn⟩ := hη' (show ((η / 2 : ℝ) : ℂ) ∈ ball 0 η by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
      linarith)
    have hs := Ψ.map_target hu
    have hm := (hax _ hs).1.2 (by rw [Ψ.right_inv hu, ofReal_im])
    have hne : Ψ.symm ((η / 2 : ℝ) : ℂ) ≠ p := fun e => by
      have := congrArg Ψ e
      rw [Ψ.right_inv hu, hΨ.map_self, ofReal_eq_zero] at this
      linarith
    have side {κ : ℂ} {δ : ℝ} (h : HasCornerSide p κ δ (familySet c i) (crossSide i j i))
        (hn : IsNear p δ (Ψ.symm ((η / 2 : ℝ) : ℂ))) :
        (sqCoord p (Ψ.symm ((η / 2 : ℝ) : ℂ)) * conj (κ ^ 2)).im < 0 := by
      have := (h.2 _ hm hn).2 hne
      rw [crossSide, if_pos rfl] at this
      rwa [Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos] at this
    exact re_mul_conj_ne_zero (side (h.side i) (hsub hs)) (side (hside i) hn)

open Classical in
/-- The number of the entries of an unordered tuple at a point is the multiplicity of the point. -/
theorem symCount_eq {S : Type*} [TopologicalSpace S] (p : S) (s : SymmetricProductSpace S d) :
    symCount p s = (SymmetricProductSpace.points s).count p := by
  obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
  rw [symCount_mk, entryCount, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
    Multiset.count_map]
  simp only [eq_comm, Finset.card_def, Finset.filter_val]

open Classical in
/-- The end points on the curves of the family `l` of the boundary of a domain with the vertices
`r`. -/
def endpoints (D : MultiDiagram n) (r : (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ) (l : Fin n)
    (p : D.Surface) : ℤ :=
  r.sum fun g m => m * (((if g.1.2 = l then 1 else 0) - if g.1.1 = l then 1 else 0) *
    (SymmetricProductSpace.points g.2.1).count p)

variable {D : MultiDiagram n} {r : (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ}
  {N : D.Surface → ℤ}

/-- The points of a generator are on the curves of its two families. -/
theorem mem_of_symCount_ne_zero {p : D.Surface} {g : Σ q : Fin n × Fin n, D.Generator q.1 q.2}
    (h : symCount p g.2.1 ≠ 0) : p ∈ familySet D.curve g.1.1 ∧ p ∈ familySet D.curve g.1.2 := by
  classical
  have key {l : Fin n} (hl : g.2.1 ∈ torus (range ∘ D.curve l)) : p ∈ familySet D.curve l := by
    obtain ⟨Q, hQ, hQg⟩ := hl
    rw [← hQg, symCount_mk, entryCount, Nat.cast_ne_zero, Finset.card_ne_zero] at h
    obtain ⟨k, hk⟩ := h
    exact mem_iUnion.2 ⟨k, (Finset.mem_filter.1 hk).2 ▸ hQ k⟩
  exact ⟨key g.2.2.1, key g.2.2.2⟩

/-- There are end points only where the family crosses another one. -/
theorem endpoints_eq_zero {l : Fin n} {p : D.Surface}
    (hp : p ∉ familySet D.curve l ∩ ⋃ j ∈ {j | j ≠ l}, familySet D.curve j) :
    endpoints D r l p = 0 := by
  refine Finset.sum_eq_zero fun g _ => ?_
  dsimp only
  rw [← symCount_eq]
  by_cases h : symCount p g.2.1 = 0
  · rw [h, mul_zero, mul_zero]
  obtain ⟨h₁, h₂⟩ := mem_of_symCount_ne_zero h
  by_cases h₃ : g.1.1 = l <;> by_cases h₄ : g.1.2 = l
  · simp [h₃, h₄]
  · exact absurd ⟨h₃ ▸ h₁, mem_biUnion h₄ h₂⟩ hp
  · exact absurd ⟨h₄ ▸ h₂, mem_biUnion h₃ h₁⟩ hp
  · simp [h₃, h₄]

/-- Where only two families pass, the weight of the vertices gives the end points on the first. -/
theorem linearCombination_crossWeight {i j : Fin n} (hij : i ≠ j) {p : D.Surface}
    (hp : ∀ l, p ∈ familySet D.curve l → l = i ∨ l = j) :
    Finsupp.linearCombination ℤ (D.crossWeight i j p) r = -2 * endpoints D r i p := by
  rw [Finsupp.linearCombination_apply, endpoints, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← symCount_eq, MultiDiagram.crossWeight, smul_eq_mul]
  by_cases h : symCount p g.2.1 = 0
  · simp only [h, mul_zero]
  obtain ⟨h₁, h₂⟩ := mem_of_symCount_ne_zero h
  unfold crossSide
  rcases hp _ h₁ with e | e <;> rcases hp _ h₂ with e' | e' <;> simp [e, e', hij.symm] <;> ring

/-- **The domains with the vertices `r` are the official domains** whose boundaries have the
corresponding end points.  The official ones have the value zero on the curves, where the values of
`N` do not matter. -/
theorem isDomainRelation_iff : D.IsDomainRelation r N ↔
    Domains.IsMultiDomain (familySet D.curve) (range D.w) (endpoints D r)
      ((⋃ l, familySet D.curve l)ᶜ.indicator N) := by
  have hcl (l : Fin n) : IsClosed (familySet D.curve l) :=
    isClosed_familySet D.isCurveFamily_curve l
  have htwo {i j : Fin n} {p : D.Surface} {κ : ℂ} {δ : ℝ} {Ψ : OpenPartialHomeomorph D.Surface ℂ}
      (h : IsCrossingData D.curve i j p κ δ Ψ) (l : Fin n) (hl : p ∈ familySet D.curve l) :
      l = i ∨ l = j := by
    by_contra! hc
    refine ((h.side l).2 p hl ⟨mem_chart_source ℂ p, ?_⟩).1 (by
      rw [crossSide, if_neg hc.1, if_neg hc.2])
    rw [sub_self, norm_zero]
    exact h.delta_pos
  rw [isMultiDomain_indicator_iff (forall_mem_range.2 D.w_notMem_familySet)]
  constructor
  · intro h
    refine ⟨eq_of_continuousOn h.continuousOn, by rintro _ ⟨m, rfl⟩; exact h.apply_w m,
      fun l => ⟨fun p hp => endpoints_eq_zero hp, fun p hp => ?_⟩⟩
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp.2
    obtain ⟨κ, δ, Ψ, hd⟩ := exists_isCrossingData D.isCurveFamily_curve D.transverse
      (fun l₁ l₂ l₃ h₁ h₂ h₃ x hx₁ hx₂ hx₃ => by
        obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hx₁
        obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hx₂
        obtain ⟨k₃, hk₃⟩ := mem_iUnion.1 hx₃
        exact (D.no_triple_point l₁ l₂ l₃ h₁ h₂ h₃ k₁ k₂ k₃).le ⟨⟨hk₁, hk₂⟩, hk₃⟩)
      (Ne.symm hj) hp.1 hpj
    obtain ⟨χ, hχ, hL, hs⟩ :=
      exists_chart D.isCurveFamily_curve D.transverse (Ne.symm hj) hd hp.1 hpj
    have h₁ := h.two_mul_alternating l j p κ δ Ψ (Ne.symm hj) hd
    rw [linearCombination_crossWeight (Ne.symm hj) (htwo hd)] at h₁
    have h₂ := hs N h.continuousOn
    rw [pencilSum] at h₂
    exact ⟨χ, hχ, hL, by linarith⟩
  · rintro ⟨hN, hw, hc⟩
    have hN' : ContinuousOn N (⋃ l, familySet D.curve l)ᶜ := by
      have := ChartedSpace.locallyConnectedSpace ℂ D.Surface
      exact continuousOn_of_forall_connectedComponentIn
        (isClosed_iUnion_of_finite hcl).isOpen_compl hN
    refine ⟨hN', fun m => hw _ ⟨m, rfl⟩, fun i j p κ δ Ψ hij h => ?_⟩
    rw [linearCombination_crossWeight hij (htwo h)]
    change 2 * pencilSum N p κ = _
    have hzero {η : ℝ} (hη : η = 1 ∨ η = -1)
        (hp : ∀ l, p ∈ familySet D.curve l → η * crossSide i j l ≤ 0) : pencilSum N p κ = 0 :=
      pencilSum_eq_zero hN' h.side h.delta_pos h.delta_le h.kappa_small h.kappa_ne_zero hcl hη hp
    by_cases hpi : p ∈ familySet D.curve i
    · by_cases hpj : p ∈ familySet D.curve j
      · obtain ⟨χ, hχ, hL, hs⟩ := exists_chart D.isCurveFamily_curve D.transverse hij h hpi hpj
        obtain ⟨χ', hχ', hL', e⟩ := (hc i).2 p ⟨hpi, mem_biUnion hij.symm hpj⟩
        have := Domains.endpoint_eq (by rwa [familySet_union]) hχ hχ' hL hL'
        rw [hs N hN', e]
        linarith
      · rw [hzero (Or.inl rfl) fun l hl => ?_, endpoints_eq_zero fun hp => ?_]
        · rfl
        · obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hp.2
          exact hpj ((htwo h l hpl).resolve_left hl ▸ hpl)
        · rw [(htwo h l hl).resolve_right fun e => hpj (e ▸ hl), crossSide, if_pos rfl]
          norm_num
    · rw [hzero (Or.inr rfl) fun l hl => ?_, endpoints_eq_zero fun hp => hpi hp.1]
      · rfl
      · rw [(htwo h l hl).resolve_left fun e => hpi (e ▸ hl), crossSide, if_neg hij.symm,
          if_pos rfl]
        norm_num

end Published2.Links.MultiDomain
