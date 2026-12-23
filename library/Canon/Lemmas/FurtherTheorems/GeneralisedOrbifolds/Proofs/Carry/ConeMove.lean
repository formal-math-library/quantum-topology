/-
The segments from the centre of a tetrahedron moved onto a coupon with its legs.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Carry

/-!
# The centre of a tetrahedron opened to a coupon

The barycentric dual of a triangulation meets a tetrahedron in the four segments from its centre to
those of its faces.  A ribbon graph along the dual has a flat coupon there, with four legs.  A move
inside the tetrahedron carries the segments into any neighbourhood of the coupon and the legs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isCellMove_cone`.
-/

open DefectTQFT Function FurtherNotions.DualGraph RibbonGraphB Set FieldTheoryResults.Orbifold.Dual
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The point of the tetrahedron that is seen at `p` from the centre, when the first direction is
that of the face without `i`. -/
private def place (ε : ℤˣ) (i : Fin 4) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let c := -inCube ε (Pi.single i 1)
  ofCube ε (p.1 * c.1, p.2.1 * c.2.1, p.2.2 * c.2.2)

variable {ε : ℤˣ} {i : Fin 4} {r δ d : ℝ} {p p' : ℝ × ℝ × ℝ}

private theorem bary_place (ε : ℤˣ) (i : Fin 4) (p : ℝ × ℝ × ℝ) :
    bary (place ε i p) i = (1 - (p.1 + p.2.1 + p.2.2)) / 4 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
    simp [place, inCube, bary_apply, ofCube] <;> ring

private theorem place_add_smul (ε : ℤˣ) (i : Fin 4) (p p' : ℝ × ℝ × ℝ) (s : ℝ) :
    place ε i p + s • (place ε i p' - place ε i p) = place ε i (p + s • (p' - p)) := by
  ext <;> simp [place, ofCube] <;> ring

private theorem contDiff_place (ε : ℤˣ) (i : Fin 4) : ContDiff ℝ 1 (place ε i) := by
  unfold place ofCube
  fun_prop

/-- The places over which the legs to a face lie. -/
private def legPlaces (θ d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 + p.2.1 + p.2.2 = d ∧ 0 < p.1 ∧ 2 * θ < p.2.1 ∧ p.1 < (1 + d) / 2 ∧
    p.2.1 < (1 + d) / 2 ∧ p.2.2 < (1 + d) / 2}

private theorem convex_legPlaces (θ d : ℝ) : Convex ℝ (legPlaces θ d) := by
  rintro p ⟨h0, h1, h2, h3, h4, h5⟩ q ⟨k0, k1, k2, k3, k4, k5⟩ a b ha hb hab
  have key : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := fun {u v c} hu hv =>
    mem_Iio.1 (convex_Iio (𝕜 := ℝ) c (mem_Iio.2 hu) (mem_Iio.2 hv) ha hb hab)
  have key' : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := fun {u v c} hu hv =>
    mem_Ioi.1 (convex_Ioi (𝕜 := ℝ) c (mem_Ioi.2 hu) (mem_Ioi.2 hv) ha hb hab)
  refine ⟨?_, key' h1 k1, key' h2 k2, key h3 k3, key h4 k4, key h5 k5⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination a * h0 + b * k0 + d * hab

private theorem place_mem {θ : ℝ} (hp : p ∈ legPlaces θ d) (hθ : 0 ≤ θ) :
    place ε i p ∈ quarterAbove i θ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hj
      | (simp [place, inCube, bary_apply, ofCube]; linarith)
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
      simp [place, InQuarter, inCube, bary_apply, ofCube, Fin.add_def, Fin.rev] <;>
      constructor <;> linarith
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
      simp [place, height, inCube, bary_apply, ofCube] <;> linarith

/-- A segment to the centre of a face. -/
private def segment (d : ℝ) : ℝ × ℝ × ℝ :=
  (d / 3, d / 3, d / 3)

/-- The way from the centre over the coupon and along a leg. -/
private def way (r d : ℝ) : ℝ × ℝ × ℝ :=
  (1 - Real.smoothTransition (2 * d / r - 3)) • (d / 2, d / 2, 0) +
    Real.smoothTransition (2 * d / r - 3) • legCurve r (1, 1, 1) d

/-- The segment moved onto the way, but for a short piece at the centre. -/
private def movedSegment (r δ d : ℝ) : ℝ × ℝ × ℝ :=
  segment d + Real.smoothTransition (d / δ - 1) • (way r d - segment d)

private theorem place_legCurve (ε : ℤˣ) (i : Fin 4) (r d : ℝ) :
    place ε i (legCurve r (1, 1, 1) d) = dualLine ε r i ((1 - d) / 4) := by
  rw [dualLine, place, show 1 - 4 * ((1 - d) / 4) = d by ring]
  refine congrArg (ofCube ε) ?_
  ext <;> simp [legCurve] <;> ring

private theorem segment_mem {θ : ℝ} (hd : 0 < d) (hθ : 6 * θ < d) :
    segment d ∈ legPlaces θ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [segment] <;> linarith

private theorem way_mem {θ : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) (hd : d ≤ 1) (hd' : 0 < d)
    (hθ : 4 * θ < d) (hθr : 4 * θ < r) : way r d ∈ legPlaces θ d := by
  set μ := Real.smoothTransition (2 * d / r - 3) with hμ
  have h0 : 0 ≤ μ := Real.smoothTransition.nonneg _
  have h1 : μ ≤ 1 := Real.smoothTransition.le_one _
  have hflat : ((d / 2, d / 2, 0) : ℝ × ℝ × ℝ) ∈ legPlaces θ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  rcases h0.eq_or_lt with h | h
  · rw [way, ← hμ, ← h, sub_zero, one_smul, zero_smul, add_zero]
    exact hflat
  have h3 : 3 * r / 2 < d := by
    by_contra hn
    refine h.ne' (Real.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, div_le_iff₀ hr]
    linarith
  refine convex_legPlaces θ d hflat ?_ (sub_nonneg.2 h1) h0 (by ring)
  set b := Real.smoothTransition (d / r - 3) with hb
  have b0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have b1 : b ≤ 1 := Real.smoothTransition.le_one _
  have e : legCurve r (1, 1, 1) d =
      ((1 - b) * r + b * d / 3, (1 - b) * (d - r) + b * d / 3, b * d / 3) := by
    ext <;> simp [legCurve, ← hb]
  have b3 : b = 0 ∨ 3 * r < d := by
    by_contra hn
    push Not at hn
    refine hn.1 (Real.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, div_le_iff₀ hr]
    exact hn.2
  rw [e]
  rcases b3 with h' | h'
  · rw [h']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith

private theorem sum_way (r d : ℝ) : (way r d).1 + (way r d).2.1 + (way r d).2.2 = d := by
  simp only [way, legCurve, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sum_movedSegment (r δ d : ℝ) : (movedSegment r δ d).1 + (movedSegment r δ d).2.1 +
    (movedSegment r δ d).2.2 = d := by
  have h := sum_way r d
  simp only [movedSegment, segment, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  linear_combination Real.smoothTransition (d / δ - 1) * h

private theorem contDiff_movedSegment (r δ : ℝ) : ContDiff ℝ 1 (movedSegment r δ) := by
  have h : ∀ a b : ℝ, ContDiff ℝ 1 fun d : ℝ => Real.smoothTransition (d * a - b) := fun a b =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 : ContDiff ℝ 1 fun d : ℝ => Real.smoothTransition (2 * d / r - 3) := by
    convert h (2 / r) 3 using 3
    ring
  have h2 : ContDiff ℝ 1 fun d : ℝ => Real.smoothTransition (d / r - 3) := by
    simpa only [div_eq_mul_inv] using h r⁻¹ 3
  have h3 : ContDiff ℝ 1 fun d : ℝ => Real.smoothTransition (d / δ - 1) := by
    simpa only [div_eq_mul_inv] using h δ⁻¹ 1
  unfold movedSegment way segment legCurve
  fun_prop

private theorem bary_place_segment (ε : ℤˣ) {j : Fin 4} (hj : j ≠ i) (x : ℝ) :
    bary (place ε i (segment (1 - 4 * x))) j = (1 - x) / 3 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hj
    | (simp [place, inCube, bary_apply, ofCube, segment]; ring)

private theorem way_eq_segment (hr : 0 < r) (hd : 4 * r ≤ d) : way r d = segment d := by
  have h1 : Real.smoothTransition (2 * d / r - 3) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  have h2 : Real.smoothTransition (d / r - 3) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  simp [way, legCurve, segment, h1, h2]

/-- **The centre opened to a coupon.**  A move inside the tetrahedron carries the four segments from
its centre to those of its faces into a given neighbourhood of the coupon and its legs. -/
theorem exists_isCellMove_cone (ε : ℤˣ) (hr : 0 < r) (hr4 : r < 1 / 4) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hrect : ∀ q ∈ unitSquare, rectangle r ((ε : ℤ) : ℝ) q ∈ O)
    (hleg : ∀ i, ∀ x ∈ Icc 0 ((1 - 2 * r) / 4), dualLine ε r i x ∈ O) :
    ∃ e, IsCellMove e ∧ ∀ i z, bary z i ∈ Icc (0 : ℝ) (1 / 4) →
      (∀ j ≠ i, bary z j = (1 - bary z i) / 3) → e z ∈ O := by
  have hflat : ∀ u v : ℝ, |u| ≤ 2 * r → |v| ≤ r → ofCube ε (u, v, 0) ∈ O := fun u v hu hv => by
    rw [abs_le] at hu hv
    have h := hrect (u / (4 * r) + 1 / 2, v / (2 * r) + 1 / 2) ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rwa [← ofCube_inCube ε (rectangle _ _ _), inCube_rectangle,
        show 2 * r * (2 * (u / (4 * r) + 1 / 2) - 1) = u by field_simp; ring,
        show r * (2 * (v / (2 * r) + 1 / 2) - 1) = v by field_simp; ring] at h
    all_goals dsimp only
    · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      linarith
    · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      linarith
    · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      linarith
    · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      linarith
  -- a small cube at the centre
  obtain ⟨δ, hδ, hδr, hδO⟩ : ∃ δ > 0, δ ≤ r / 2 ∧ ∀ p, ‖p‖ ≤ 2 * δ → ofCube ε p ∈ O := by
    have h0 : ofCube ε 0 ∈ O := hflat 0 0 (by simpa using hr.le) (by simpa using hr.le)
    have hc : Continuous (ofCube ε) := by
      unfold ofCube
      fun_prop
    obtain ⟨η, hη, hηO⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h0))
    refine ⟨min (r / 2) (η / 3), by positivity, min_le_left _ _, fun p hp => hηO ?_⟩
    rw [mem_ball_zero_iff]
    linarith [min_le_right (r / 2) (η / 3)]
  let σ : Fin 4 → ℝ → ℝ × ℝ × ℝ := fun i x => place ε i (segment (1 - 4 * x))
  let w : Fin 4 → ℝ → ℝ × ℝ × ℝ := fun i x => place ε i (movedSegment r δ (1 - 4 * x)) - σ i x
  have hd : ContDiff ℝ 1 fun x : ℝ => 1 - 4 * x := by fun_prop
  have hσ : ∀ i, ContDiff ℝ 1 (σ i) := fun i => (contDiff_place ε i).comp
    ((by unfold segment; fun_prop : ContDiff ℝ 1 segment).comp hd)
  have hw : ∀ i, ContDiff ℝ 1 (w i) := fun i =>
    ((contDiff_place ε i).comp ((contDiff_movedSegment r δ).comp hd)).sub (hσ i)
  have hwi : ∀ i x, rate (w i x) i = 0 := fun i x => by
    have h1 := bary_place ε i (movedSegment r δ (1 - 4 * x))
    have h2 := bary_place ε i (segment (1 - 4 * x))
    rw [sum_movedSegment] at h1
    simp only [bary, Pi.add_apply, segment] at h1 h2
    simp only [w, σ, map_sub, Pi.sub_apply, segment]
    linarith
  have hwa : ∀ i x, x ∉ Ioo 0 ((1 - δ) / 4) → w i x = 0 := fun i x hx => by
    suffices h : movedSegment r δ (1 - 4 * x) = segment (1 - 4 * x) by
      simp only [w, σ, h, sub_self]
    rcases le_or_gt x 0 with h0 | h0
    · rw [movedSegment, way_eq_segment hr (by linarith), sub_self, smul_zero, add_zero]
    · have h1 : (1 - δ) / 4 ≤ x := not_lt.1 fun h => hx ⟨h0, h⟩
      rw [movedSegment, Real.smoothTransition.zero_of_nonpos, zero_smul, add_zero]
      rw [sub_nonpos, div_le_iff₀ hδ]
      linarith
  have hR : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc 0 ((1 - δ) / 4),
      σ i x + s • w i x ∈ quarterAbove i (δ / 8) := fun i s hs x hx => by
    have h0 : (0 : ℝ) ≤ Real.smoothTransition ((1 - 4 * x) / δ - 1) :=
      Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition ((1 - 4 * x) / δ - 1) ≤ 1 := Real.smoothTransition.le_one _
    have hx1 := hx.1
    have hx2 := hx.2
    rw [place_add_smul, movedSegment, add_sub_cancel_left, smul_smul]
    refine place_mem ((convex_legPlaces _ _).add_smul_sub_mem (segment_mem (by linarith)
      (by linarith)) (way_mem hr hr4 (by linarith) (by linarith) (by linarith) (by linarith))
      ⟨mul_nonneg hs.1 h0, mul_le_one₀ hs.2 h0 h1⟩) (by linarith)
  choose e he heσ heR using fun i => exists_isCellMove_add (hσ i).contDiffOn (hw i).contDiffOn
    (hwi i) (hwa i) (isOpen_quarterAbove i (δ / 8)) (fun z hz hzi j => by
      by_cases hj : j = i
      · exact hj ▸ hzi
      · exact hz.1 j hj) (hR i)
  refine ⟨e 0 ∘ e 1 ∘ e 2 ∘ e 3, (he 0).comp ((he 1).comp ((he 2).comp (he 3))),
    fun i z hz hzj => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, bary z i = x := ⟨_, rfl⟩
  rw [hx] at hz hzj
  obtain rfl : σ i x = z := by
    rw [← lastThree_bary z, ← lastThree_bary (σ i x)]
    refine congrArg lastThree (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [hx, bary_place]
      simp only [segment]
      ring
    · rw [hzj j hj]
      exact bary_place_segment ε hj x
  have hei : e i (σ i x) = place ε i (movedSegment r δ (1 - 4 * x)) := by
    obtain ⟨η, hη, h⟩ := heσ i
    rw [h _ (by rw [hx, sub_self, norm_zero]; exact hη.le), hx, add_sub_cancel]
  have hfix : ∀ j ≠ i, ∀ y, y = σ i x ∨ y = e i (σ i x) → e j y = y := fun j hj y hy => by
    refine heR j y fun h => ?_
    rcases le_or_gt x ((1 - δ) / 4) with h1 | h1
    · have h2 := hR i 0 ⟨le_rfl, zero_le_one⟩ x ⟨hz.1, h1⟩
      have h3 := hR i 1 ⟨zero_le_one, le_rfl⟩ x ⟨hz.1, h1⟩
      rw [zero_smul, add_zero] at h2
      rw [one_smul, add_sub_cancel, ← hei] at h3
      rcases hy with rfl | rfl
      exacts [hj (eq_of_inQuarter h.2.1 h2.2.1 (sum_bary _)),
        hj (eq_of_inQuarter h.2.1 h3.2.1 (sum_bary _))]
    · have h2 : e i (σ i x) = σ i x := by
        rw [hei, ← add_sub_cancel (σ i x) (place ε i _)]
        exact (congrArg _ (hwa i x fun h => h.2.not_gt h1)).trans (add_zero _)
      obtain rfl : y = σ i x := hy.elim id fun hy => hy.trans h2
      rcases hz.2.eq_or_lt with rfl | h3
      · have h4 : ∀ k, bary (σ i (1 / 4)) k = 1 / 4 := fun k => by
          by_cases hk : k = i
          · rw [hk, hx]
          · rw [hzj k hk]
            norm_num
        have h5 := h.2.2
        rw [height, h4, h4] at h5
        norm_num at h5
        linarith
      · exact hj (eq_of_inQuarter h.2.1 (place_mem (segment_mem (θ := 0) (by linarith)
          (by linarith)) le_rfl).2.1 (sum_bary _))
  rw [comp_apply, comp_apply, comp_apply, comp_four_eq rfl (fun j hj => hfix j hj _ (Or.inl rfl))
    fun j hj => hfix j hj _ (Or.inr rfl), hei]
  obtain ⟨d, hdx⟩ : ∃ d, 1 - 4 * x = d := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith [hz.2]
  have hd1 : d ≤ 1 := by linarith [hz.1]
  have hc : ∀ v : ℝ × ℝ × ℝ, v = -inCube ε (Pi.single i 1) → |v.1| = 1 ∧ |v.2.1| = 1 ∧
      |v.2.2| = 1 := by
    rintro v rfl
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> simp [inCube]
  obtain ⟨c1, c2, c3⟩ := hc _ rfl
  rw [hdx]
  have hl0 : 0 ≤ Real.smoothTransition (d / δ - 1) := Real.smoothTransition.nonneg _
  have hl1 : Real.smoothTransition (d / δ - 1) ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt d (2 * δ) with h2 | h2
  · -- near the centre
    refine hδO _ ?_
    have hμ : Real.smoothTransition (2 * d / r - 3) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, div_le_iff₀ hr]
      linarith
    simp only [movedSegment, way, segment, hμ, sub_zero, one_smul, zero_smul, add_zero,
      Prod.norm_def, Real.norm_eq_abs, abs_mul, c1, c2, c3, mul_one, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, max_le_iff, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have hl : Real.smoothTransition (d / δ - 1) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]
      linarith
    rw [movedSegment, hl, one_smul, add_sub_cancel]
    rcases le_or_gt d (2 * r) with h3 | h3
    · -- on the coupon
      have hb : Real.smoothTransition (d / r - 3) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [sub_nonpos, div_le_iff₀ hr]
        linarith
      have hμ0 : 0 ≤ Real.smoothTransition (2 * d / r - 3) := Real.smoothTransition.nonneg _
      have hμ1 : Real.smoothTransition (2 * d / r - 3) ≤ 1 := Real.smoothTransition.le_one _
      have e : way r d = ((way r d).1, (way r d).2.1, 0) := by
        ext <;> simp [way, legCurve, hb]
      rw [e, place]
      dsimp only
      rw [zero_mul]
      refine hflat _ _ ?_ ?_
      · rw [abs_mul, c1, mul_one, abs_le]
        simp only [way, legCurve, hb, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        constructor <;> nlinarith
      · rw [abs_mul, c2, mul_one, abs_le]
        simp only [way, legCurve, hb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        constructor <;> nlinarith
    · -- on the leg
      have hμ : Real.smoothTransition (2 * d / r - 3) = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hr]
        linarith
      rw [way, hμ, sub_self, zero_smul, zero_add, one_smul, place_legCurve]
      exact hleg i _ ⟨by linarith, by linarith⟩

end FurtherTheorems.GeneralisedOrbifolds

end
