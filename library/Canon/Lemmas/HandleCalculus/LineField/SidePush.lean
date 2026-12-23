/-
Pushes along arcs between the sheets at a triple line, and bent charts.
-/
import Canon.Lemmas.HandleCalculus.LineField.SideArcs
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Mathlib.Topology.MetricSpace.Basic

/-!
# Pushes beside a triple line

In coordinates in which a triple line is the second axis, a point of the sheet `0 ≤ q 0` at height
`r` is pushed for the time `s` to the distance `r + s`, in the direction that a side arc has at
`s / (r + s)`.  A chart is bent beyond the line so that the opposite half of the sheet's plane
misses given arcs.

## Main results

* `HandleCalculus.LineField.arcPush_spec`: the pushed points.
* `HandleCalculus.LineField.exists_bend`: bending off two arcs.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex

namespace HandleCalculus.LineField

/-- The polyhedron at a triple line along the second axis. -/
def lineModel : Set (Fin 4 → ℝ) :=
  {q | q 3 = 0 ∧ |q 2| = -(2 * min 0 (q 0))}

/-- The reflection exchanging the two sheets beside the first. -/
def sideFlip (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, q 1, -q 2, q 3]

/-- The model is symmetric. -/
theorem sideFlip_mem_lineModel {q : Fin 4 → ℝ} : sideFlip q ∈ lineModel ↔ q ∈ lineModel := by
  simp [sideFlip, lineModel]

/-- The reflection is continuous. -/
theorem continuous_sideFlip : Continuous sideFlip :=
  continuous_pi fun i => by fin_cases i <;> simp [sideFlip] <;> fun_prop

/-- The point `q` of the sheet pushed for the time `s` along the arcs `ω`, with the shift `c`
along the line. -/
def arcPush (c : ℝ × ℝ → ℝ) (ω : ℝ × ℝ → Fin 3 → ℝ) (q : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![(q 0 + s) * ω (q 1, s / (q 0 + s)) 0, q 1 + (q 0 + s) * c (q 1, s / (q 0 + s)),
    (q 0 + s) * ω (q 1, s / (q 0 + s)) 1, (q 0 + s) * ω (q 1, s / (q 0 + s)) 2]

/-- A family of side arcs, with shifts that vanish at the start. -/
structure IsArcFamily (c : ℝ × ℝ → ℝ) (ω : ℝ × ℝ → Fin 3 → ℝ) : Prop where
  continuousOn_shift : ContinuousOn c (univ ×ˢ Icc 0 1)
  continuousOn_arc : ContinuousOn ω (univ ×ˢ Icc 0 1)
  shift_zero : ∀ t, c (t, 0) = 0
  isSideArc : ∀ t, IsSideArc fun σ => ω (t, σ)

variable {c : ℝ × ℝ → ℝ} {ω : ℝ × ℝ → Fin 3 → ℝ}

/-- The parameter of the arc lies in the unit interval. -/
theorem arcParam_mem {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : s / (r + s) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hs (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- Without time nothing is pushed. -/
theorem arcPush_zero (h : IsArcFamily c ω) {q : Fin 4 → ℝ} (h2 : q 2 = 0) (h3 : q 3 = 0) :
    arcPush c ω q 0 = q := by
  ext i
  fin_cases i <;> simp [arcPush, h.shift_zero, (h.isSideArc (q 1)).apply_zero, h2, h3]

/-- The pushed points depend continuously on the point and the time. -/
theorem continuousOn_arcPush (h : IsArcFamily c ω) :
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => arcPush c ω p.1 p.2)
      ({q : Fin 4 → ℝ | 0 ≤ q 0} ×ˢ Ici 0) := by
  set D : Set ((Fin 4 → ℝ) × ℝ) := {q : Fin 4 → ℝ | 0 ≤ q 0} ×ˢ Ici 0
  have key : ∀ F : ℝ × ℝ → ℝ, ContinuousOn F (univ ×ˢ Icc 0 1) →
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (p.1 0 + p.2) * F (p.1 1, p.2 / (p.1 0 + p.2))) D := by
    intro F hF p hp
    have hmaps : MapsTo (fun p : (Fin 4 → ℝ) × ℝ => (p.1 1, p.2 / (p.1 0 + p.2))) D
        (univ ×ˢ Icc 0 1) := fun x hx => ⟨mem_univ _, arcParam_mem hx.1 hx.2⟩
    rcases (add_nonneg (show 0 ≤ p.1 0 from hp.1) (show 0 ≤ p.2 from hp.2)).eq_or_lt with h0 | h0
    · obtain ⟨M, hM⟩ := ((isCompact_Icc (a := p.1 1 - 1) (b := p.1 1 + 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
          (hF.mono (prod_mono (subset_univ _) Subset.rfl))
      rw [ContinuousWithinAt, ← h0, zero_mul]
      have hlim : Tendsto (fun x : (Fin 4 → ℝ) × ℝ => (x.1 0 + x.2) * M) (𝓝[D] p) (𝓝 0) := by
        have hc : Continuous fun x : (Fin 4 → ℝ) × ℝ => (x.1 0 + x.2) * M := by fun_prop
        have := hc.continuousWithinAt (s := D) (x := p)
        rwa [ContinuousWithinAt, ← h0, zero_mul] at this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((continuous_apply 1).comp continuous_fst).continuousAt.preimage_mem_nhds
          (Icc_mem_nhds (sub_one_lt (p.1 1)) (lt_add_one (p.1 1))))] with x hx hx1
      have hs : 0 ≤ x.1 0 + x.2 := add_nonneg hx.1 hx.2
      rw [norm_mul, Real.norm_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hM _ ⟨hx1, arcParam_mem hx.1 hx.2⟩) hs
    · have hg : ContinuousWithinAt (fun p : (Fin 4 → ℝ) × ℝ => (p.1 1, p.2 / (p.1 0 + p.2))) D p :=
        (by fun_prop : ContinuousWithinAt (fun p : (Fin 4 → ℝ) × ℝ => p.1 1) D p).prodMk
          (continuous_snd.continuousWithinAt.div (by fun_prop) h0.ne')
      exact (by fun_prop : ContinuousWithinAt (fun p : (Fin 4 → ℝ) × ℝ => p.1 0 + p.2) D p).mul
        (ContinuousWithinAt.comp (hF _ (hmaps hp)) hg hmaps)
  have hω : ∀ i, ContinuousOn (fun z => ω z i) (univ ×ˢ Icc 0 1) := fun i =>
    (continuous_apply i).comp_continuousOn h.continuousOn_arc
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact key _ (hω 0)
  · exact (by fun_prop : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => p.1 1) D).add
      (key _ h.continuousOn_shift)
  · exact key _ (hω 1)
  · exact key _ (hω 2)

/-- The pushed point lies in the model, on the positive side, exactly from the line. -/
theorem arcPush_spec (h : IsArcFamily c ω) {q : Fin 4 → ℝ} (hq : 0 ≤ q 0) {s : ℝ} (hs : 0 < s) :
    (q 0 = 0 → arcPush c ω q s ∈ lineModel ∧ 0 < arcPush c ω q s 2) ∧
      (q 0 ≠ 0 → arcPush c ω q s ∉ lineModel) := by
  have hrs : 0 < q 0 + s := by linarith
  have ha := h.isSideArc (q 1)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨m, hm, e⟩ := ha.apply_one
    have hval : arcPush c ω q s = ![s * (m * -(1 / 2)), q 1 + s * c (q 1, 1), s * m, 0] := by
      ext i
      fin_cases i <;> simp [arcPush, h0, div_self hs.ne', e]
    have hneg : s * (m * -(1 / 2)) ≤ 0 := by nlinarith
    have hpos : 0 < s * m := mul_pos hs hm
    rw [hval]
    refine ⟨⟨rfl, ?_⟩, hpos⟩
    show |s * m| = -(2 * min 0 (s * (m * -(1 / 2))))
    rw [abs_of_pos hpos, min_eq_right hneg]
    ring
  · have hr : 0 < q 0 := hq.lt_of_ne' h0
    obtain ⟨σ, hσe⟩ : ∃ σ, σ = s / (q 0 + s) := ⟨_, rfl⟩
    have hσ0 : 0 < σ := hσe ▸ div_pos hs hrs
    have hσ1 : σ < 1 := hσe ▸ (div_lt_one hrs).2 (by linarith)
    have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ0.le, hσ1.le⟩
    set x := ω (q 1, σ) with hx
    rintro ⟨h3, h2⟩
    simp [arcPush, ← hσe, ← hx, hrs.ne', abs_of_pos hrs] at h3 h2
    have hden := ha.den_pos σ hσI
    change 0 < stereoDen x at hden
    rcases le_total 0 (x 0) with hx0 | hx0
    · rw [min_eq_left (mul_nonneg hrs.le hx0)] at h2
      have hx1 : x 1 = 0 := by simpa [hrs.ne'] using h2
      rcases hx0.eq_or_lt with hx00 | hx00
      · simp [stereoDen, ← hx00, hx1, h3] at hden
      · refine hσ0.ne' (ha.injOn hσI (left_mem_Icc.2 zero_le_one) ?_)
        have hxd : x = x 0 • ![1, 0, 0] := by ext i; fin_cases i <;> simp [hx1, h3]
        show stereo x = stereo (ω (q 1, 0))
        rw [ha.apply_zero, hxd, stereo_smul hx00]
    · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hrs.le hx0)] at h2
      have hx2 : |x 1| = -(2 * x 0) := mul_left_cancel₀ hrs.ne' (by linarith)
      rcases abs_choice (x 1) with hc | hc <;> rw [hc] at hx2
      · rcases hx0.eq_or_lt with hx00 | hx00
        · simp [stereoDen, hx00, h3, show x 1 = 0 by linarith] at hden
        · obtain ⟨m, hm, e⟩ := ha.apply_one
          refine hσ1.ne (ha.injOn hσI (right_mem_Icc.2 zero_le_one) ?_)
          have hxA : x = x 1 • ![-(1 / 2), 1, 0] := by
            ext i; fin_cases i <;> simp [h3]; linarith
          show stereo x = stereo (ω (q 1, 1))
          rw [e, hxA, stereo_smul (by linarith), stereo_smul hm]
      · have hz : x 0 - x 1 / 2 = 0 := by linarith
        simp [stereoDen, hz, h3, Real.sqrt_sq_eq_abs, abs_of_nonpos (show x 1 ≤ 0 by linarith)]
          at hden

/-- The height of the bend. -/
def bendHeight (q : Fin 4 → ℝ) : ℝ :=
  max 0 (-q 0 - |q 2| - |q 3|)

/-- The bend moves the opposite half of the sheet's plane by `v`. -/
def bend (v : ℝ × ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, q 1, q 2 + bendHeight q * v.1, q 3 + bendHeight q * v.2]

/-- The bend keeps every point of the model. -/
theorem bend_eq_self {v : ℝ × ℝ} {q : Fin 4 → ℝ} (hq : q ∈ lineModel) : bend v q = q := by
  have h0 : bendHeight q = 0 := by
    obtain ⟨h3, h2⟩ := hq
    refine max_eq_left ?_
    rw [h2, h3, abs_zero]
    rcases le_total 0 (q 0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  ext i
  fin_cases i <;> simp [bend, h0]

/-- A small bend is injective. -/
theorem injective_bend {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1 / 4) : Function.Injective (bend v) := by
  intro p q h
  have h0 : p 0 = q 0 := by simpa [bend] using congrFun h 0
  have h1 : p 1 = q 1 := by simpa [bend] using congrFun h 1
  have h2 : p 2 - q 2 = (bendHeight q - bendHeight p) * v.1 := by
    have := congrFun h 2; simp [bend] at this; linarith
  have h3 : p 3 - q 3 = (bendHeight q - bendHeight p) * v.2 := by
    have := congrFun h 3; simp [bend] at this; linarith
  have hv1 : |v.1| ≤ 1 / 4 := (norm_fst_le v).trans hv
  have hv2 : |v.2| ≤ 1 / 4 := (norm_snd_le v).trans hv
  set d := |bendHeight q - bendHeight p| with hd
  have hlip : d ≤ |p 2 - q 2| + |p 3 - q 3| := by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    rw [h0, show -q 0 - |q 2| - |q 3| - (-q 0 - |p 2| - |p 3|) =
      (|p 2| - |q 2|) + (|p 3| - |q 3|) by ring]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _))
  have e2 : |p 2 - q 2| ≤ d * (1 / 4) := by
    rw [h2, abs_mul]; exact mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
  have e3 : |p 3 - q 3| ≤ d * (1 / 4) := by
    rw [h3, abs_mul]; exact mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)
  have hd0 : bendHeight q - bendHeight p = 0 :=
    abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  rw [hd0, zero_mul] at h2 h3
  ext i
  fin_cases i
  exacts [h0, h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3]

/-- The bend does not change the model. -/
theorem bend_mem_lineModel {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1 / 4) {q : Fin 4 → ℝ} :
    bend v q ∈ lineModel ↔ q ∈ lineModel := by
  refine ⟨fun h => ?_, fun h => by rwa [bend_eq_self h]⟩
  have := injective_bend hv (bend_eq_self (v := v) h)
  rwa [this] at h

/-- A small bend is a PL embedding of a box. -/
theorem isPLEmbeddingOn_bend {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1 / 4) (a b : Fin 4 → ℝ) :
    IsPLEmbeddingOn (Icc a b) (bend v) := by
  let ℓ : Fin 4 → (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := fun i => (LinearMap.proj i).toAffineMap
  let form : Bool → Bool → (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := fun b₂ b₃ =>
    -ℓ 0 - (if b₂ then ℓ 2 else -ℓ 2) - (if b₃ then ℓ 3 else -ℓ 3)
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc a b
    (L := {ℓ 2, ℓ 3} ∪ Set.range fun p : Bool × Bool => form p.1 p.2)
    ((Set.toFinite _).union (finite_range _))
  refine isPLEmbeddingOn_of_cells T hT hsp (injective_bend hv).injOn fun σ hσ => ?_
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : Bool, ∀ x ∈ convexHull ℝ (σ : Set (Fin 4 → ℝ)),
      |x 2| = if b₂ then x 2 else -x 2 := by
    rcases hsign σ hσ (ℓ 2) (.inl (.inl rfl)) with h | h
    · exact ⟨true, fun x hx => abs_of_nonneg (h x hx)⟩
    · exact ⟨false, fun x hx => abs_of_nonpos (h x hx)⟩
  obtain ⟨b₃, hb₃⟩ : ∃ b₃ : Bool, ∀ x ∈ convexHull ℝ (σ : Set (Fin 4 → ℝ)),
      |x 3| = if b₃ then x 3 else -x 3 := by
    rcases hsign σ hσ (ℓ 3) (.inl (.inr rfl)) with h | h
    · exact ⟨true, fun x hx => abs_of_nonneg (h x hx)⟩
    · exact ⟨false, fun x hx => abs_of_nonpos (h x hx)⟩
  have hval : ∀ x ∈ convexHull ℝ (σ : Set (Fin 4 → ℝ)),
      form b₂ b₃ x = -x 0 - |x 2| - |x 3| := fun x hx => by
    rw [hb₂ x hx, hb₃ x hx]
    cases b₂ <;> cases b₃ <;> simp [form, ℓ]
  let w : Fin 4 → ℝ := ![0, 0, v.1, v.2]
  rcases hsign σ hσ (form b₂ b₃) (.inr ⟨(b₂, b₃), rfl⟩) with h | h
  · refine ⟨AffineMap.id ℝ (Fin 4 → ℝ) + ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight w).toAffineMap.comp
      (form b₂ b₃), fun x hx => ?_⟩
    have hh := h x hx
    rw [hval x hx] at hh
    ext i
    fin_cases i <;> simp [bend, bendHeight, w, hval x hx, max_eq_right hh]
  · refine ⟨AffineMap.id ℝ _, fun x hx => ?_⟩
    have hh := h x hx
    rw [hval x hx] at hh
    ext i
    fin_cases i <;> simp [bend, bendHeight, max_eq_left hh]

/-- The bent half plane beyond the line is the ray on `v`. -/
theorem bend_plane {v : ℝ × ℝ} {p : Fin 4 → ℝ} (h2 : p 2 = 0) (h3 : p 3 = 0) :
    bend v p = ![p 0, p 1, max 0 (-p 0) * v.1, max 0 (-p 0) * v.2] := by
  ext i
  fin_cases i <;> simp [bend, bendHeight, h2, h3]

/-- A simple arc in the plane has no interior. -/
theorem interior_image_Icc_eq_empty {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) : interior (f '' Icc 0 1) = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hp)
  replace hsub := hsub.trans interior_subset
  set g := Function.invFunOn f (Icc (0 : ℝ) 1)
  have hg : ContinuousOn g (f '' Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (Icc 0 1 ∩ t),
      ((isCompact_Icc.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx, by simpa [g, hi.leftInvOn_invFunOn hx] using hy⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
      exact ⟨by simpa [g, hi.leftInvOn_invFunOn hx] using hxt, x, hx, rfl⟩
  have hgy : ∀ y ∈ Metric.ball p r, g y ∈ Icc (0 : ℝ) 1 ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (hsub hy), Function.invFunOn_eq (hsub hy)⟩
  have hginj : InjOn g (Metric.ball p r) := fun y hy z hz e => by
    rw [← (hgy y hy).2, e, (hgy z hz).2]
  -- the value at a point between the values at two others is taken on their segment
  have hbetween : ∀ a ∈ Metric.ball p r, ∀ b ∈ Metric.ball p r, ∀ z ∈ Metric.ball p r,
      g z ∈ uIcc (g a) (g b) → z ∈ segment ℝ a b := by
    intro a ha b hb z hz hzv
    have hsg := (convex_ball p r).segment_subset ha hb
    have hI := ((convex_segment a b).isPreconnected.image g (hg.mono (hsg.trans hsub))).ordConnected
    obtain ⟨y, hy, hye⟩ := hI.uIcc_subset (mem_image_of_mem g (left_mem_segment ℝ a b))
      (mem_image_of_mem g (right_mem_segment ℝ a b)) hzv
    rwa [← hginj (hsg hy) hz hye]
  set δ : ℂ := ((r / 2 : ℝ) : ℂ) with hδ
  have hnear : ∀ u : ℂ, ‖u‖ ≤ r / 2 → p + u ∈ Metric.ball p r := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hδn : ‖δ‖ ≤ r / 2 := by
    rw [hδ, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hδi : ‖δ * Complex.I‖ ≤ r / 2 := by rw [norm_mul, Complex.norm_I, mul_one]; exact hδn
  have hp' : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have hcases : g p ∈ uIcc (g (p + δ)) (g (p + δ * Complex.I)) ∨
      g (p + δ) ∈ uIcc (g p) (g (p + δ * Complex.I)) ∨
        g (p + δ * Complex.I) ∈ uIcc (g p) (g (p + δ)) := by
    simp only [mem_uIcc]
    rcases le_total (g p) (g (p + δ)) with h1 | h1 <;>
      rcases le_total (g p) (g (p + δ * Complex.I)) with h2 | h2 <;>
        rcases le_total (g (p + δ)) (g (p + δ * Complex.I)) with h3 | h3 <;> tauto
  rcases hcases with h | h | h
  · obtain ⟨a, b, ha, hb, hab, e⟩ := hbetween _ (hnear _ hδn) _ (hnear _ hδi) _ hp' h
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [hδ] at e1 e2
    obtain rfl : b = 1 - a := by linarith
    have h1 : a * r = 0 := by linarith
    have h2 : (1 - a) * r = 0 := by linarith
    linarith [mul_left_cancel₀ hr.ne' (show r * a = r * 0 by linarith),
      mul_left_cancel₀ hr.ne' (show r * (1 - a) = r * 0 by linarith)]
  · obtain ⟨a, b, ha, hb, hab, e⟩ := hbetween _ hp' _ (hnear _ hδi) _ (hnear _ hδn) h
    have e1 := congrArg Complex.re e
    simp [hδ] at e1
    obtain rfl : b = 1 - a := by linarith
    linarith
  · obtain ⟨a, b, ha, hb, hab, e⟩ := hbetween _ hp' _ (hnear _ hδn) _ (hnear _ hδi) h
    have e1 := congrArg Complex.im e
    simp [hδ] at e1
    obtain rfl : b = 1 - a := by linarith
    linarith

/-- The ray on `(-1, v)` misses the cone on a side arc, as long as its projection misses the
projected arc. -/
theorem ne_smul_of_notMem {a : ℝ → Fin 3 → ℝ} (ha : IsSideArc a) {v : ℝ × ℝ}
    (hv : stereo ![-1, v.1, v.2] ∉ (fun σ => stereo (a σ)) '' Icc 0 1) :
    ∀ σ ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 ≤ k → a σ ≠ k • ![-1, v.1, v.2] := by
  intro σ hσ k hk e
  rcases hk.eq_or_lt with rfl | hk
  · have := ha.den_pos σ hσ
    simp [e, stereoDen] at this
  · refine hv ⟨σ, hσ, ?_⟩
    show stereo (a σ) = _
    rw [e, stereo_smul hk]

/-- Directions near the opposite of `d` whose projection misses a given side arc are dense. -/
theorem dense_bend_directions {a : ℝ → Fin 3 → ℝ} (ha : IsSideArc a) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hne : V.Nonempty) (hsmall : V ⊆ Metric.ball 0 (1 / 4)) :
    ∃ v ∈ V, stereo ![-1, v.1, v.2] ∉ (fun σ => stereo (a σ)) '' Icc 0 1 := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  set O := {w : ℂ | stereoInv w 0 < 0}
  let χ : ℂ → ℝ × ℝ := fun w => (-stereoInv w 1 / stereoInv w 0, -stereoInv w 2 / stereoInv w 0)
  have hO : IsOpen O := isOpen_lt ((continuous_apply 0).comp continuous_stereoInv) continuous_const
  have hχ : ContinuousOn χ O := by
    have hi : ∀ i, Continuous fun w => stereoInv w i := fun i =>
      (continuous_apply i).comp continuous_stereoInv
    exact (((hi 1).neg.continuousOn.div (hi 0).continuousOn fun w hw => ne_of_lt hw)).prodMk
      ((hi 2).neg.continuousOn.div (hi 0).continuousOn fun w hw => ne_of_lt hw)
  have hU : IsOpen (O ∩ χ ⁻¹' V) := hχ.isOpen_inter_preimage hO hV
  have hcont : ContinuousOn (fun σ => stereo (a σ)) (Icc 0 1) := ha.continuousOn_stereo
  have hsub : O ∩ χ ⁻¹' V ⊆ (fun σ => stereo (a σ)) '' Icc 0 1 := by
    rintro w ⟨hw, hwV⟩
    have he : ![-1, (χ w).1, (χ w).2] = (-stereoInv w 0)⁻¹ • stereoInv w := by
      have hw0 : stereoInv w 0 ≠ 0 := ne_of_lt hw
      ext i; fin_cases i <;> simp [χ] <;> field_simp
    have := hall _ hwV
    rwa [he, stereo_smul (inv_pos.2 (neg_pos.2 hw)), (stereo_stereoInv w).2] at this
  have hempty := interior_maximal hsub hU
  rw [interior_image_Icc_eq_empty hcont ha.injOn] at hempty
  obtain ⟨v, hv⟩ := hne
  have hv1 : |v.1| < 1 / 4 := (norm_fst_le v).trans_lt (mem_ball_zero_iff.1 (hsmall hv))
  have hpos : 0 < stereoDen ![-1, v.1, v.2] := stereoDen_pos (.inl (by
    intro e; simp at e; linarith [(abs_lt.1 hv1).1]))
  have he := stereoDen_smul_stereoInv hpos
  set w := stereo ![-1, v.1, v.2]
  set D := stereoDen ![-1, v.1, v.2]
  have hi : ∀ i, stereoInv w i = (![-1, v.1, v.2] : Fin 3 → ℝ) i / D := fun i => by
    rw [← he, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  refine hempty (?_ : w ∈ O ∩ χ ⁻¹' V)
  refine ⟨?_, ?_⟩
  · show stereoInv w 0 < 0
    rw [hi]; exact div_neg_of_neg_of_pos (by simp) hpos
  · show χ w ∈ V
    simp only [χ, hi]
    simpa [div_neg, neg_div, hpos.ne'] using hv

/-- A small bend whose ray misses the cones on two side arcs, the second reflected. -/
theorem exists_bend {a b : ℝ → Fin 3 → ℝ} (ha : IsSideArc a) (hb : IsSideArc b) :
    ∃ v : ℝ × ℝ, ‖v‖ ≤ 1 / 4 ∧ (∀ σ ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 ≤ k →
      a σ ≠ k • ![-1, v.1, v.2]) ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 ≤ k → b σ ≠ k • ![-1, -v.1, v.2] := by
  set B₀ := Metric.ball (0 : ℝ × ℝ) (1 / 4)
  have hclosed : IsClosed ((fun σ => stereo (a σ)) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn ha.continuousOn_stereo).isClosed
  -- the good directions for the first arc
  have hgood : IsOpen (B₀ ∩ (fun v : ℝ × ℝ => stereo ![-1, v.1, v.2]) ⁻¹'
      ((fun σ => stereo (a σ)) '' Icc 0 1)ᶜ) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ Metric.isOpen_ball hclosed.isOpen_compl
    have hm : Continuous fun v : ℝ × ℝ => (![-1, v.1, v.2] : Fin 3 → ℝ) :=
      continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    refine continuousOn_stereo.comp hm.continuousOn fun v hv => stereoDen_pos (.inl fun e => ?_)
    simp at e
    linarith [(abs_lt.1 ((norm_fst_le v).trans_lt (mem_ball_zero_iff.1 hv))).1]
  obtain ⟨v₀, hv₀, hv₀a⟩ := dense_bend_directions ha Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (by norm_num)⟩ Subset.rfl
  set G := B₀ ∩ (fun v : ℝ × ℝ => stereo ![-1, v.1, v.2]) ⁻¹'
    ((fun σ => stereo (a σ)) '' Icc 0 1)ᶜ
  obtain ⟨u, hu, hub⟩ := dense_bend_directions hb
    (V := (fun v : ℝ × ℝ => (-v.1, v.2)) ⁻¹' G) (hgood.preimage (by fun_prop))
    ⟨(-v₀.1, v₀.2), by rw [mem_preimage, neg_neg]; exact ⟨hv₀, hv₀a⟩⟩ fun v hv => by
      have := hv.1
      simpa [B₀, Prod.norm_def] using this
  refine ⟨(-u.1, u.2), (mem_ball_zero_iff.1 hu.1).le, ne_smul_of_notMem ha hu.2, ?_⟩
  simpa using ne_smul_of_notMem hb hub

end HandleCalculus.LineField

end
