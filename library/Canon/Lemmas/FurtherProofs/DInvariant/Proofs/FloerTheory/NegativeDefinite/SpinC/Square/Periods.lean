import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.CirclePeriod
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.Box

/-!
# The periods of the two factors of the box

On the handle a primitive of a cocycle which vanishes where the first vector is not zero takes on
the triangle of the box the value of the loop `u ↦ (u, v₀)` of the boundary, and a primitive of a
cocycle which vanishes where the second vector is long takes on the square the value of the loop
`v ↦ (u₀, v)`.  Both loops turn once in the positive sense.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.rimLoop`: the loop `u ↦ (u,
  v₀)`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.coreLoop`: the loop `v ↦ (u₀,
  v)`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.singularCoboundary_frontMap`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.singularCoboundary_backMap`.
-/

open Set Metric AlgebraicTopology SingularCochain SingularSimplex CategoryTheory Simplicial Opposite

open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open _root_.FloerTheory.NegativeDefinite.TraceSquare

/-- The first unit vector of the plane. -/
def unitVector : Plane := circlePoint 0

theorem norm_unitVector : ‖unitVector‖ = 1 :=
  norm_eq_of_mem_sphere _

theorem circlePoint_mem_closedBall (t : ℝ) :
    (circlePoint t : Plane) ∈ closedBall (0 : Plane) 1 :=
  sphere_subset_closedBall (circlePoint t).2

/-- The loop `u ↦ (u, v₀)` of the handle. -/
def rimLoop : C(ℝ, ↥fullHandle) :=
  ⟨fun t => ⟨((circlePoint t : Plane), unitVector),
    circlePoint_mem_closedBall t, circlePoint_mem_closedBall 0⟩,
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_circlePoint).prodMk
      continuous_const) _⟩

/-- The loop `v ↦ (u₀, v)` of the handle. -/
def coreLoop : C(ℝ, ↥fullHandle) :=
  ⟨fun t => ⟨(unitVector, (circlePoint t : Plane)),
    circlePoint_mem_closedBall 0, circlePoint_mem_closedBall t⟩,
    Continuous.subtype_mk (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_circlePoint)) _⟩

/-- A chord shorter than a half turn misses the origin. -/
theorem chord_ne_zero {t₀ t₁ s : ℝ} (h01 : t₀ ≤ t₁) (hhalf : t₁ < t₀ + 1 / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • (circlePoint t₀ : Plane) + s • (circlePoint t₁ : Plane) ≠ 0 := fun h => by
  have hpos : ∀ t ∈ Icc t₀ t₁,
      0 < ⟪(circlePoint ((t₀ + t₁) / 2) : Plane), (circlePoint t : Plane)⟫ := fun t ht => by
    rw [inner_circlePoint]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have h' := congrArg (fun w : Plane => ⟪(circlePoint ((t₀ + t₁) / 2) : Plane), w⟫) h
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h'
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0] at h'
    linarith [hpos t₀ ⟨le_rfl, h01⟩]
  · nlinarith [mul_pos h0 (hpos t₁ ⟨h01, le_rfl⟩),
      mul_nonneg (sub_nonneg.2 hs.2) (hpos t₀ ⟨le_rfl, h01⟩).le]

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

/-- **An edge.**  The value of a cochain on a segment read through `G` as a chord, forwards and
backwards, is that of the arc, when the cochain is closed where the chord runs. -/
theorem map_edge {Y : Type} [TopologicalSpace Y] {θ : singularCochain Y A 1} {Z : Set Y}
    (hθ : IsVanishingOn (singularCoboundary R Y A 1 θ) Z)
    (Φ : C(↥({0}ᶜ : Set Plane), ↥Z)) (L : C(ℝ, ↥Z))
    (hL : ∀ t, L t = Φ ⟨circlePoint t, ne_zero_of_mem_unit_sphere (circlePoint t)⟩)
    {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hhalf : t₁ < t₀ + 1 / 2) (G : C(Plane, Y)) (P Q : Plane)
    (hG : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ∀ hs : (1 - s) • (circlePoint t₀ : Plane) + s • (circlePoint t₁ : Plane) ∈ ({0}ᶜ : Set Plane),
      G ((1 - s) • P + s • Q) = (Φ ⟨_, hs⟩ : Y)) :
    θ (seg G P Q) =
        singularCochainMap R A 1 ((ContinuousMap.id Y).restrict Z) θ (seg L t₀ t₁) ∧
      θ (seg G Q P) =
        -singularCochainMap R A 1 ((ContinuousMap.id Y).restrict Z) θ (seg L t₀ t₁) := by
  set incl : C(↥Z, Y) := (ContinuousMap.id Y).restrict Z
  set φ := singularCochainMap R A 1 incl θ
  have hφ : φ ∈ oneCocycles ↥Z A := mem_oneCocycles_comap incl (fun z => z.2) hθ
  let g : C(ℝ, ↥Z) := Φ.comp
    ⟨fun s => ⟨(1 - (clampI s : ℝ)) • (circlePoint t₀ : Plane) +
        (clampI s : ℝ) • (circlePoint t₁ : Plane), chord_ne_zero h01 hhalf (clampI s).2⟩,
      Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
        clampI.continuous)).smul continuous_const).add ((continuous_subtype_val.comp
          clampI.continuous).smul continuous_const)) _⟩
  have hg : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), g s =
      Φ ⟨(1 - s) • (circlePoint t₀ : Plane) + s • (circlePoint t₁ : Plane),
        chord_ne_zero h01 hhalf hs⟩ := fun s hs => by
    show Φ _ = _
    refine congrArg Φ (Subtype.ext ?_)
    show (1 - (clampI s : ℝ)) • _ + (clampI s : ℝ) • _ = _
    rw [show clampI s = ⟨s, hs⟩ from clampI_coe ⟨s, hs⟩]
  have harc : φ (seg g 0 1) = φ (seg L t₀ t₁) :=
    map_seg_chord hφ Φ L hL h01 hhalf g 0 1 fun s hs hne => by
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
      exact hg s hs
  have e : ∀ (a b : ℝ) (P' Q' : Plane),
      (∀ s ∈ Icc (0 : ℝ) 1, G ((1 - s) • P' + s • Q') = (g ((1 - s) * a + s * b) : Y)) →
        θ (seg G P' Q') = φ (seg g a b) := fun a b P' Q' hh => by
    show θ (seg G P' Q') = singularCochainMap R A 1 incl θ (seg g a b)
    rw [singularCochainMap_apply, map_seg_apply]
    exact congrArg θ (seg_congr fun s hs => hh s hs)
  refine ⟨(e 0 1 P Q fun s hs => ?_).trans harc,
    (e 1 0 Q P fun s hs => ?_).trans ((map_seg_swap hφ g 0 1).trans (by rw [harc]))⟩
  · rw [mul_zero, zero_add, mul_one, hG s hs (chord_ne_zero h01 hhalf hs), hg s hs]
  · have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hQ : (1 - s) • Q + s • P = (1 - (1 - s)) • P + (1 - s) • Q := by
      rw [sub_sub_cancel]; exact add_comm _ _
    rw [mul_zero, add_zero, mul_one, hQ, hG (1 - s) hs' (chord_ne_zero h01 hhalf hs'), hg _ hs']

/-- The point of a half turn later. -/
theorem circlePoint_add_half (t : ℝ) :
    (circlePoint (t + 1 / 2) : Plane) = -(circlePoint t : Plane) := by
  have e : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
  rw [coe_circlePoint, coe_circlePoint, e, Real.cos_add_pi, Real.sin_add_pi]
  ext i
  fin_cases i <;> simp

theorem coe_circlePoint_third :
    (circlePoint (1 / 3) : Plane) = !₂[-(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
  have e : 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 := by ring
  rw [coe_circlePoint, e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]

theorem coe_circlePoint_twoThirds :
    (circlePoint (2 / 3) : Plane) = !₂[-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)] := by
  have e : 2 * Real.pi * (2 / 3) = Real.pi / 3 + Real.pi := by ring
  rw [coe_circlePoint, e, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three]

theorem coe_circlePoint_eighth :
    (circlePoint (1 / 8) : Plane) = !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
  have e : 2 * Real.pi * (1 / 8) = Real.pi / 4 := by ring
  rw [coe_circlePoint, e, Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem coe_circlePoint_threeEighths :
    (circlePoint (3 / 8) : Plane) = !₂[-(Real.sqrt 2 / 2), Real.sqrt 2 / 2] := by
  have e : 2 * Real.pi * (3 / 8) = Real.pi - Real.pi / 4 := by ring
  rw [coe_circlePoint, e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

variable {r : ℝ}

/-- The part of the handle off the middle disc. -/
def offDisc : Set ↥fullHandle := {q | (q : Plane × Plane).1 ≠ 0}

/-- The outer part of the handle. -/
def outerPart (r : ℝ) : Set ↥fullHandle := {q | r ≤ ‖(q : Plane × Plane).2‖}

/-- **The period of the triangle.** -/
theorem singularCoboundary_frontMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    {θ : singularCochain ↥fullHandle A 1}
    (hθ : IsVanishingOn (singularCoboundary R ↥fullHandle A 1 θ) offDisc) :
    singularCoboundary R ↥fullHandle A 1 θ
        (affineSimplex (frontMap hr) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) =
      θ (seg rimLoop 0 1) := by
  have hs₂ : (0 : ℝ) < 1 / 2 := by norm_num
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  set v₁ : Plane := clip r !₂[-1, -1]
  have hv₁ : v₁ ∈ closedBall (0 : Plane) 1 :=
    mem_closedBall_zero_iff.2 ((norm_clip_le hr0 _).trans hr.2.le)
  set φ := singularCochainMap R A 1 ((ContinuousMap.id ↥fullHandle).restrict offDisc) θ
  have hφ : φ ∈ oneCocycles ↥offDisc A := mem_oneCocycles_comap _ (fun z => z.2) hθ
  let Φ : C(↥({0}ᶜ : Set Plane), ↥offDisc) :=
    ⟨fun w => ⟨⟨(clip 1 ((1 / 4 : ℝ) • (w : Plane)), v₁),
      mem_closedBall_zero_iff.2 (norm_clip_le one_pos _), hv₁⟩, fun h0 =>
        w.2 ((smul_eq_zero.1 ((clip_eq_zero_iff one_pos).1 h0)).resolve_left (by norm_num))⟩,
      (((continuous_clip one_pos).comp (continuous_subtype_val.const_smul (1 / 4 : ℝ))).prodMk
        continuous_const).subtype_mk _ |>.subtype_mk _⟩
  let L : C(ℝ, ↥offDisc) := Φ.comp ⟨fun t => ⟨circlePoint t,
    ne_zero_of_mem_unit_sphere (circlePoint t)⟩,
      (continuous_subtype_val.comp continuous_circlePoint).subtype_mk _⟩
  have hL : ∀ t, L t = Φ ⟨circlePoint t, ne_zero_of_mem_unit_sphere (circlePoint t)⟩ :=
    fun t => rfl
  -- the three edges
  have edge : ∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ → t₁ < t₀ + 1 / 2 → ∀ P Q : Plane,
      frontTriangle P = (1 / 4 : ℝ) • (circlePoint t₀ : Plane) →
      frontTriangle Q = (1 / 4 : ℝ) • (circlePoint t₁ : Plane) →
      θ (seg (frontMap hr) P Q) = φ (seg L t₀ t₁) ∧
        θ (seg (frontMap hr) Q P) = -φ (seg L t₀ t₁) := by
    intro t₀ t₁ h01 hhalf P Q hP hQ
    refine map_edge hθ Φ L hL h01 hhalf (frontMap hr) P Q fun s hs hne => Subtype.ext ?_
    refine Prod.ext ?_ rfl
    show clip (1 / 2) (frontTriangle _) = clip 1 ((1 / 4 : ℝ) • _)
    have e : frontTriangle ((1 - s) • P + s • Q) = (1 / 4 : ℝ) •
        ((1 - s) • (circlePoint t₀ : Plane) + s • (circlePoint t₁ : Plane)) := by
      rw [smul_add, smul_comm, ← hP, smul_comm, ← hQ]
      ext i
      fin_cases i <;> simp [frontTriangle] <;> ring
    have hn : ‖(1 / 4 : ℝ) •
        ((1 - s) • (circlePoint t₀ : Plane) + s • (circlePoint t₁ : Plane))‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.1 ?_)
      exact (convex_closedBall (0 : Plane) 1) (circlePoint_mem_closedBall _)
        (circlePoint_mem_closedBall _) (by linarith [hs.2]) hs.1 (by ring)
    rw [e, clip_of_le hs₂ (hn.trans (by norm_num)), clip_of_le one_pos (hn.trans (by norm_num))]
  have v0 : frontTriangle !₂[0, 0] = (1 / 4 : ℝ) • (circlePoint 0 : Plane) := by
    rw [circlePoint_zero]
    ext i; fin_cases i <;> simp [frontTriangle]
  have v1' : frontTriangle !₂[0, 0] = (1 / 4 : ℝ) • (circlePoint 1 : Plane) := by
    rw [v0, ← circlePoint_add_one 0, zero_add]
  have vA : frontTriangle !₂[1, 0] = (1 / 4 : ℝ) • (circlePoint (1 / 3) : Plane) := by
    rw [coe_circlePoint_third]
    ext i; fin_cases i <;> simp [frontTriangle] <;> ring
  have vB : frontTriangle !₂[1, 1] = (1 / 4 : ℝ) • (circlePoint (2 / 3) : Plane) := by
    rw [coe_circlePoint_twoThirds]
    ext i; fin_cases i <;> simp [frontTriangle] <;> ring
  rw [singularCoboundary_affineSimplex_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [(edge (by norm_num) (by norm_num) _ _ vA vB).1, (edge (by norm_num) (by norm_num) _ _ vB v1').2,
    (edge (by norm_num) (by norm_num) _ _ v0 vA).1]
  -- the whole turn, moved to the rim
  let K : C(ℝ × ℝ, ↥offDisc) :=
    ⟨fun p => ⟨⟨(((1 - (clampI p.1 : ℝ)) / 4 + (clampI p.1 : ℝ)) • (circlePoint p.2 : Plane),
        (1 - (clampI p.1 : ℝ)) • v₁ + (clampI p.1 : ℝ) • unitVector),
      mem_closedBall_zero_iff.2 (by
        have h₁ := (clampI p.1).2.1
        have h₂ := (clampI p.1).2.2
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith),
      (convex_closedBall (0 : Plane) 1) hv₁ (circlePoint_mem_closedBall 0)
        (unitInterval.one_minus_nonneg _) (clampI p.1).2.1 (by ring)⟩, fun h0 => by
        rcases smul_eq_zero.1 h0 with h0 | h0
        · linarith [(clampI p.1).2.1, (clampI p.1).2.2]
        · exact ne_zero_of_mem_unit_sphere (circlePoint p.2) h0⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (by
        have hc : Continuous fun p : ℝ × ℝ => (clampI p.1 : ℝ) :=
          continuous_subtype_val.comp (clampI.continuous.comp continuous_fst)
        exact ((((continuous_const.sub hc).div_const 4).add hc).smul
          (continuous_subtype_val.comp (continuous_circlePoint.comp continuous_snd))).prodMk
            (((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_const))) _) _⟩
  have h0 : seg L 0 1 = seg K ((0, 0) : ℝ × ℝ) (0, 1) := seg_congr fun s _ => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · show clip 1 ((1 / 4 : ℝ) • (circlePoint ((1 - s) • 0 + s • 1) : Plane)) = _
      rw [clip_of_le one_pos (by rw [norm_smul, norm_eq_of_mem_sphere]; norm_num)]
      simp [K, clampI_zero]
    · show v₁ = _
      simp [K, clampI_zero]
  have h1 : φ (seg K ((1, 0) : ℝ × ℝ) (1, 1)) = θ (seg rimLoop 0 1) := by
    show singularCochainMap R A 1 ((ContinuousMap.id ↥fullHandle).restrict offDisc) θ _ = _
    rw [singularCochainMap_apply, map_seg_apply]
    refine congrArg θ (seg_congr fun s _ => Subtype.ext (Prod.ext ?_ ?_))
    · simp [K, rimLoop, clampI_one]
    · simp [K, rimLoop, clampI_one]
  rw [← h1, ← map_seg_eq_of_homotopy hφ K (fun s _ => Subtype.ext (Subtype.ext (Prod.ext
    (by simp [K, show circlePoint 1 = circlePoint 0 by rw [← circlePoint_add_one 0, zero_add]])
    (by simp [K])))), ← h0, map_seg_add hφ L 0 (1 / 3) 1, map_seg_add hφ L (1 / 3) (2 / 3) 1]
  abel

/-- **The period of the square.** -/
theorem singularCoboundary_backMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    {θ : singularCochain ↥fullHandle A 1}
    (hθ : IsVanishingOn (singularCoboundary R ↥fullHandle A 1 θ) (outerPart r)) :
    singularCoboundary R ↥fullHandle A 1 θ
          (affineSimplex (backMap hr) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
        singularCoboundary R ↥fullHandle A 1 θ
          (affineSimplex (backMap hr) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) =
      θ (seg coreLoop 0 1) := by
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  set p : Plane := clip (1 / 2) (frontTriangle !₂[1, 1])
  have hp : p ∈ closedBall (0 : Plane) 1 :=
    mem_closedBall_zero_iff.2 ((norm_clip_le (by norm_num) _).trans (by norm_num))
  set φ := singularCochainMap R A 1 ((ContinuousMap.id ↥fullHandle).restrict (outerPart r)) θ
  have hφ : φ ∈ oneCocycles ↥(outerPart r) A := mem_oneCocycles_comap _ (fun z => z.2) hθ
  have hnorm : ∀ w : Plane, w ≠ 0 → ‖r • ‖w‖⁻¹ • w‖ = r := fun w hw => by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw),
      mul_one, Real.norm_of_nonneg hr0.le]
  let Φ : C(↥({0}ᶜ : Set Plane), ↥(outerPart r)) :=
    ⟨fun w => ⟨⟨(p, r • ‖(w : Plane)‖⁻¹ • (w : Plane)), hp,
      mem_closedBall_zero_iff.2 ((hnorm _ w.2).le.trans hr.2.le)⟩, (hnorm _ w.2).ge⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk
        (((continuous_norm.comp continuous_subtype_val).inv₀ fun w =>
          norm_ne_zero_iff.2 w.2).smul continuous_subtype_val |>.const_smul r)) _) _⟩
  let L : C(ℝ, ↥(outerPart r)) := Φ.comp ⟨fun t => ⟨circlePoint t,
    ne_zero_of_mem_unit_sphere (circlePoint t)⟩,
      (continuous_subtype_val.comp continuous_circlePoint).subtype_mk _⟩
  have hL : ∀ t, L t = Φ ⟨circlePoint t, ne_zero_of_mem_unit_sphere (circlePoint t)⟩ :=
    fun t => rfl
  have edge : ∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ → t₁ < t₀ + 1 / 2 → ∀ P Q : Plane,
      backSquare P = Real.sqrt 2 • (circlePoint t₀ : Plane) →
      backSquare Q = Real.sqrt 2 • (circlePoint t₁ : Plane) →
      (∀ s : ℝ, 1 ≤ ‖backSquare ((1 - s) • P + s • Q)‖) →
      θ (seg (backMap hr) P Q) = φ (seg L t₀ t₁) ∧
        θ (seg (backMap hr) Q P) = -φ (seg L t₀ t₁) := by
    intro t₀ t₁ h01 hhalf P Q hP hQ hside
    refine map_edge hθ Φ L hL h01 hhalf (backMap hr) P Q fun s hs hne => Subtype.ext ?_
    refine Prod.ext rfl ?_
    set w := (1 - s) • (circlePoint t₀ : Plane) + s • (circlePoint t₁ : Plane)
    show clip r (backSquare _) = r • ‖w‖⁻¹ • w
    have e : backSquare ((1 - s) • P + s • Q) = Real.sqrt 2 • w := by
      rw [smul_add, smul_comm, ← hP, smul_comm, ← hQ]
      ext i
      fin_cases i <;> simp [backSquare] <;> ring
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hwn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hne
    rw [e, clip, max_eq_right (hr.2.le.trans ((e ▸ hside s : 1 ≤ ‖Real.sqrt 2 • w‖))), smul_smul,
      smul_smul, norm_smul, Real.norm_of_nonneg h2.le]
    congr 1
    field_simp
  have e5 : (circlePoint (5 / 8) : Plane) = -(circlePoint (1 / 8) : Plane) := by
    rw [show (5 / 8 : ℝ) = 1 / 8 + 1 / 2 by norm_num, circlePoint_add_half]
  have e7 : (circlePoint (7 / 8) : Plane) = -(circlePoint (3 / 8) : Plane) := by
    rw [show (7 / 8 : ℝ) = 3 / 8 + 1 / 2 by norm_num, circlePoint_add_half]
  have per : ∀ t, (circlePoint (t + 1) : Plane) = (circlePoint t : Plane) := fun t => by
    rw [circlePoint_add_one]
  have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
  have v00 : backSquare !₂[0, 0] = Real.sqrt 2 • (circlePoint (5 / 8) : Plane) := by
    rw [e5, coe_circlePoint_eighth]
    ext i; fin_cases i <;> simp [backSquare, h2]
  have v10 : backSquare !₂[1, 0] = Real.sqrt 2 • (circlePoint (7 / 8) : Plane) := by
    rw [e7, coe_circlePoint_threeEighths]
    ext i; fin_cases i <;> norm_num [backSquare, h2]
  have v11 : backSquare !₂[1, 1] = Real.sqrt 2 • (circlePoint (9 / 8) : Plane) := by
    rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, per, coe_circlePoint_eighth]
    ext i; fin_cases i <;> norm_num [backSquare, h2]
  have v01 : backSquare !₂[0, 1] = Real.sqrt 2 • (circlePoint (11 / 8) : Plane) := by
    rw [show (11 / 8 : ℝ) = 3 / 8 + 1 by norm_num, per, coe_circlePoint_threeEighths]
    ext i; fin_cases i <;> norm_num [backSquare, h2]
  have v00' : backSquare !₂[0, 0] = Real.sqrt 2 • (circlePoint (13 / 8) : Plane) := by
    rw [show (13 / 8 : ℝ) = 5 / 8 + 1 by norm_num, per, v00]
  rw [singularCoboundary_affineSimplex_two, singularCoboundary_affineSimplex_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [(edge (by norm_num) (by norm_num) _ _ v00 v10 fun s =>
      norm_backSquare_of_side (Or.inr (Or.inr (Or.inl (by simp))))).1,
    (edge (by norm_num) (by norm_num) _ _ v10 v11 fun s =>
      norm_backSquare_of_side (Or.inr (Or.inl (by simp)))).1,
    (edge (by norm_num) (by norm_num) _ _ v11 v01 fun s =>
      norm_backSquare_of_side (Or.inr (Or.inr (Or.inr (by simp))))).2,
    (edge (by norm_num) (by norm_num) _ _ v01 v00' fun s =>
      norm_backSquare_of_side (Or.inl (by simp))).2]
  have hn : ∀ q : ℝ × ℝ,
      ‖((1 - (clampI q.1 : ℝ)) * r + (clampI q.1 : ℝ)) • (circlePoint q.2 : Plane)‖ =
        (1 - (clampI q.1 : ℝ)) * r + (clampI q.1 : ℝ) := fun q => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg]
    nlinarith [(clampI q.1).2.1, (clampI q.1).2.2]
  have hK₁ : ∀ q : ℝ × ℝ,
      ((1 - (clampI q.1 : ℝ)) • p + (clampI q.1 : ℝ) • unitVector,
        ((1 - (clampI q.1 : ℝ)) * r + (clampI q.1 : ℝ)) • (circlePoint q.2 : Plane)) ∈ fullHandle :=
    fun q => ⟨(convex_closedBall (0 : Plane) 1) hp (circlePoint_mem_closedBall 0)
      (unitInterval.one_minus_nonneg _) (clampI q.1).2.1 (by ring),
      mem_closedBall_zero_iff.2 (by
        rw [hn q]; nlinarith [(clampI q.1).2.1, (clampI q.1).2.2, hr.2])⟩
  have hK₂ : ∀ q : ℝ × ℝ, (⟨_, hK₁ q⟩ : ↥fullHandle) ∈ outerPart r := fun q => by
    show r ≤ ‖((1 - (clampI q.1 : ℝ)) * r + (clampI q.1 : ℝ)) • (circlePoint q.2 : Plane)‖
    rw [hn q]
    nlinarith [(clampI q.1).2.1, (clampI q.1).2.2, hr.2]
  let K : C(ℝ × ℝ, ↥(outerPart r)) :=
    ⟨fun q => ⟨⟨_, hK₁ q⟩, hK₂ q⟩, Continuous.subtype_mk (Continuous.subtype_mk (by
      have hc : Continuous fun q : ℝ × ℝ => (clampI q.1 : ℝ) :=
        continuous_subtype_val.comp (clampI.continuous.comp continuous_fst)
      exact (((continuous_const.sub hc).smul continuous_const).add
        (hc.smul continuous_const)).prodMk (((((continuous_const.sub hc).mul continuous_const).add
          hc)).smul (continuous_subtype_val.comp (continuous_circlePoint.comp continuous_snd))))
      hK₁) hK₂⟩
  have h0 : seg L 0 1 = seg K ((0, 0) : ℝ × ℝ) (0, 1) := seg_congr fun s _ => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · show p = _
      simp [K, clampI_zero]
    · show r • ‖_‖⁻¹ • _ = _
      simp [K, clampI_zero]
  have h1 : φ (seg K ((1, 0) : ℝ × ℝ) (1, 1)) = θ (seg coreLoop 0 1) := by
    show singularCochainMap R A 1 ((ContinuousMap.id ↥fullHandle).restrict (outerPart r)) θ _ = _
    rw [singularCochainMap_apply, map_seg_apply]
    refine congrArg θ (seg_congr fun s _ => Subtype.ext (Prod.ext ?_ ?_))
    · simp [K, coreLoop, clampI_one]
    · simp [K, coreLoop, clampI_one]
  have hper : ∀ t, L (t + 1) = L t := fun t =>
    congrArg Φ (Subtype.ext (per t))
  rw [← h1, ← map_seg_eq_of_homotopy hφ K (fun s _ => Subtype.ext (Subtype.ext (Prod.ext
    (by simp [K]) (by simp [K, show circlePoint 1 = circlePoint 0 by
      rw [← circlePoint_add_one 0, zero_add]])))), ← h0, ← map_seg_add_one hφ L hper (5 / 8),
    show (5 / 8 : ℝ) + 1 = 13 / 8 by norm_num, map_seg_add hφ L (5 / 8) (7 / 8) (13 / 8),
    map_seg_add hφ L (7 / 8) (9 / 8) (13 / 8), map_seg_add hφ L (9 / 8) (11 / 8) (13 / 8)]
  abel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

end
