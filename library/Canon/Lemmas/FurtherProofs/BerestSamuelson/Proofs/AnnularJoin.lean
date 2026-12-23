/-
The curve that runs up a strand, once along a ring and on is a strand that winds round the annulus.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularCrossing

/-!
# The curve that joins a strand and a ring in a thickened annulus

A smoothed crossing of a strand and a ring is one curve, which runs up the strand, once round the
annulus along the ring and on. Its position never decreases, and where the position rests the angle
moves. The straight path from this curve to a graph over the positions that rises by one therefore
consists of arcs, and the curve is isotopic to the strand over that graph.

## Main result

* `Canon.Skein.IsAnnularChart.isIsotopic_joined`: the joined curve is a strand that winds once.

Route: the sum of the angle and the position is the parameter, so the curve is embedded, and any
part of the straight path after its start has a strictly increasing position.
-/

open scoped Manifold ContDiff
open Set Function Module Bundle

noncomputable section

namespace Canon.Skein

open Encircling (upperArc lowerArc)

/-! ### The joined curve over the positions -/

/-- The joined curve never goes back. -/
theorem monotone_joinedPos : Monotone joinedPos := fun σ τ h => by
  have h1 := Encircling.monotone_lowerArc (show 8 * σ + 4 ≤ 8 * τ + 4 by linarith)
  have h2 := Encircling.monotone_upperArc (show 8 * σ - 4 ≤ 8 * τ - 4 by linarith)
  rw [joinedPos, joinedPos]
  linarith

theorem contDiff_joinedAngle : ContDiff ℝ ∞ joinedAngle := by
  have := Encircling.contDiff_upperArc
  unfold joinedAngle
  fun_prop

theorem contDiff_joinedPos : ContDiff ℝ ∞ joinedPos := by
  have := Encircling.contDiff_upperArc
  have := Encircling.contDiff_lowerArc
  unfold joinedPos
  fun_prop

theorem contDiff_joinedHeight : ContDiff ℝ ∞ joinedHeight := by
  have := Encircling.contDiff_upperArc
  have := Encircling.contDiff_lowerArc
  have := contDiff_bend
  unfold joinedHeight
  fun_prop

/-- The joined curve is below the ring only at the start and above it only at the end. -/
theorem joinedAngle_cases (σ : ℝ) : joinedAngle σ ∈ Ioo 0 1 ∨ joinedAngle σ = 0 ∧ joinedPos σ < 0 ∨
    joinedAngle σ = 1 ∧ 0 < joinedPos σ := by
  rcases le_total σ 0 with h | h
  · obtain ⟨u, rfl⟩ : ∃ u, σ = (u - 4) / 8 := ⟨8 * σ + 4, by ring⟩
    obtain ⟨h1, h2, -⟩ := joined_of_nonpos (u := u) (by linarith)
    have h3 := Encircling.upperArc_nonneg u
    have h4 := Encircling.monotone_upperArc (show u ≤ 4 by linarith)
    rw [(Encircling.arcs_of_half_le (u := 4) (by norm_num)).1] at h4
    rw [h1, h2]
    rcases h3.eq_or_lt with h5 | h5
    · have h6 := smoothingWidth_pos u
      have h7 : u = -smoothingWidth u := by rw [upperArc] at h5; linarith
      refine .inr (.inl ⟨by rw [← h5]; simp, ?_⟩)
      rw [lowerArc]
      linarith
    · exact .inl ⟨by linarith, by linarith⟩
  · obtain ⟨u, rfl⟩ : ∃ u, σ = (u + 4) / 8 := ⟨8 * σ - 4, by ring⟩
    obtain ⟨h1, h2, -⟩ := joined_of_nonneg (u := u) (by linarith)
    have h3 := Encircling.lowerArc_nonpos u
    have h4 := Encircling.monotone_lowerArc (show -4 ≤ u by linarith)
    rw [(Encircling.arcs_of_le_neg_half (u := -4) (by norm_num)).2] at h4
    rw [h1, h2]
    rcases h3.eq_or_lt with h5 | h5
    · have h6 := smoothingWidth_pos u
      have h7 : u = smoothingWidth u := by rw [lowerArc] at h5; linarith
      refine .inr (.inr ⟨by rw [h5]; simp, ?_⟩)
      rw [upperArc]
      linarith
    · exact .inl ⟨by linarith, by linarith⟩

/-- The joined curve stays between the strand and the ring. -/
theorem joinedHeight_mem (σ : ℝ) : joinedHeight σ ∈ Icc 0 (1 / 32) := by
  rcases le_total σ 0 with h | h
  · obtain ⟨u, rfl⟩ : ∃ u, σ = (u - 4) / 8 := ⟨8 * σ + 4, by ring⟩
    rw [(joined_of_nonpos (by linarith)).2.2]
    exact ⟨by linarith [bend_le (upperArc u ^ 2)], by linarith [bend_nonneg (upperArc u ^ 2)]⟩
  · obtain ⟨u, rfl⟩ : ∃ u, σ = (u + 4) / 8 := ⟨8 * σ - 4, by ring⟩
    rw [(joined_of_nonneg (by linarith)).2.2]
    exact ⟨by linarith [bend_le (lowerArc u ^ 2)], by linarith [bend_nonneg (lowerArc u ^ 2)]⟩

/-- The parameter of the joined curve at a position. -/
def joinedTime (s : ℝ) : ℝ := s + Real.smoothTransition ((4 * s + 3) / 6) - 1 / 2

theorem contDiff_joinedTime : ContDiff ℝ ∞ joinedTime := by
  have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold joinedTime
  fun_prop

theorem joinedTime_of_le {s : ℝ} (hs : s ≤ -(3 / 4)) : joinedTime s = s - 1 / 2 := by
  rw [joinedTime, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

theorem joinedTime_of_ge {s : ℝ} (hs : 3 / 4 ≤ s) : joinedTime s = s + 1 / 2 := by
  rw [joinedTime, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem deriv_joinedTime_pos (s : ℝ) : 0 < deriv joinedTime s := by
  have h := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    ((4 * s + 3) / 6)).hasDerivAt.comp s
      ((((hasDerivAt_id' s).const_mul 4).add_const 3).div_const 6)
  have h' : HasDerivAt joinedTime _ s := ((hasDerivAt_id' s).add h).sub_const (1 / 2)
  rw [h'.deriv]
  have := Real.smoothTransition.monotone.deriv_nonneg (x := (4 * s + 3) / 6)
  positivity

theorem strictMono_joinedTime : StrictMono joinedTime :=
  strictMono_of_deriv_pos deriv_joinedTime_pos

/-- The positions across the annulus give all parameters of the joined curve. -/
theorem image_joinedTime : joinedTime '' Ioo (-1) 1 = Ioo (-(3 / 2)) (3 / 2) := by
  have h1 := joinedTime_of_le (s := -1) (by norm_num)
  have h2 := joinedTime_of_ge (s := 1) (by norm_num)
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨by linarith [strictMono_joinedTime hs.1], by linarith [strictMono_joinedTime hs.2]⟩
  · have h := intermediate_value_Ioo (by norm_num) contDiff_joinedTime.continuous.continuousOn
      (a := -1) (b := 1)
    rw [h1, h2] at h
    norm_num at h ⊢
    exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : EuclideanSpace ℝ (Fin 3) → M}

namespace IsAnnularChart

/-- Moving framed points with vertical vectors of constant length. -/
theorem contMDiff_verticalPoint (hP : IsAnnularChart o P) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x s h : F → ℝ} (hx : ContDiff ℝ ∞ x) (hs : ContDiff ℝ ∞ s)
    (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    ContMDiff 𝓘(ℝ, F) I.tangent ∞ fun u => annularPoint I P a (x u) (s u) (h u) :=
  (LineKink.contMDiff_framed hP.smooth).comp
    ((contDiff_euclidean.2 fun i => by fin_cases i; exacts [hx, hs, hh] :
      ContDiff ℝ ∞ fun u => (!₂[x u, s u, h u] : EuclideanSpace ℝ (Fin 3))).prodMk
        (contDiff_const (c := a • vertical))).contMDiff

/-- A curve with vertical framing that is not vertical is a band. -/
theorem isBandAt_vertical (hP : IsAnnularChart o P) {a : ℝ} (ha : a ≠ 0) {x s h : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) {u : ℝ}
    (hu : deriv x u ≠ 0 ∨ deriv s u ≠ 0) :
    IsBandAt (fun u => annularPoint I P a (x u) (s u) (h u)) u := by
  refine ⟨hP.contMDiff_verticalPoint hx hs hh a u, ?_⟩
  have hd : HasDerivAt (fun u : ℝ => (!₂[x u, s u, h u] : EuclideanSpace ℝ (Fin 3)))
      (deriv x u • EuclideanSpace.single 0 1 + deriv s u • EuclideanSpace.single 1 1 +
        deriv h u • EuclideanSpace.single 2 1) u := by
    refine ((((hx.differentiable (by simp) u).hasDerivAt.smul_const _).add
      ((hs.differentiable (by simp) u).hasDerivAt.smul_const _)).add
        ((hh.differentiable (by simp) u).hasDerivAt.smul_const _)).congr_of_eventuallyEq
          (.of_forall fun v => ?_)
    ext i
    fin_cases i <;> simp
  refine LineKink.linearIndependent_framed hP.smooth hP.positive.injective_mfderiv hd ?_
  rcases hu with hu | hu
  · exact linearIndependent_pair_of_minor 0 2 (by simp [vertical, ha, hu])
  · exact linearIndependent_pair_of_minor 1 2 (by simp [vertical, ha, hu])

/-- Near its ends the joined curve is the strand. -/
theorem joined_joinedTime {s : ℝ} (hs : 3 / 4 ≤ |s|) :
    joinedAngle (joinedTime s) = (if 0 ≤ s then 1 else 0) ∧ joinedPos (joinedTime s) = s ∧
      joinedHeight (joinedTime s) = 0 := by
  rcases le_abs'.1 hs with h | h
  · obtain ⟨h1, h2, h3⟩ := joined_of_nonpos (u := 8 * s) (by linarith)
    obtain ⟨h4, h5⟩ := Encircling.arcs_of_le_neg_half (u := 8 * s) (by linarith)
    rw [joinedTime_of_le h, show s - 1 / 2 = (8 * s - 4) / 8 by ring, h1, h2, h3, h4, h5,
      bend_zero_sq, if_neg (by linarith)]
    exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨h1, h2, h3⟩ := joined_of_nonneg (u := 8 * s) (by linarith)
    obtain ⟨h4, h5⟩ := Encircling.arcs_of_half_le (u := 8 * s) (by linarith)
    rw [joinedTime_of_ge h, show s + 1 / 2 = (8 * s + 4) / 8 by ring, h1, h2, h3, h4, h5,
      bend_zero_sq, if_pos (by linarith)]
    exact ⟨by ring, by ring, by ring⟩

/-- **The joined curve is a strand over a graph** up to isotopy. -/
theorem isIsotopic_joined [T2Space M] (hP : IsAnnularChart o P) {C : Set (TangentBundle I M)}
    (hC : Disjoint (TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) {ν : ℤ} (hν : ν = 1 ∨ ν = -1) {L L' : FramedLink I M}
    (hL : L.support = C ∪ joinedPoint I P ν '' Ioo (-(3 / 2)) (3 / 2))
    (hL' : L'.support = C ∪ annularStrand I P (1 / 2) (fun s => ν * η s)) : L.IsIsotopic L' := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hX : ContDiff ℝ ∞ fun s => joinedAngle (joinedTime s) :=
    contDiff_joinedAngle.comp contDiff_joinedTime
  have hY : ContDiff ℝ ∞ fun s => joinedPos (joinedTime s) :=
    contDiff_joinedPos.comp contDiff_joinedTime
  have hZ : ContDiff ℝ ∞ fun s => joinedHeight (joinedTime s) :=
    contDiff_joinedHeight.comp contDiff_joinedTime
  set X := fun s => joinedAngle (joinedTime s)
  set Y := fun s => joinedPos (joinedTime s)
  set Z := fun s => joinedHeight (joinedTime s)
  have hYm : Monotone Y := monotone_joinedPos.comp strictMono_joinedTime.monotone
  have hXY : ∀ s, X s + Y s = joinedTime s + 1 / 2 := fun s => joinedAngle_add_joinedPos _
  let x (t s : ℝ) : ℝ := ν * ((1 - t) * X s + t * η s)
  let y (t s : ℝ) : ℝ := (1 - t) * Y s + t * s
  let z (t s : ℝ) : ℝ := (1 - t) * Z s
  have key : ∀ t ∈ Icc (0 : ℝ) 1, IsArc (P '' {q | |q 1| < 1 ∧ |q 2| < 1}) 1
      fun s => annularPoint I P (1 / 2) (x t s) (y t s) (z t s) := by
    intro t ht
    have hends : ∀ s, 3 / 4 ≤ |s| → y t s = s := fun s hs => by
      show (1 - t) * Y s + t * s = s
      rw [show Y s = s from (joined_joinedTime hs).2.1]
      ring
    have hym : Monotone (y t) := fun s s' h => by
      have := hYm h
      show (1 - t) * Y s + t * s ≤ (1 - t) * Y s' + t * s'
      nlinarith [ht.1, ht.2]
    have hy : ContDiff ℝ ∞ (y t) := by fun_prop
    have hz : ∀ s, |z t s| < 1 := fun s => by
      have h1 : Z s ∈ Icc 0 (1 / 32) := joinedHeight_mem _
      show |(1 - t) * Z s| < 1
      rw [abs_of_nonneg (mul_nonneg (by linarith [ht.2]) h1.1)]
      nlinarith [h1.1, h1.2, ht.1, ht.2]
    refine ⟨fun s _ => hP.isBandAt_vertical (by norm_num) (by fun_prop) hy (by fun_prop) ?_, ?_,
      fun s hs => ⟨_, ⟨?_, hz s⟩, rfl⟩, ?_, ?_⟩
    · have hX' := (hX.differentiable (by simp) s).hasDerivAt
      have hY' := (hY.differentiable (by simp) s).hasDerivAt
      have hη' := (hη.differentiable (by simp) s).hasDerivAt
      have h1 : deriv (y t) s = (1 - t) * deriv Y s + t * 1 :=
        ((hY'.const_mul (1 - t)).add ((hasDerivAt_id' s).const_mul t)).deriv
      have h2 : deriv (x t) s = ν * ((1 - t) * deriv X s + t * deriv η s) :=
        (((hX'.const_mul (1 - t)).add (hη'.const_mul t)).const_mul (ν : ℝ)).deriv
      have h3 : deriv X s + deriv Y s = deriv joinedTime s :=
        ((hX'.add hY').congr_of_eventuallyEq (.of_forall fun s => (hXY s).symm)).unique
          ((contDiff_joinedTime.differentiable (by simp) s).hasDerivAt.add_const _)
      have h4 := hYm.deriv_nonneg (x := s)
      have h5 := deriv_joinedTime_pos s
      rcases ht.1.eq_or_lt with rfl | h6
      · by_contra! h
        rw [h1, h2] at h
        rcases hν with rfl | rfl <;> norm_num at h <;> linarith
      · right
        rw [h1]
        nlinarith [ht.2, mul_nonneg (sub_nonneg.2 ht.2) h4]
    · exact (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).continuous.comp
        (hP.contMDiff_verticalPoint (x := x t) (s := y t) (h := z t) (by fun_prop) hy (by fun_prop)
          (1 / 2)).continuous
    · rcases le_or_gt (3 / 4) |s| with h | h
      · exact (congrArg abs (hends s h)).trans_lt (abs_lt.2 hs)
      · have h := abs_lt.1 h
        have h1 := hym h.1.le
        have h2 := hym h.2.le
        rw [hends (-(3 / 4)) (by norm_num [abs_of_pos])] at h1
        rw [hends (3 / 4) (by norm_num [abs_of_pos])] at h2
        show |y t s| < 1
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rintro s hs ⟨q, hq, h⟩
      have h1 : q 1 = y t s := (hP.eq_of_apply_eq h).1
      rw [hends s (by rw [hs]; norm_num)] at h1
      exact hq.1.ne (h1 ▸ hs)
    · intro s _ s' _ h
      obtain ⟨k, hk⟩ := hP.injective !₂[x t s, y t s, z t s] !₂[x t s', y t s', z t s'] h
      have h1 : y t s' = y t s := by
        simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hk
      have h2 : x t s' = x t s + k := by
        simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hk
      rcases ht.1.eq_or_lt with rfl | h6
      · have h3 : Y s' = Y s := by simpa [y] using h1
        have h4 : (ν : ℝ) * X s' = ν * X s + k := by simpa [x] using h2
        have h5 : X s' = X s + (ν * k : ℤ) := by
          rcases hν with rfl | rfl <;> push_cast at h4 ⊢ <;> linarith
        have h6 : ν * k = 0 := by
          have hc : ∀ s, X s ∈ Ioo 0 1 ∨ X s = 0 ∧ Y s < 0 ∨ X s = 1 ∧ 0 < Y s :=
            fun s => joinedAngle_cases _
          have h6 : (-1 : ℝ) < (ν * k : ℤ) ∧ ((ν * k : ℤ) : ℝ) < 1 := by
            rcases hc s with h7 | h7 | h7 <;> rcases hc s' with h8 | h8 | h8 <;>
              exact ⟨by linarith [h7.1, h7.2, h8.1, h8.2], by linarith [h7.1, h7.2, h8.1, h8.2]⟩
          have h7 : -1 < ν * k := by exact_mod_cast h6.1
          have h8 : ν * k < 1 := by exact_mod_cast h6.2
          omega
        rw [h6, Int.cast_zero, add_zero] at h5
        refine strictMono_joinedTime.injective ?_
        linarith [hXY s, hXY s']
      · have h3 : StrictMono (y t) := fun r r' h => by
          have := hYm h.le
          show (1 - t) * Y r + t * r < (1 - t) * Y r' + t * r'
          nlinarith [ht.2]
        exact h3.injective h1.symm
  have hfam : IsArcFamily (P '' {q | |q 1| < 1 ∧ |q 2| < 1}) 1 fun p : ℝ × ℝ =>
      annularPoint I P (1 / 2) (x (Real.smoothTransition p.1) p.2)
        (y (Real.smoothTransition p.1) p.2) (z (Real.smoothTransition p.1) p.2) := by
    refine ⟨hP.contMDiff_verticalPoint (by fun_prop) (by fun_prop) (by fun_prop) _, fun τ => key _
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩, fun τ s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := joined_joinedTime (s := s) (by linarith)
    have h4 : η s = if 0 ≤ s then 1 else 0 := by
      rcases le_abs'.1 hs with h | h
      · rw [h₀ s (by linarith), if_neg (by linarith)]
      · rw [h₁ s (by linarith), if_pos (by linarith)]
    simp only [x, y, z, show X s = _ from h1, show Y s = _ from h2, show Z s = _ from h3, h4]
    congr 1 <;> ring
  refine hfam.isIsotopic ⟨hC, ?_⟩ ⟨hC, ?_⟩
  · rw [hL, ← image_joinedTime, image_image]
    simp only [Real.smoothTransition.zero]
    refine congrArg (C ∪ ·) (image_congr fun s _ => ?_)
    simp [joinedPoint, x, y, z, X, Y, Z]
  · rw [hL']
    simp only [Real.smoothTransition.one]
    refine congrArg (C ∪ ·) (image_congr fun s _ => ?_)
    simp [annularPoint, x, y, z]

end IsAnnularChart

end Canon.Skein

end
