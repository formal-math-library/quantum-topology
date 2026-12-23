/-
The chord family between the bent and the flipped standard curves of a grid diagram.
-/
import Canon.Lemmas.Grid.CylinderCurve
import Canon.Lemmas.Grid.FlipArc
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Flipping the leftward rows of a grid link on a cylinder

The standard link of a planar grid diagram, bent onto a cylinder about the third coordinate axis
(`Grid.Diagram.cylCurve`), runs clockwise around the axis along the rows whose `X` is on the left
of their `O`.  This file moves each of these rows through the axis to the other side, where it
runs counterclockwise around the back of the cylinder: the two arcs have the same end points,
and the points of the two arcs at the same time are joined by a chord.  The chords sweep out an
isotopy (`Grid.Diagram.isotopic_bent_flipped`); its curves are the members of the chord family
`Grid.Diagram.flipFamily`, and the plane facts about one row are in `Grid.FlipArc`.

## Main results

* `Grid.Diagram.flipFamily_injective`: the curves of the chord family are embedded and disjoint.
* `Grid.Diagram.deriv_flipFamily_ne_zero`: their velocity vanishes nowhere.
* `Grid.Diagram.isotopic_bent_flipped`: the bent link is isotopic to the flipped link.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The chord family between the bent standard curve on the cylinder and the flipped one: the
point at the weight `a` of the segment between the points of the two curves at the time `s`. -/
noncomputable def flipFamily (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (a s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - a) • G.cylCurve r₀ i (fun s => κ * G.gridCurve i s 0) s +
    a • G.cylCurve r₀ i (G.flipAngle κ i W) s

/-- The first coordinate of a point of the chord family. -/
theorem flipFamily_apply_zero (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (a s : ℝ) :
    G.flipFamily r₀ κ i W a s 0 = (r₀ + G.gridCurve i s 2) *
      FlipArc.mixCos a (κ * G.gridCurve i s 0) (2 * π *
        Real.stair (fun q => (W q : ℝ)) (s / (π / Function.minimalPeriod G.next i))) := by
  simp only [flipFamily, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cylCurve_apply_zero,
    flipAngle, FlipArc.mixCos]
  ring

/-- The second coordinate of a point of the chord family. -/
theorem flipFamily_apply_one (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (a s : ℝ) :
    G.flipFamily r₀ κ i W a s 1 = (r₀ + G.gridCurve i s 2) *
      FlipArc.mixSin a (κ * G.gridCurve i s 0) (2 * π *
        Real.stair (fun q => (W q : ℝ)) (s / (π / Function.minimalPeriod G.next i))) := by
  simp only [flipFamily, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cylCurve_apply_one,
    flipAngle, FlipArc.mixSin]
  ring

/-- The third coordinate of a point of the chord family is the row coordinate of the standard
curve. -/
theorem flipFamily_apply_two (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (a s : ℝ) :
    G.flipFamily r₀ κ i W a s 2 = G.gridCurve i s 1 := by
  simp only [flipFamily, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cylCurve_apply_two]
  ring

/-- The chord family is smooth in the weight and the time together. -/
theorem contDiff_flipFamily (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) (W : ℤ → ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => G.flipFamily r₀ κ i W p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ (G.cylCurve r₀ i fun s => κ * G.gridCurve i s 0) :=
    contDiff_cylCurve G r₀ i (contDiff_const.mul (contDiff_gridCurve_apply G i 0))
  have h1 := contDiff_cylCurve G r₀ i (contDiff_flipAngle G κ i W)
  exact ((contDiff_const.sub contDiff_fst).smul (h0.comp contDiff_snd)).add
    (contDiff_fst.smul (h1.comp contDiff_snd))

/-- The curves of the chord family are closed. -/
theorem periodic_flipFamily (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (a : ℝ) : Function.Periodic (G.flipFamily r₀ κ i W a) (2 * π) := by
  intro s
  simp only [flipFamily]
  rw [periodic_cylCurve_flipAngle G r₀ κ i hW s, periodic_cylCurve_bent G r₀ κ i s]

/-- Away from the interiors of the rows run to the left the angle of the flipped curve is the
angle of the bent curve up to full turns. -/
theorem flipAngle_eq_of_not_leftward (G : Diagram n) (κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {s : ℝ} (hs : ¬∃ q : ℤ, s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) ∧
        (G.next ^ (q + 1)) i < (G.next ^ q) i) :
    ∃ m : ℤ, G.flipAngle κ i W s = κ * G.gridCurve i s 0 + m * (2 * π) := by
  have he := partLength_pos G i
  obtain ⟨q, h | h | h | h⟩ := exists_part he s
  · refine ⟨W q, ?_⟩
    rw [flipAngle, stair_of_mem_vertical G i _ q ⟨h.ge, by rw [h]; nlinarith⟩]
    ring
  · refine ⟨W q, ?_⟩
    rw [flipAngle, stair_of_mem_vertical G i _ q (Set.Ioo_subset_Icc_self h)]
    ring
  · refine ⟨W q, ?_⟩
    rw [flipAngle, stair_of_mem_vertical G i _ q ⟨by rw [h]; nlinarith, h.le⟩]
    ring
  · refine ⟨W q, ?_⟩
    have hq : ¬(G.next ^ (q + 1)) i < (G.next ^ q) i := fun hlt => hs ⟨q, h, hlt⟩
    rw [flipAngle, stair_of_mem_horizontal G i _ q (Set.Ioo_subset_Icc_self h), hW q, if_neg hq]
    push_cast
    ring

/-- Away from the interiors of the rows run to the left the chord family stays on the bent
curve. -/
theorem flipFamily_of_not_leftward (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (a : ℝ) {s : ℝ}
    (hs : ¬∃ q : ℤ, s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) ∧
        (G.next ^ (q + 1)) i < (G.next ^ q) i) :
    G.flipFamily r₀ κ i W a s = G.cylCurve r₀ i (fun s => κ * G.gridCurve i s 0) s := by
  obtain ⟨m, hm⟩ := flipAngle_eq_of_not_leftward G κ i hW hs
  have h1 : G.cylCurve r₀ i (G.flipAngle κ i W) s =
      G.cylCurve r₀ i (fun s => κ * G.gridCurve i s 0) s := by
    simp only [cylCurve]
    rw [hm, Braid.ClosedBraid.cyl_add_int_mul_two_pi]
  rw [flipFamily, h1, ← add_smul, sub_add_cancel, one_smul]

/-- The first coordinate of the chord family along a row run to the left, in terms of the time
`x` spent on the row. -/
theorem flipFamily_apply_zero_of_leftward (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (a : ℝ) (q : ℤ) (hlt : (G.next ^ (q + 1)) i < (G.next ^ q) i) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    G.flipFamily r₀ κ i W a s 0 =
      (r₀ - sin (π * (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)))) *
        FlipArc.mixCos a (κ * (1 / 2 + (((G.next ^ q) i : ℕ) : ℝ)) -
          κ * ((((G.next ^ q) i : ℕ) : ℝ) - ((G.next ^ (q + 1)) i : ℕ)) *
            smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)))
          (2 * π * smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1))) := by
  rw [flipFamily_apply_zero, gridCurve_apply_two_of_horizontal G i q s,
    gridCurve_apply_zero_of_mem_horizontal G i q hs, stair_of_mem_horizontal G i _ q hs, hW q,
    if_pos hlt]
  set x := s / (π / (Function.minimalPeriod G.next i : ℝ)) - (2 * q + 1) with hx
  rw [show (2 * π * ((W q : ℝ) + (((W q + 1 : ℤ) : ℝ) - W q) * smoothTransition x)) =
    2 * π * ((W q : ℝ) + smoothTransition x) by push_cast; ring, FlipArc.mixCos_add_int]
  congr 2
  ring

/-- The second coordinate of the chord family along a row run to the left, in terms of the time
`x` spent on the row. -/
theorem flipFamily_apply_one_of_leftward (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (a : ℝ) (q : ℤ) (hlt : (G.next ^ (q + 1)) i < (G.next ^ q) i) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    G.flipFamily r₀ κ i W a s 1 =
      (r₀ - sin (π * (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)))) *
        FlipArc.mixSin a (κ * (1 / 2 + (((G.next ^ q) i : ℕ) : ℝ)) -
          κ * ((((G.next ^ q) i : ℕ) : ℝ) - ((G.next ^ (q + 1)) i : ℕ)) *
            smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)))
          (2 * π * smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1))) := by
  rw [flipFamily_apply_one, gridCurve_apply_two_of_horizontal G i q s,
    gridCurve_apply_zero_of_mem_horizontal G i q hs, stair_of_mem_horizontal G i _ q hs, hW q,
    if_pos hlt]
  set x := s / (π / (Function.minimalPeriod G.next i : ℝ)) - (2 * q + 1) with hx
  rw [show (2 * π * ((W q : ℝ) + (((W q + 1 : ℤ) : ℝ) - W q) * smoothTransition x)) =
    2 * π * ((W q : ℝ) + smoothTransition x) by push_cast; ring, FlipArc.mixSin_add_int]
  congr 2
  ring

/-- The square of the distance from the axis of a point of a curve on the cylinder. -/
theorem cylCurve_sq_add_sq (G : Diagram n) (r₀ : ℝ) (i : Fin n) (Θ : ℝ → ℝ) (s : ℝ) :
    G.cylCurve r₀ i Θ s 0 ^ 2 + G.cylCurve r₀ i Θ s 1 ^ 2 = (r₀ + G.gridCurve i s 2) ^ 2 := by
  rw [cylCurve_apply_zero, cylCurve_apply_one]
  have := cos_sq_add_sin_sq (Θ s)
  linear_combination (r₀ + G.gridCurve i s 2) ^ 2 * this

/-- Under the plane of the diagram the chord family stays strictly inside the cylinder. -/
theorem flipFamily_sq_add_sq_lt (G : Diagram n) {r₀ : ℝ} (hr₀ : 1 < r₀) (κ : ℝ) (i : Fin n)
    (W : ℤ → ℤ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {s : ℝ} (hs : G.gridCurve i s 2 < 0) :
    G.flipFamily r₀ κ i W a s 0 ^ 2 + G.flipFamily r₀ κ i W a s 1 ^ 2 < r₀ ^ 2 := by
  have hρ := radius_pos G hr₀ i s
  rw [flipFamily_apply_zero, flipFamily_apply_one]
  set ρ := r₀ + G.gridCurve i s 2 with hρdef
  set φ := 2 * π * Real.stair (fun q => (W q : ℝ)) (s / (π / Function.minimalPeriod G.next i))
  have h1 := FlipArc.mixCos_sq_add_mixSin_sq a (κ * G.gridCurve i s 0) φ
  have h2 : cos φ ≤ 1 := cos_le_one _
  have h3 : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have h4 : FlipArc.mixCos a (κ * G.gridCurve i s 0) φ ^ 2 +
      FlipArc.mixSin a (κ * G.gridCurve i s 0) φ ^ 2 ≤ 1 := by
    rw [h1]
    nlinarith
  have h5 : ρ ^ 2 < r₀ ^ 2 := by nlinarith
  calc (ρ * FlipArc.mixCos a (κ * G.gridCurve i s 0) φ) ^ 2 +
        (ρ * FlipArc.mixSin a (κ * G.gridCurve i s 0) φ) ^ 2
      = ρ ^ 2 * (FlipArc.mixCos a (κ * G.gridCurve i s 0) φ ^ 2 +
          FlipArc.mixSin a (κ * G.gridCurve i s 0) φ ^ 2) := by ring
    _ ≤ ρ ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)
    _ < r₀ ^ 2 := by linarith

variable {l : ℕ} {start : Fin l → Fin n}

/-- A point of the chord family in the interior of a row run to the left is not a point of a
bent curve outside the interiors of the rows run to the left. -/
theorem flipFamily_ne_cylCurve (G : Diagram n) (hstart : Function.Injective (G.comp ∘ start))
    {κ r₀ : ℝ} (hr₀ : 1 < r₀) (W : ℤ → ℤ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {k k' : Fin l}
    {s s' : ℝ} {q : ℤ}
    (hq : s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k)))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next (start k))))
    (hlt : (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k))
    (hs' : ¬∃ q' : ℤ, s' ∈ Set.Ioo ((2 * q' + 1) * (π / Function.minimalPeriod G.next (start k')))
      ((2 * q' + 2) * (π / Function.minimalPeriod G.next (start k'))) ∧
        (G.next ^ (q' + 1)) (start k') < (G.next ^ q') (start k')) :
    G.flipFamily r₀ κ (start k) W a s ≠
      G.cylCurve r₀ (start k') (fun s => κ * G.gridCurve (start k') s 0) s' := by
  intro h
  have hneg := gridCurve_apply_two_neg G (start k) q hq
  have h1 := flipFamily_sq_add_sq_lt G hr₀ κ (start k) W ha0 ha1 hneg
  rw [h, cylCurve_sq_add_sq] at h1
  have hρ := radius_pos G hr₀ (start k') s'
  have hneg' : G.gridCurve (start k') s' 2 < 0 := by nlinarith
  obtain ⟨q', hq'⟩ := (isNearGridCurve_gridCurve G (start k')).exists_of_neg hneg'
  have h2 : G.flipFamily r₀ κ (start k) W a s 2 =
      G.cylCurve r₀ (start k') (fun s => κ * G.gridCurve (start k') s 0) s' 2 := by rw [h]
  rw [flipFamily_apply_two, cylCurve_apply_two,
    gridCurve_apply_one G (start k) q (Set.Ioo_subset_Icc_self hq),
    gridCurve_apply_one G (start k') q' (Set.Ioo_subset_Icc_self hq')] at h2
  have h3 : ((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) = (G.O ((G.next ^ q') (start k')) : ℕ) :=
    add_right_cancel h2
  have hcol : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
    apply G.O.injective
    apply Fin.ext
    exact_mod_cast h3
  obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart hcol
  have hcol' : (G.next ^ (q + 1)) (start k) = (G.next ^ (q' + 1)) (start k) :=
    (zpow_apply_eq_iff G.next (start k) (q + 1) (q' + 1)).2 ⟨j, by linarith⟩
  exact hs' ⟨q', hq', by rw [← hcol, ← hcol']; exact hlt⟩

/-- **The curves of the chord family are embedded and disjoint**, if the bent curves are. -/
theorem flipFamily_injective (G : Diagram n) (hstart : Function.Injective (G.comp ∘ start))
    {κ r₀ : ℝ} (hκ : 0 < κ) (hκn : κ * n < 2 * π) (hr₀ : 1 < r₀) {W : Fin l → ℤ → ℤ}
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    (hinj : ∀ k k' s s', G.cylCurve r₀ (start k) (fun s => κ * G.gridCurve (start k) s 0) s =
      G.cylCurve r₀ (start k') (fun s => κ * G.gridCurve (start k') s 0) s' →
        k = k' ∧ ∃ m : ℤ, s - s' = m * (2 * π))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {k k' : Fin l} {s s' : ℝ}
    (h : G.flipFamily r₀ κ (start k) (W k) a s = G.flipFamily r₀ κ (start k') (W k') a s') :
    k = k' ∧ ∃ m : ℤ, s - s' = m * (2 * π) := by
  by_cases hs : ∃ q : ℤ, s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k)))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next (start k))) ∧
        (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k)
  · by_cases hs' : ∃ q' : ℤ,
        s' ∈ Set.Ioo ((2 * q' + 1) * (π / Function.minimalPeriod G.next (start k')))
          ((2 * q' + 2) * (π / Function.minimalPeriod G.next (start k'))) ∧
            (G.next ^ (q' + 1)) (start k') < (G.next ^ q') (start k')
    · obtain ⟨q, hq, hlt⟩ := hs
      obtain ⟨q', hq', hlt'⟩ := hs'
      have h2 : G.flipFamily r₀ κ (start k) (W k) a s 2 =
          G.flipFamily r₀ κ (start k') (W k') a s' 2 := by rw [h]
      rw [flipFamily_apply_two, flipFamily_apply_two,
        gridCurve_apply_one G (start k) q (Set.Ioo_subset_Icc_self hq),
        gridCurve_apply_one G (start k') q' (Set.Ioo_subset_Icc_self hq')] at h2
      have h3 : ((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) =
          (G.O ((G.next ^ q') (start k')) : ℕ) := add_right_cancel h2
      have hcol : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
        apply G.O.injective
        apply Fin.ext
        exact_mod_cast h3
      obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart hcol
      refine ⟨rfl, j, ?_⟩
      have h8 := two_mul_sub_mul_partLength G (start k) hj
      set e := π / (Function.minimalPeriod G.next (start k) : ℝ) with hedef
      have he : 0 < e := partLength_pos G (start k)
      have h5 : G.flipFamily r₀ κ (start k) (W k) a (s' + j * (2 * π)) =
          G.flipFamily r₀ κ (start k) (W k) a s' :=
        (periodic_flipFamily G r₀ κ (start k) (hW k) a).int_mul j s'
      have h7 : s' + j * (2 * π) ∈ Set.Ioo ((2 * q + 1) * e) ((2 * q + 2) * e) := by
        rw [← h8]
        constructor
        · have := hq'.1; linarith
        · have := hq'.2; linarith
      have hc : G.flipFamily r₀ κ (start k) (W k) a s 0 =
          G.flipFamily r₀ κ (start k) (W k) a (s' + j * (2 * π)) 0 := by rw [h5, h]
      have hsn : G.flipFamily r₀ κ (start k) (W k) a s 1 =
          G.flipFamily r₀ κ (start k) (W k) a (s' + j * (2 * π)) 1 := by rw [h5, h]
      rw [flipFamily_apply_zero_of_leftward G r₀ κ (start k) (hW k) a q hlt
          (Set.Ioo_subset_Icc_self hq),
        flipFamily_apply_zero_of_leftward G r₀ κ (start k) (hW k) a q hlt
          (Set.Ioo_subset_Icc_self h7)] at hc
      rw [flipFamily_apply_one_of_leftward G r₀ κ (start k) (hW k) a q hlt
          (Set.Ioo_subset_Icc_self hq),
        flipFamily_apply_one_of_leftward G r₀ κ (start k) (hW k) a q hlt
          (Set.Ioo_subset_Icc_self h7)] at hsn
      have hx := horizontalTime_mem G (start k) q (Set.Ioo_subset_Icc_self hq)
      have hy := horizontalTime_mem G (start k) q (Set.Ioo_subset_Icc_self h7)
      have hcols : (((G.next ^ (q + 1)) (start k) : ℕ) : ℝ) < ((G.next ^ q) (start k) : ℕ) := by
        exact_mod_cast hlt
      have hcoln : (((G.next ^ q) (start k) : ℕ) : ℝ) < n := by
        exact_mod_cast ((G.next ^ q) (start k)).isLt
      have hδ0 : 0 <
          κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) - ((G.next ^ (q + 1)) (start k) : ℕ)) :=
        mul_pos hκ (by linarith)
      have hδ : κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) - ((G.next ^ (q + 1)) (start k) : ℕ)) <
          2 * π := by
        have h9 : (0 : ℝ) ≤ ((G.next ^ (q + 1)) (start k) : ℕ) := Nat.cast_nonneg _
        nlinarith [mul_pos hκ (sub_pos.2 hcoln), mul_nonneg hκ.le h9]
      have hxy := FlipArc.eq_of_eq ha0 ha1 hr₀ hδ0 hδ hx.1 hx.2 hy.1 hy.2 hc hsn
      rw [← hedef] at hxy
      have h10 : s / e = (s' + j * (2 * π)) / e := by linarith
      have h11 : s = s' + j * (2 * π) := by
        have := congrArg (· * e) h10
        simpa [div_mul_cancel₀ _ he.ne'] using this
      linarith
    · obtain ⟨q, hq, hlt⟩ := hs
      rw [flipFamily_of_not_leftward G r₀ κ (start k') (hW k') a hs'] at h
      exact absurd h (flipFamily_ne_cylCurve G hstart hr₀ (W k) ha0 ha1 hq hlt hs')
  · by_cases hs' : ∃ q' : ℤ,
        s' ∈ Set.Ioo ((2 * q' + 1) * (π / Function.minimalPeriod G.next (start k')))
          ((2 * q' + 2) * (π / Function.minimalPeriod G.next (start k'))) ∧
            (G.next ^ (q' + 1)) (start k') < (G.next ^ q') (start k')
    · obtain ⟨q', hq', hlt'⟩ := hs'
      rw [flipFamily_of_not_leftward G r₀ κ (start k) (hW k) a hs] at h
      exact absurd h.symm (flipFamily_ne_cylCurve G hstart hr₀ (W k') ha0 ha1 hq' hlt' hs)
    · rw [flipFamily_of_not_leftward G r₀ κ (start k) (hW k) a hs,
        flipFamily_of_not_leftward G r₀ κ (start k') (hW k') a hs'] at h
      exact hinj k k' s s' h

/-- **The velocity of the curves of the chord family vanishes nowhere.** -/
theorem deriv_flipFamily_ne_zero (G : Diagram n) {κ r₀ : ℝ} (hκ : 0 < κ) (hκn : κ * n < 2 * π)
    (hr₀ : 1 < r₀) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : ℝ) : deriv (G.flipFamily r₀ κ i W a) s ≠ 0 := by
  intro h0
  have he := partLength_pos G i
  have hp : (0 : ℝ) < Function.minimalPeriod G.next i :=
    Nat.cast_pos.2 (minimalPeriod_pos G.next i)
  have hΓ : ContDiff ℝ ∞ (G.flipFamily r₀ κ i W a) :=
    (contDiff_flipFamily G r₀ κ i W).comp (contDiff_const.prodMk contDiff_id)
  have hd : DifferentiableAt ℝ (G.flipFamily r₀ κ i W a) s := hΓ.differentiable (by simp) s
  have hcoord : ∀ j : Fin 3, deriv (fun t => G.flipFamily r₀ κ i W a t j) s = 0 := by
    intro j
    rw [← deriv_euclidean_apply hd j, h0]
    rfl
  have hρ := radius_pos G hr₀ i s
  have hρd : HasDerivAt (fun t => r₀ + G.gridCurve i t 2)
      (Function.minimalPeriod G.next i * cos (Function.minimalPeriod G.next i * s)) s :=
    (hasDerivAt_gridCurve_two G i s).const_add r₀
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 2 * π * Real.stair (fun q => (W q : ℝ))
    (s / (π / Function.minimalPeriod G.next i)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Function.minimalPeriod G.next i *
    cos (Function.minimalPeriod G.next i * s) := ⟨_, rfl⟩
  have key : ∀ t₀ φ' : ℝ, HasDerivAt (fun t => κ * G.gridCurve i t 0) t₀ s →
      HasDerivAt (fun t => 2 * π * Real.stair (fun q => (W q : ℝ))
        (t / (π / Function.minimalPeriod G.next i))) φ' s →
      ((sin φ = 0 ∧ cos φ = 1 ∧ (r ≠ 0 ∨ (t₀ = t₀ + φ' ∧ t₀ ≠ 0))) ∨
        (t₀ < 0 ∧ 0 < t₀ + φ' ∧ (r * sin φ < 0 ∨ (r = 0 ∧ sin φ = 0 ∧ cos φ = -1)))) →
      False := by
    intro t₀ φ' hθ hΦ hcond
    have hc := hρd.mul (FlipArc.hasDerivAt_mixCos a hθ hΦ)
    have hsn := hρd.mul (FlipArc.hasDerivAt_mixSin a hθ hΦ)
    have e0 : (fun t => G.flipFamily r₀ κ i W a t 0) = fun t => (r₀ + G.gridCurve i t 2) *
        FlipArc.mixCos a (κ * G.gridCurve i t 0) (2 * π * Real.stair (fun q => (W q : ℝ))
          (t / (π / Function.minimalPeriod G.next i))) :=
      funext fun t => flipFamily_apply_zero G r₀ κ i W a t
    have e1 : (fun t => G.flipFamily r₀ κ i W a t 1) = fun t => (r₀ + G.gridCurve i t 2) *
        FlipArc.mixSin a (κ * G.gridCurve i t 0) (2 * π * Real.stair (fun q => (W q : ℝ))
          (t / (π / Function.minimalPeriod G.next i))) :=
      funext fun t => flipFamily_apply_one G r₀ κ i W a t
    have h0' := hcoord 0
    have h1' := hcoord 1
    rw [e0] at h0'
    rw [e1] at h1'
    have h0'' := hc.deriv.symm.trans h0'
    have h1'' := hsn.deriv.symm.trans h1'
    rw [← hφ, ← hr] at h0'' h1''
    exact FlipArc.velocity_ne_zero' ha0 ha1 hρ hcond h0'' h1''
  have hξ : DifferentiableAt ℝ (fun t => G.gridCurve i t 0) s :=
    (contDiff_gridCurve_apply G i 0).differentiable (by simp) s
  have hst : DifferentiableAt ℝ (fun t => Real.stair (fun q => (W q : ℝ))
      (t / (π / Function.minimalPeriod G.next i))) s :=
    ((Real.contDiff_stair _).comp (contDiff_id.div_const _)).differentiable (by simp) s
  have hint : ∀ m : ℤ, sin (2 * π * (m : ℝ)) = 0 ∧ cos (2 * π * (m : ℝ)) = 1 := by
    intro m
    rw [show 2 * π * (m : ℝ) = 0 + m * (2 * π) by ring, sin_add_int_mul_two_pi,
      cos_add_int_mul_two_pi, sin_zero, cos_zero]
    exact ⟨rfl, rfl⟩
  have hcorner : ∀ m : ℤ, s = m * (π / Function.minimalPeriod G.next i) → r ≠ 0 := by
    intro m hm
    have := deriv_gridCurve_two_ne_zero G i m
    rw [← hm, (hasDerivAt_gridCurve_two G i s).deriv, ← hr] at this
    exact this
  obtain ⟨q, hq | hq | hq | hq⟩ := exists_part he s
  · -- a corner at an `X`
    have h1 : φ = 2 * π * (W q : ℝ) := by
      rw [hφ, stair_of_mem_vertical G i _ q ⟨hq.ge, by rw [hq]; nlinarith⟩]
    refine key _ _ (hξ.hasDerivAt.const_mul κ) (hst.hasDerivAt.const_mul (2 * π))
      (Or.inl ⟨h1 ▸ (hint (W q)).1, h1 ▸ (hint (W q)).2, Or.inl (hcorner (2 * q) ?_)⟩)
    rw [hq]
    push_cast
    ring
  · -- the interior of a vertical segment
    have h2 := hcoord 2
    have e2 : (fun t => G.flipFamily r₀ κ i W a t 2) = fun t => G.gridCurve i t 1 :=
      funext fun t => flipFamily_apply_two G r₀ κ i W a t
    have h3 := gridCurve_deriv_one_pos G i q hq
    rw [e2] at h2
    rw [h2, mul_zero] at h3
    exact lt_irrefl _ h3
  · -- a corner at an `O`
    have h1 : φ = 2 * π * (W q : ℝ) := by
      rw [hφ, stair_of_mem_vertical G i _ q ⟨by rw [hq]; nlinarith, hq.le⟩]
    refine key _ _ (hξ.hasDerivAt.const_mul κ) (hst.hasDerivAt.const_mul (2 * π))
      (Or.inl ⟨h1 ▸ (hint (W q)).1, h1 ▸ (hint (W q)).2, Or.inl (hcorner (2 * q + 1) ?_)⟩)
    rw [hq]
    push_cast
    ring
  · -- the interior of a horizontal segment
    have hN := ((isNearGridCurve_gridCurve G i q).2.2.2 s hq).2.1
    have hx := horizontalTime_mem_Ioo G i q hq
    have hT := Real.deriv_smoothTransition_pos hx.1 hx.2
    have hθd := (hasDerivAt_gridCurve_zero G i q hq).const_mul κ
    have hΦd := (hasDerivAt_stair_of_mem_horizontal G i (fun q => (W q : ℝ)) q hq).const_mul
      (2 * π)
    rw [(hasDerivAt_gridCurve_zero G i q hq).deriv] at hN
    by_cases hlt : (G.next ^ (q + 1)) i < (G.next ^ q) i
    · -- run to the left: the flipped arc
      have hWq : ((W (q + 1) : ℤ) : ℝ) - W q = 1 := by
        rw [hW q, if_pos hlt]
        push_cast
        ring
      rw [hWq] at hΦd
      have hcols : (((G.next ^ (q + 1)) i : ℕ) : ℝ) < ((G.next ^ q) i : ℕ) := by
        exact_mod_cast hlt
      have hcoln : (((G.next ^ q) i : ℕ) : ℝ) < n := by
        exact_mod_cast ((G.next ^ q) i).isLt
      have h9 : (0 : ℝ) ≤ ((G.next ^ (q + 1)) i : ℕ) := Nat.cast_nonneg _
      have hδ : κ * ((((G.next ^ q) i : ℕ) : ℝ) - ((G.next ^ (q + 1)) i : ℕ)) < 2 * π := by
        nlinarith [mul_pos hκ (sub_pos.2 hcoln), mul_nonneg hκ.le h9]
      have hTe : 0 < deriv smoothTransition (s / (π / Function.minimalPeriod G.next i) -
          (2 * q + 1)) * (1 / (π / Function.minimalPeriod G.next i)) :=
        mul_pos hT (one_div_pos.2 he)
      have h1 : φ = 2 * π * smoothTransition (s / (π / Function.minimalPeriod G.next i) -
          (2 * q + 1)) + (W q : ℝ) * (2 * π) := by
        rw [hφ, stair_of_mem_horizontal G i _ q (Set.Ioo_subset_Icc_self hq), hWq]
        ring
      have hsin : sin φ = sin (2 * π * smoothTransition
          (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1))) := by
        rw [h1, sin_add_int_mul_two_pi]
      have hcos : cos φ = cos (2 * π * smoothTransition
          (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1))) := by
        rw [h1, cos_add_int_mul_two_pi]
      have hr' : r = -(Function.minimalPeriod G.next i *
          cos (π * (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)))) := by
        rw [hr, cos_minimalPeriod_mul_of_horizontal G i q s]
        ring
      obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = s / (π / Function.minimalPeriod G.next i) -
        (2 * q + 1) := ⟨_, rfl⟩
      rw [← hxdef] at hx hT hTe hsin hcos hr' hθd hΦd
      refine key _ _ hθd hΦd (Or.inr ⟨?_, ?_, ?_⟩)
      · have h2 : κ * ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) < 0 :=
          mul_neg_of_pos_of_neg hκ (by linarith)
        have h3 := mul_neg_of_neg_of_pos h2 hTe
        calc _ = κ * ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
              (deriv smoothTransition x * (1 / (π / Function.minimalPeriod G.next i))) := by
              ring
          _ < 0 := h3
      · have h2 : 0 < 2 * π -
            κ * ((((G.next ^ q) i : ℕ) : ℝ) - ((G.next ^ (q + 1)) i : ℕ)) := by linarith
        have h3 := mul_pos h2 hTe
        calc (0 : ℝ) < (2 * π - κ * ((((G.next ^ q) i : ℕ) : ℝ) - ((G.next ^ (q + 1)) i : ℕ))) *
              (deriv smoothTransition x * (1 / (π / Function.minimalPeriod G.next i))) := h3
          _ = _ := by ring
      · rcases lt_trichotomy x (1 / 2) with hx2 | hx2 | hx2
        · left
          have hT1 := Real.smoothTransition_lt_half hx2
          have hT0 := smoothTransition.pos_of_pos hx.1
          have h2π : (0 : ℝ) < 2 * π := by positivity
          have h5 : 0 < sin (2 * π * smoothTransition x) :=
            sin_pos_of_pos_of_lt_pi (mul_pos h2π hT0)
              (by have := mul_lt_mul_of_pos_left hT1 h2π; linarith)
          have h6 : 0 < cos (π * x) :=
            cos_pos_of_mem_Ioo ⟨by have := mul_pos pi_pos hx.1; linarith,
              by have := mul_lt_mul_of_pos_left hx2 pi_pos; linarith⟩
          rw [hsin, hr']
          exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos hp h6)) h5
        · right
          rw [hsin, hcos, hr', hx2, Real.smoothTransition_half]
          rw [show 2 * π * (1 / 2) = π by ring, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two,
            sin_pi, cos_pi]
          simp
        · left
          have hT1 := Real.half_lt_smoothTransition hx2
          have hT0 := smoothTransition.lt_one_of_lt_one hx.2
          have h2π : (0 : ℝ) < 2 * π := by positivity
          have h5 : sin (2 * π * smoothTransition x) < 0 := by
            have h7 : 0 < sin (2 * π * smoothTransition x - π) :=
              sin_pos_of_pos_of_lt_pi
                (by have := mul_lt_mul_of_pos_left hT1 h2π; linarith)
                (by have := mul_lt_mul_of_pos_left hT0 h2π; linarith)
            rw [sin_sub_pi] at h7
            linarith
          have h6 : cos (π * x) < 0 :=
            cos_neg_of_pi_div_two_lt_of_lt
              (by have := mul_lt_mul_of_pos_left hx2 pi_pos; linarith)
              (by have := mul_lt_mul_of_pos_left hx.2 pi_pos; linarith)
          rw [hsin, hr']
          exact mul_neg_of_pos_of_neg (neg_pos.2 (mul_neg_of_pos_of_neg hp h6)) h5
    · -- not run to the left: the bent arc
      have hWq : ((W (q + 1) : ℤ) : ℝ) - W q = 0 := by
        rw [hW q, if_neg hlt]
        push_cast
        ring
      rw [hWq] at hΦd
      have h1 : φ = 2 * π * (W q : ℝ) := by
        rw [hφ, stair_of_mem_horizontal G i _ q (Set.Ioo_subset_Icc_self hq), hWq]
        ring
      refine key _ _ hθd hΦd (Or.inl ⟨h1 ▸ (hint (W q)).1, h1 ▸ (hint (W q)).2, Or.inr ⟨?_, ?_⟩⟩)
      · ring
      · intro h4
        rw [mul_eq_zero] at h4
        rcases h4 with h4 | h4
        · exact hκ.ne' h4
        · rw [h4, mul_zero] at hN
          exact lt_irrefl _ hN

/-- **Flipping.**  On the cylinder the bent standard link is isotopic to the link in which the
rows whose `X` is on the left of their `O` run around the back.  `W k` counts the turns: it
grows by one at every such row. -/
theorem isotopic_bent_flipped (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Bijective (G.comp ∘ start)) {κ r₀ : ℝ} (hκ : 0 < κ) (hκn : κ * n < π)
    (hr₀ : 1 < r₀) (W : Fin l → ℤ → ℤ)
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
    (hL₀ : ∀ k s, L₀ k s = G.cylCurve r₀ (start k) (fun s => κ * G.gridCurve (start k) s 0) s) :
    ∃ F : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ k s, F k s = G.cylCurve r₀ (start k) (G.flipAngle κ (start k) (W k)) s) ∧
        L₀.IsotopicB F := by
  have hκn' : κ * n < 2 * π := by linarith [pi_pos]
  have hinj : ∀ k k' s s',
      G.cylCurve r₀ (start k) (fun s => κ * G.gridCurve (start k) s 0) s =
        G.cylCurve r₀ (start k') (fun s => κ * G.gridCurve (start k') s 0) s' →
      k = k' ∧ ∃ m : ℤ, s - s' = m * (2 * π) := by
    intro k k' s s' h
    rw [← hL₀, ← hL₀] at h
    exact L₀.injective h
  have hΓinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k k' s s',
      G.flipFamily r₀ κ (start k) (W k) u s = G.flipFamily r₀ κ (start k') (W k') u s' →
      k = k' ∧ ∃ m : ℤ, s - s' = m * (2 * π) :=
    fun u hu k k' s s' h => flipFamily_injective G hstart.1 hκ hκn' hr₀ hW hinj hu.1 hu.2 h
  have hΓderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k s,
      deriv (G.flipFamily r₀ κ (start k) (W k) u) s ≠ 0 :=
    fun u hu k s => deriv_flipFamily_ne_zero G hκ hκn' hr₀ (start k) (hW k) hu.1 hu.2 s
  have hΓper : ∀ u k, Function.Periodic (G.flipFamily r₀ κ (start k) (W k) u) (2 * π) :=
    fun u k => periodic_flipFamily G r₀ κ (start k) (hW k) u
  have h1 : ∀ k s, G.flipFamily r₀ κ (start k) (W k) 1 s =
      G.cylCurve r₀ (start k) (G.flipAngle κ (start k) (W k)) s := by
    intro k s
    simp [flipFamily]
  have h0 : ∀ k s, G.flipFamily r₀ κ (start k) (W k) 0 s =
      G.cylCurve r₀ (start k) (fun s => κ * G.gridCurve (start k) s 0) s := by
    intro k s
    simp [flipFamily]
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Knot.Link.ofContDiff (fun k => G.flipFamily r₀ κ (start k) (W k) 1)
    (fun k => (contDiff_flipFamily G r₀ κ (start k) (W k)).comp
      (contDiff_const.prodMk contDiff_id))
    (hΓper 1) (hΓderiv 1 hone) (hΓinj 1 hone), fun k s => h1 k s, ?_⟩
  exact Knot.Link.isotopic_of_curveFamily L₀ _
    (fun u k s => G.flipFamily r₀ κ (start k) (W k) u s)
    (fun k => contDiff_flipFamily G r₀ κ (start k) (W k)) (fun u _ k => hΓper u k) hΓderiv
    hΓinj (fun k s => by rw [h0, hL₀]) (fun k s => rfl)

end Diagram

end Grid
