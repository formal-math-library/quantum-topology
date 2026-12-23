/-
The sides of a tube are contained in the cut cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SideMap

/-!
# The sides of a tube in the cut cylinder

The cut cylinder has three holes.  A tube which joins the first and the last of them contains the
cylinder over the three-manifold with one hole.  Here the covering over the sides of the tube is
mapped to that over the cut cylinder.

## Main definitions

* `FurtherProofs.PropertyP.sideTurn`: the square root of the turn of the frame.

## Main results

* `FurtherProofs.PropertyP.exists_sides`: the sides of the tube are contained in the cut cylinder.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

theorem stepBetween_le_half {a b t : ℝ} (h : a < b) (ht : t ≤ (a + b) / 2) :
    stepBetween a b t ≤ 1 / 2 := by
  rw [← (stepBetween_eq_half_iff h).2 rfl]
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem half_le_stepBetween {a b t : ℝ} (h : a < b) (ht : (a + b) / 2 ≤ t) :
    1 / 2 ≤ stepBetween a b t := by
  rw [← (stepBetween_eq_half_iff h).2 rfl]
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ} {δ : ℝ}

/-- A function from `1`, above the middle of the tube, to `0` below it. -/
def sideWeight (E : N → ℂ) (δ : ℝ) (y : N) : ℝ := 1 -
  stepBetween (δ / 2) (2 * Real.pi - δ / 2) (Real.pi + Complex.arg (-shiftAngle E δ y))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem sideWeight_mem (y : N) : sideWeight E δ y ∈ Icc (0 : ℝ) 1 := by
  have h := stepBetween_mem (a := δ / 2) (b := 2 * Real.pi - δ / 2)
    (t := Real.pi + Complex.arg (-shiftAngle E δ y))
  exact ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩

theorem contMDiffAt_sideWeight (hE : IsCircleMap E) {y : N} (hy : shiftAngle E δ y ≠ 1) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (sideWeight E δ) y := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => Complex.arg (-shiftAngle E δ y)) y :=
    ((Manifold.contDiffAt_arg (neg_mem_slitPlane ((hE.shift δ).norm_eq_one y) hy)).comp
      (shiftAngle E δ y) contDiffAt_id.neg).contMDiffAt.comp y (hE.shift δ).contMDiff.contMDiffAt
  exact contMDiffAt_const.sub (contDiff_stepBetween.contDiffAt.comp_contMDiffAt
    (contMDiffAt_const.add h1))

theorem sideWeight_spec (hE : IsCircleMap E) (hδ : δ ∈ Ioo 0 1) {y : N} {x : ℝ}
    (hx : Complex.arg (shiftAngle E δ y) = x) (hx0 : x ≠ 0) :
    (x ∈ Ioc 0 (3 * (δ / 4) / 2) → sideWeight E δ y = 1) ∧
    (x ∈ Ico (-(3 * (δ / 4) / 2)) 0 → sideWeight E δ y = 0) ∧
    (0 < x → 1 / 2 ≤ sideWeight E δ y) ∧ (x < 0 → sideWeight E δ y ≤ 1 / 2) := by
  have h0 : δ / 2 < 2 * Real.pi - δ / 2 := by linarith [hδ.2, Real.two_le_pi]
  have h1 := Complex.arg_mem_Ioc (shiftAngle E δ y)
  rw [sideWeight, pi_add_arg_neg ((hE.shift δ).norm_eq_one _) (hx ▸ hx0), hx]
  rw [hx] at h1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [if_pos h.1, stepBetween_of_le h0 (by linarith [h.2, hδ.1]), sub_zero]
  · rw [if_neg h.2.not_gt, stepBetween_of_ge h0 (by linarith [h.1, hδ.1]), sub_self]
  · rw [if_pos h]
    linarith [stepBetween_le_half h0 (t := x + 0) (by linarith [h1.2])]
  · rw [if_neg h.not_gt]
    linarith [half_le_stepBetween h0 (t := x + 2 * Real.pi) (by linarith [h1.1])]

theorem eq_exp_of_arg (hE : IsCircleMap E) {y : N} {x : ℝ}
    (hx : Complex.arg (shiftAngle E δ y) = x) :
    shiftAngle E δ y = Complex.exp (x * Complex.I) ∧
      E y = Complex.exp ((x - 2 * δ : ℝ) * Complex.I) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (shiftAngle E δ y)
  rw [(hE.shift δ).norm_eq_one, Complex.ofReal_one, one_mul, hx] at h1
  refine ⟨h1.symm, ?_⟩
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1]
  refine ((div_eq_iff (Complex.exp_ne_zero _)).2 ?_).symm
  push_cast
  rfl

variable {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {J : S × ℝ → N} {r : ℝ} {n : Fin 3 → S → ℝ}
  {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}
  (hE : IsCircleMap E) (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
  (h : IsProductCollar J r n u f v a b) (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
  (hv : ∀ y, v y * v y = -1) {q : N → S}
  (hq : (∀ s, ∀ t ∈ Ioo (-(r - 2 * δ)) (r - 2 * δ), q (shiftCollar J δ (s, t)) = s) ∧
    ∀ x, |Complex.arg (shiftAngle E δ x)| < r - 2 * δ →
      shiftCollar J δ (q x, Complex.arg (shiftAngle E δ x)) = x ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ q x)
  {γ : ℂ → ℂ} (hγ : IsTubePlane (δ / 4) γ)
  {e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p}
  (hev : ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1))
    (fun p => (Circle.exp p.1, p.2)) p)

include hJ hr h hδ hδr hq hγ in
/-- The functions which define the coverings have a quotient with a root. -/
theorem holeFunction_div_mem {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    holeFunction (sideMap E J δ r q γ p).1 (E (sideMap E J δ r q γ p).2) ≠ 0 ∧
    holeFunction (sideMap E J δ r q γ p).1 (E (sideMap E J δ r q γ p).2) /
      holeFunction (p.1 : ℂ).im (E p.2) ∈ Complex.slitPlane := by
  have hw := tubeAngle_mem hE hδ hp
  have h1 := eq_exp_of_arg hE (arg_sideMap hE hJ hr h hδ hδr hq hγ hp)
  have h2 := eq_exp_of_arg hE (tubeAngle_im (E := E) (δ := δ) p).symm
  have h3 : (p.1 : ℂ).im = Real.sin (Complex.arg p.1) := by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]
  rw [sideMap_fst]
  rcases lt_or_ge (3 * (δ / 4) / 2) |(tubeAngle E δ p).im| with h4 | h4
  · have h5 := hγ.outer h4
    have h6 : (γ (tubeAngle E δ p)).im = (tubeAngle E δ p).im := by rw [h5]; simp
    have h7 : (γ (tubeAngle E δ p)).re = (p.1 : ℂ).im := by
      rw [h5, h3, tubeAngle_re]
      simp [Complex.sin_ofReal_re]
    rw [h1.2, h6, ← h2.2, h7]
    exact ⟨hp.1.2, by rw [div_self hp.1.2]; exact Complex.one_mem_slitPlane⟩
  · have h5 := abs_lt.1 (hγ.abs_im_lt hw (by linarith [hδ.1]))
    have h6 := abs_lt.1 (hγ.abs_re_lt hw)
    have h7 := abs_le.1 h4
    have h8 : 0 < (holeFunction (γ (tubeAngle E δ p)).re (E (sideMap E J δ r q γ p).2)).im := by
      rw [h1.2, im_holeFunction_exp]
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := (γ (tubeAngle E δ p)).im - 2 * δ)
        (by linarith) (by linarith [hδ.1, hδ.2, Real.two_le_pi])
      nlinarith
    refine ⟨fun h => by rw [h] at h8; simp at h8, div_mem_slitPlane h8 ?_ hp.1.2⟩
    rw [h2.2, im_holeFunction_exp]
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := (tubeAngle E δ p).im - 2 * δ)
        (by linarith) (by linarith [hδ.1, hδ.2, Real.two_le_pi])
    have h9 : -1 ≤ (p.1 : ℂ).im := by rw [h3]; exact Real.neg_one_le_sin _
    nlinarith

/-- The square root of the derivative. -/
def sideTurn (E : N → ℂ) (δ : ℝ) (p : Circle × N) : ℂ := sideRoot (sideWeight E δ p.2) p.1

theorem contMDiffAt_sideTurn {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    ContMDiffAt ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (sideTurn E δ) p := by
  have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p : Circle × N => sideWeight E δ p.2) p :=
    (contMDiffAt_sideWeight hE hp.2).comp p contMDiffAt_snd
  have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × N => conj (p.1 : ℂ)) p :=
    (Complex.conjCLE.contDiff.contMDiff.comp (contMDiff_circle_coe.comp contMDiff_fst)) p
  exact ((h1.smul h2).add (((contMDiffAt_const (c := (1 : ℝ))).sub h1).smul
    (contMDiffAt_const (c := (1 : ℂ))))).congr_of_eventuallyEq
      (.of_forall fun p => by simp [sideTurn, sideRoot])

include hJ hr h hδ hδr hq hγ in
theorem sideTurn_pos {p : Circle × N} (hp : p ∈ tubeSides hE δ) {ψ : ℝ}
    (hψ : ψ = CyclicCover.height (sideLift hE J δ r q γ p).2 + 2 * δ) :
    0 < ((⟨Real.sin (ψ / 2), -((γ (tubeAngle E δ p)).re * Real.cos (ψ / 2))⟩ : ℂ) *
      conj (sideTurn E δ p * sideTurn E δ p * p.1)).re ∧
    0 ≤ (planeDeriv γ (tubeAngle E δ p) *
      complexMatrix (conj (sideTurn E δ p * sideTurn E δ p * p.1))).trace := by
  have hw := tubeAngle_mem hE hδ hp
  have h1 : (tubeAngle E δ p).im ∈ Ioc (-Real.pi) Real.pi := by
    rw [tubeAngle_im]
    exact Complex.arg_mem_Ioc _
  obtain ⟨h2, h3, h4, h5⟩ := sideWeight_spec hE hδ (tubeAngle_im (E := E) (δ := δ) p).symm hw.1
  have h6 := hγ.sideRoot_pos ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hw h1 (sideWeight_mem p.2)
    h2 h3 h4 h5 (ψ := ψ) (by rw [hψ, height_sideLift hE hJ hr h hδ hδr hq hγ hp]; ring)
  rwa [tubeAngle_re, Circle.exp_arg] at h6

include hJ hr h hδ hδr hq hγ in
/-- The function of the hole in the middle. -/
theorem holeFunction_shiftAngle {p : Circle × N} (hp : p ∈ tubeSides hE δ) {ψ : ℝ}
    (hψ : ψ = CyclicCover.height (sideLift hE J δ r q γ p).2 + 2 * δ) :
    holeFunction (sideMap E J δ r q γ p).1 (shiftAngle E δ (sideMap E J δ r q γ p).2) =
      2 * Complex.exp (((ψ - Real.pi) / 2 : ℝ) * Complex.I) *
        ⟨Real.sin (ψ / 2), -((γ (tubeAngle E δ p)).re * Real.cos (ψ / 2))⟩ := by
  rw [← holeFunction_exp', (apply_sideMap hE hJ hr h hδ hδr hq hγ hp).1, sideMap_fst, hψ,
    height_sideLift hE hJ hr h hδ hδr hq hγ hp]
  congr 1
  have h1 : Complex.exp ((if 0 < (tubeAngle E δ p).im then 0 else 2 * Real.pi : ℝ) *
      Complex.I) = 1 := by
    split_ifs <;> simp
  rw [sub_add_eq_add_sub, sub_add_cancel, Complex.ofReal_add, add_mul, Complex.exp_add, h1, mul_one]

include hJ hr h hδ hδr hq hγ in
theorem sideLift_mem {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    |(sideLift hE J δ r q γ p).1| < 1 ∧ CyclicCover.height (sideLift hE J δ r q γ p).2 ∈
      Ioo (-(3 * δ)) (2 * Real.pi - δ) := by
  have hw := tubeAngle_mem hE hδ hp
  have h1 := im_tubePlane_mem hE hδ hγ hp
  refine ⟨hγ.abs_re_lt hw, ?_⟩
  have h2 : (0 < (tubeAngle E δ p).im → -δ < (γ (tubeAngle E δ p)).im) ∧
      ((tubeAngle E δ p).im < 0 → (γ (tubeAngle E δ p)).im < δ) := by
    rcases lt_or_ge |(tubeAngle E δ p).im| (2 * (δ / 4)) with h3 | h3
    · have h4 := abs_lt.1 (hγ.abs_im_lt hw h3)
      exact ⟨fun _ => by linarith [hδ.1], fun _ => by linarith [hδ.1]⟩
    · rw [hγ.outer (by linarith [hδ.1])]
      simp
      exact ⟨fun h => by linarith [hδ.1], fun h => by linarith [hδ.1]⟩
  rw [height_sideLift hE hJ hr h hδ hδr hq hγ hp]
  rcases lt_or_gt_of_ne hw.1 with h3 | h3
  · rw [if_neg h3.not_gt]
    exact ⟨by linarith [hδ.1, h1.1, Real.pi_pos], by linarith [h2.2 h3]⟩
  · rw [if_pos h3]
    exact ⟨by linarith [h2.1 h3], by linarith [hδ.1, h1.2, Real.pi_pos]⟩

theorem re_label_pos {A G F ex c z T : ℂ} (hA : A ≠ 0) (hG : G ≠ 0) (hF : F ≠ 0) (hex : ‖ex‖ = 1)
    (h : 0 < (T * conj (c * c * z)).re) :
    0 < (A * (G * (2 * ex * T)) * conj (G / F * ex * c ^ 2 * (A * F * z))).re := by
  have h1 : G / F * ex * c ^ 2 * (A * F * z) = G * ex * A * (c * c * z) := by
    field_simp
  have h2 : A * (G * (2 * ex * T)) * conj (G / F * ex * c ^ 2 * (A * F * z)) =
      (2 * ‖G * ex * A‖ ^ 2 : ℝ) * (T * conj (c * c * z)) := by
    have h3 := Complex.mul_conj' (G * ex * A)
    rw [h1, map_mul conj (G * ex * A)]
    push_cast
    rw [← h3]
    ring
  rw [h2, Complex.re_ofReal_mul]
  refine mul_pos (mul_pos two_pos (pow_pos (norm_pos_iff.2
    (mul_ne_zero (mul_ne_zero hG ?_) hA)) 2)) h
  exact norm_ne_zero_iff.1 (hex ▸ one_ne_zero)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] (H : IsStack a b [(0, E)])
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hvs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v)
  (he : IsLocalFrameOn ((𝓡 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    ∞ e univ)

include hJ hr h hδ hδr hv hvs hq hγ hev in
/-- **The sides of the tube** are contained in the cut cylinder. -/
theorem exists_sides : ∃ m : (isLabelling_sides H δ).piece finrank_tube he →
      (H.cutCylinder hf δ).piece,
    (∀ x, (H.cutCylinder hf δ).base (m x) = sideLift H.isCircleMap J δ r q γ
      ((isLabelling_sides H δ).base finrank_tube he x)) ∧ Piece.IsPart m ∧
    Piece.CarriesField m (fun x => v ((isLabelling_sides H δ).base finrank_tube he x).2)
      fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := by
  have hE := H.isCircleMap
  refine IsLabelling.exists_map_of_plane (hA := isLabelling_sides H δ)
    (hA' := (H.cutCylinder hf δ).isLabelling) (s := fun p => v p.2)
    (s' := fun p => v (CyclicCover.proj p.2)) (c := sideTurn E δ) (a := ![fun p =>
      (holeFunction (sideMap E J δ r q γ p).1 (E (sideMap E J δ r q γ p).2) /
        holeFunction (p.1 : ℂ).im (E p.2)) ^ (2⁻¹ : ℂ) *
      Complex.exp (((CyclicCover.height (sideLift hE J δ r q γ p).2 + 2 * δ - Real.pi) / 4 : ℝ) *
        Complex.I) * sideTurn E δ p, fun _ => 1])
    (B := fun p => complexMatrix (conj (p.1 : ℂ)) * planeDeriv γ (tubeAngle E δ p))
    (hg := ?_) (hs := ?_) (hs1 := fun p _ => hv p.2)
    (hB := fun p hp => isPlaneAt_sideLift hE hJ hr h hδ hδr hv hq hγ hev hp)
    (hgi := injOn_sideLift hE hJ hr h hδ hδr hq hγ) (hB0 := ?_) (hc := ?_) (hc0 := ?_) (hcB := ?_)
    (hs' := ?_) (ha := ?_) (haA := ?_)
  · intro p hp
    obtain ⟨h1, h2⟩ := sideLift_mem hE hJ hr h hδ hδr hq hγ hp
    refine ⟨⟨abs_lt.1 h1, h2⟩, ?_⟩
    show stackHole _ (_, (sideMap E J δ r q γ p).2) ≠ 0
    rw [stackHole_pair]
    refine mul_ne_zero (holeFunction_div_mem hE hJ hr h hδ hδr hq hγ hp).1 fun h3 => ?_
    have h4 := (holeFunction_shiftAngle hE hJ hr h hδ hδr hq hγ hp rfl).symm.trans h3
    have h5 := (sideTurn_pos hE hJ hr h hδ hδr hq hγ hp rfl).1
    rw [(mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))] at h5
    simp at h5
  · exact fun p _ => ((hvs p.2).comp p contMDiffAt_snd).contMDiffWithinAt
  · intro p hp
    rw [Matrix.det_mul, det_complexMatrix, RCLike.norm_conj, Circle.norm_coe, one_pow, one_mul]
    exact hγ.det_pos (tubeAngle_mem hE hδ hp)
  · exact fun p hp => (contMDiffAt_sideTurn hE hp).contMDiffWithinAt
  · intro p hp h0
    have h1 := (sideTurn_pos hE hJ hr h hδ hδr hq hγ hp rfl).1
    rw [h0] at h1
    simp at h1
  · intro p hp
    rw [trace_sideRoot]
    exact (sideTurn_pos hE hJ hr h hδ hδr hq hγ hp rfl).2
  · exact fun p hp => (apply_sideMap hE hJ hr h hδ hδr hq hγ hp).2.1
  · refine Fin.forall_fin_two.2 ⟨fun p hp => ContinuousAt.continuousWithinAt ?_,
      continuousOn_const⟩
    have h1 := (isPlaneAt_sideMap hE hJ hr h hδ hδr hv hq hγ hev hp).contMDiffAt.continuousAt
    have h2 : Continuous fun x : ℝ × N => holeFunction x.1 (E x.2) := by
      have := hE.contMDiff.continuous
      unfold holeFunction
      fun_prop
    have h3 := continuousAt_sideHeight hE hJ hr h hδ hδr hv hq hγ hev hp
    refine ((ContinuousAt.comp (g := fun w : ℂ => w ^ (2⁻¹ : ℂ)) (f := fun p : Circle × N =>
      holeFunction (sideMap E J δ r q γ p).1 (E (sideMap E J δ r q γ p).2) /
        holeFunction (p.1 : ℂ).im (E p.2)) (continuousAt_cpow_const
          (holeFunction_div_mem hE hJ hr h hδ hδr hq hγ hp).2) ((h2.continuousAt.comp h1).div
            (contMDiff_tubeHole hE).continuous.continuousAt hp.1.2)).mul ?_).mul
              (contMDiffAt_sideTurn hE hp).continuousAt
    exact Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
      (((h3.add continuousAt_const).sub continuousAt_const).div_const 4)).mul continuousAt_const)
  · refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = CyclicCover.height (sideLift hE J δ r q γ p).2 + 2 * δ := ⟨_, rfl⟩
      have h1 := (sideTurn_pos hE hJ hr h hδ hδr hq hγ hp hψ).1
      have h2 := holeFunction_shiftAngle hE hJ hr h hδ hδr hq hγ hp hψ
      have h3 := (apply_sideMap hE hJ hr h hδ hδr hq hγ hp).2.2.1
      have h4 := (holeFunction_div_mem hE hJ hr h hδ hδr hq hγ hp).1
      have h5 : (H.cutCylinder hf δ).label 0 (sideLift hE J δ r q γ p) =
          a (sideMap E J δ r q γ p).2 * stackHole [(0, E), (0, shiftAngle E δ)]
            (sideMap E J δ r q γ p) := rfl
      rw [h5, stackHole_pair, h2, h3]
      have h6 : ∀ w : ℂ, (w ^ (2⁻¹ : ℂ)) ^ 2 = w := fun w => Complex.cpow_nat_inv_pow w two_ne_zero
      have h7 : Complex.exp (((ψ - Real.pi) / 4 : ℝ) * Complex.I) ^ 2 =
          Complex.exp (((ψ - Real.pi) / 2 : ℝ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [Matrix.cons_val_zero, tubeLabel, mul_pow, h6]
      rw [← hψ, h7]
      exact re_label_pos (norm_ne_zero_iff.1 (H.left.norm_eq_one _ ▸ one_ne_zero)) h4 hp.1.2
        (Complex.norm_exp_ofReal_mul_I _) h1
    · have h1 : (H.cutCylinder hf δ).label 1 (sideLift hE J δ r q γ p) =
          b (sideMap E J δ r q γ p).2 := rfl
      rw [h1, (apply_sideMap hE hJ hr h hδ hδr hq hγ hp).2.2.2]
      have h2 := H.right.norm_eq_one p.2
      show 0 < (b p.2 * conj ((1 : ℂ) ^ 2 * b p.2)).re
      rw [one_pow, one_mul, Complex.mul_conj', h2]
      simp

end FurtherProofs.PropertyP
