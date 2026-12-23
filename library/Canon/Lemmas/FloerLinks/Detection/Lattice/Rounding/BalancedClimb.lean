/-
Lemmas only: climbing a sector with the balance of its signs kept.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlanarShare

/-!
# Balanced climbs

In a sector with a free axis there is, where its indicator is strictly between zero and one, a
vector in the overlap along which the indicator grows, the shares of both signs grow at one
rate, so that their balance stays, and the share of all faces grows no faster than the indicator.

## Main results

* `FloerLinks.Lattice.exists_balanced_climb_plane`
* `FloerLinks.Lattice.IsPlanarAt.exists_balanced_climb`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The slope of the sign share along two share rates. -/
def planeShareRate (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ) (X Z u u' : ℝ) : ℝ :=
  planeShareDX m σ τ X Z * u +
    planeShareDX (fun i j => m j i) (fun i j => τ j i) (fun i j => σ j i) Z X * u'

/-- The indicator of a sector closed upwards rises with the share. -/
theorem planeFunDX_nonneg {m : Bool → Bool → Bool} (hm : IsUpSector m) {Z : ℝ}
    (hZ : Z ∈ Set.Icc 0 1) : 0 ≤ planeFunDX m Z := by
  obtain ⟨hZ0, hZ1⟩ := hZ
  cases h10 : m true false <;> cases h01 : m false true <;> cases h00 : m false false
  all_goals
    first
      | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
      | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
      | simp [planeFunDX, planeWeight, hm.top, h10, h01, h00] <;> linarith

/-- **The balanced climb in the plane.** -/
theorem exists_balanced_climb_plane {m : Bool → Bool → Bool} (hm : IsUpSector m)
    (σ τ : Bool → Bool → ℝ) {X Z : ℝ} (hX : X ∈ Set.Icc 0 1) (hZ : Z ∈ Set.Icc 0 1)
    (h₀ : 0 < planeFun m X Z) (h₁ : planeFun m X Z < 1) :
    ∃ u u' : ℝ, 0 ≤ u ∧ 0 ≤ u' ∧ (u ≠ 0 → X ∈ Set.Ioo 0 1) ∧ (u' ≠ 0 → Z ∈ Set.Ioo 0 1) ∧
      0 < planeFunDX m Z * u + planeFunDX (fun i j => m j i) X * u' ∧
      planeShare m (fun _ _ => 1) (fun _ _ => 1) X Z * planeShareRate m σ τ X Z u u' -
        planeShare m σ τ X Z * planeShareRate m (fun _ _ => 1) (fun _ _ => 1) X Z u u' = 0 ∧
      planeShareRate m (fun _ _ => 1) (fun _ _ => 1) X Z u u' * planeFun m X Z -
        planeShare m (fun _ _ => 1) (fun _ _ => 1) X Z *
          (planeFunDX m Z * u + planeFunDX (fun i j => m j i) X * u') ≤ 0 := by
  obtain ⟨hX0, hX1⟩ := hX
  obtain ⟨hZ0, hZ1⟩ := hZ
  have hX' : 0 ≤ 1 - X := by linarith
  have hZ' : 0 ≤ 1 - Z := by linarith
  cases h10 : m true false <;> cases h01 : m false true <;> cases h00 : m false false
  all_goals
    first
      | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
      | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
      | skip
  all_goals
    simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true, if_false,
      Bool.false_eq_true, add_zero] at h₀ h₁
    simp only [planeShareRate, planeShare, planeShareDX, planeFunDX, planeFun, Fintype.sum_bool,
      Bool.not_true, Bool.not_false, hm.top, h10, h01, h00, planeWeight, if_true, if_false,
      Bool.false_eq_true, add_zero, zero_add]
  -- one quadrant
  · have hx : 0 < X := hX0.lt_of_ne fun h => by simp [← h] at h₀
    have hz : 0 < Z := hZ0.lt_of_ne fun h => by simp [← h] at h₀
    have hne : 0 < (1 - X) + (1 - Z) := by
      by_contra! h
      have hX1' : X = 1 := by linarith
      have hZ1' : Z = 1 := by linarith
      simp [hX1', hZ1'] at h₁
    refine ⟨1 - X, 1 - Z, hX', hZ', fun h => ⟨hx, lt_of_le_of_ne hX1 fun e => h (by simp [e])⟩,
      fun h => ⟨hz, lt_of_le_of_ne hZ1 fun e => h (by simp [e])⟩, ?_, by ring, ?_⟩
    · rcases hX'.eq_or_lt with e | e <;> nlinarith [mul_pos hx hz, mul_nonneg hX' hZ0,
        mul_nonneg hZ' hX0]
    · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hX0 hZ0) (mul_nonneg hX0 hZ0))
        (mul_self_nonneg (1 - X)), mul_nonneg (mul_nonneg (mul_nonneg hX0 hZ0)
          (mul_nonneg hX0 hZ0)) (mul_self_nonneg (1 - Z)),
        mul_nonneg (mul_nonneg (mul_nonneg hX0 hZ0) (mul_nonneg hX0 hZ0)) (mul_nonneg hX' hZ')]
  -- the upper half across the second axis
  · refine ⟨0, 1 - Z, le_rfl, hZ', fun h => absurd rfl h, fun h => ⟨by linarith,
      lt_of_le_of_ne hZ1 fun e => h (by simp [e])⟩, by nlinarith, by ring, ?_⟩
    nlinarith [mul_nonneg (mul_nonneg hZ0 hZ') (mul_nonneg hZ0 hX0),
      mul_nonneg (mul_nonneg hZ0 hZ') (mul_nonneg hZ0 hX')]
  -- the upper half across the first axis
  · refine ⟨1 - X, 0, hX', le_rfl, fun h => ⟨by linarith,
      lt_of_le_of_ne hX1 fun e => h (by simp [e])⟩, fun h => absurd rfl h, by nlinarith,
      by ring, ?_⟩
    nlinarith [mul_nonneg (mul_nonneg hX0 hX') (mul_nonneg hX0 hZ0),
      mul_nonneg (mul_nonneg hX0 hX') (mul_nonneg hX0 hZ')]
  -- three quadrants
  · have hx : X < 1 := lt_of_le_of_ne hX1 fun h => by subst h; ring_nf at h₁; linarith
    have hz : Z < 1 := lt_of_le_of_ne hZ1 fun h => by subst h; ring_nf at h₁; linarith
    have hne : 0 < X + Z := by
      by_contra! h
      have hX0' : X = 0 := by linarith
      have hZ0' : Z = 0 := by linarith
      simp [hX0', hZ0'] at h₀
    refine ⟨X, Z, hX0, hZ0, fun h => ⟨lt_of_le_of_ne hX0 (Ne.symm h), hx⟩,
      fun h => ⟨lt_of_le_of_ne hZ0 (Ne.symm h), hz⟩, ?_, by ring, ?_⟩
    · nlinarith [mul_nonneg hX0 hZ', mul_nonneg hZ0 hX', mul_pos (sub_pos.2 hx) (sub_pos.2 hz)]
    · nlinarith [mul_nonneg hne.le (mul_self_nonneg (X - Z)),
        mul_nonneg hne.le (mul_nonneg (mul_nonneg hX0 hZ0)
          (add_nonneg (add_nonneg hX' hZ') (mul_nonneg hX' hZ')))]
  -- no face
  · exact absurd h₁ (by ring_nf; norm_num)

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o : Octant} {A B C : Plane}
  {p : ℝ × ℝ × ℝ}

/-- The differential of the face share in a plane model. -/
theorem PlaneModel.fderiv_faceShare (M : PlaneModel sheets neg v o A B) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (faceShare sheets v o) p w =
      planeShareRate M.sector (fun _ _ => 1) (fun _ _ => 1) (axisShare v A (M.up A) p)
        (axisShare v B (M.up B) p)
        (sideSgn (M.up A) * deriv step (pointCoord A p - normalCoord A v) * pointCoord A w)
        (sideSgn (M.up B) * deriv step (pointCoord B p - normalCoord B v) * pointCoord B w) := by
  rw [planeShareRate, ← (contDiff_faceShare.differentiable (by simp) p).lineDeriv_eq_fderiv,
    lineDeriv, show (fun t : ℝ => faceShare sheets v o (p + t • w)) = fun t : ℝ =>
      planeShare M.sector (fun _ _ => 1) (fun _ _ => 1) (axisShare v A (M.up A) (p + t • w))
        (axisShare v B (M.up B) (p + t • w)) from funext fun t => M.faceShare_eq _]
  refine (hasDerivAt_of_partial (differentiableAt_planeShare _ _ _ _) ?_ ?_
    (hasDerivAt_axisShare _ p w) (hasDerivAt_axisShare _ p w)).deriv
  · simpa using hasDerivAt_planeShare M.sector (fun _ _ => (1 : ℝ)) (fun _ _ => 1)
      (axisShare v A (M.up A) p) _
  · simpa [planeShare_swap] using hasDerivAt_planeShare (fun i j => M.sector j i)
      (fun _ _ => (1 : ℝ)) (fun _ _ => 1) (axisShare v B (M.up B) p) (axisShare v A (M.up A) p)

/-- **The balanced climb.**  Where the indicator of a planar sector is strictly between zero and
one, a vector in the overlap off the free axis raises it, keeps the quotient of sign share and
face share, and does not raise that of face share and indicator; every functional that each axis
moves by at most a multiple of the indicator is moved by at most that multiple. -/
theorem IsPlanarAt.exists_balanced_climb (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) (h₀ : 0 < sectorFun sheets v o p)
    (h₁ : sectorFun sheets v o p < 1) :
    ∃ e : ℝ × ℝ × ℝ,
      (∀ r, ¬|pointCoord r p - normalCoord r v| < 1 / 4 → pointCoord r e = 0) ∧
      pointCoord C e = 0 ∧ 0 < fderiv ℝ (sectorFun sheets v o) p e ∧
      faceShare sheets v o p * fderiv ℝ (signShare sheets neg v o) p e -
        signShare sheets neg v o p * fderiv ℝ (faceShare sheets v o) p e = 0 ∧
      fderiv ℝ (faceShare sheets v o) p e * sectorFun sheets v o p -
        faceShare sheets v o p * fderiv ℝ (sectorFun sheets v o) p e ≤ 0 ∧
      ∀ (D : ℝ × ℝ × ℝ →L[ℝ] ℝ) (c : ℝ),
        (∀ r e', r ≠ C → (∀ s, s ≠ r → pointCoord s e' = 0) →
          |D e'| ≤ c * |fderiv ℝ (sectorFun sheets v o) p e'|) →
        |D e| ≤ c * fderiv ℝ (sectorFun sheets v o) p e := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  set X := axisShare v A (M.up A) p with hXdef
  set Z := axisShare v B (M.up B) p with hZdef
  rw [M.fun_eq] at h₀ h₁
  obtain ⟨u, u', hu, hu', huX, huZ, hclimb, hbal, hface⟩ := exists_balanced_climb_plane M.isUp
    M.signA M.signB (axisShare_mem _ _ _ _) (axisShare_mem _ _ _ _) h₀ h₁
  set tA := pointCoord A p - (normalCoord A v : ℝ) with htA
  set tB := pointCoord B p - (normalCoord B v : ℝ) with htB
  -- coordinates realising the two rates
  have hreal : ∀ (R : Plane) (up : Bool) (k : ℝ),
      (k ≠ 0 → axisShare v R up p ∈ Set.Ioo 0 1) → ∃ c : ℝ,
        sideSgn up * deriv step (pointCoord R p - normalCoord R v) * c = k ∧
        (¬|pointCoord R p - normalCoord R v| < 1 / 4 → c = 0) := by
    intro R up k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨0, mul_zero _, fun _ => rfl⟩
    have hin : |pointCoord R p - normalCoord R v| < 1 / 4 := by
      by_contra! hle
      obtain ⟨h0, h1⟩ := hk hk0
      rcases le_abs'.1 hle with hl | hl
      · have hs := step_of_le (t := pointCoord R p - normalCoord R v) (by linarith)
        cases up <;> simp [axisShare, sideWeight, hs] at h0 h1
      · have hs := step_of_ge (t := pointCoord R p - normalCoord R v) (by linarith)
        cases up <;> simp [axisShare, sideWeight, hs] at h0 h1
    have hs : sideSgn up * deriv step (pointCoord R p - normalCoord R v) ≠ 0 :=
      mul_ne_zero (by cases up <;> simp [sideSgn])
        (deriv_step_pos (by linarith [(abs_lt.1 hin).1]) (abs_lt.1 hin).2).ne'
    exact ⟨k / (sideSgn up * deriv step (pointCoord R p - normalCoord R v)),
      mul_div_cancel₀ _ hs, fun h => absurd hin h⟩
  obtain ⟨a, ha, ha'⟩ := hreal A (M.up A) u huX
  obtain ⟨b, hb, hb'⟩ := hreal B (M.up B) u' huZ
  set e : ℝ × ℝ × ℝ := ofCoord fun r => if r = A then a else if r = B then b else 0 with he
  have heA : pointCoord A e = a := by simp [e]
  have heB : pointCoord B e = b := by simp [e, h.ne.symm]
  have hTe : fderiv ℝ (signShare sheets neg v o) p e =
      planeShareRate M.sector M.signA M.signB X Z u u' := by
    rw [M.fderiv_signShare, heA, heB, ha, hb]
    rfl
  have hFe : fderiv ℝ (sectorFun sheets v o) p e =
      planeFunDX M.sector Z * u + planeFunDX (fun i j => M.sector j i) X * u' := by
    rw [M.fderiv_sectorFun, heA, heB, ha, hb]
  refine ⟨e, fun r hr => ?_, by simp [e, h.neA.symm, h.neB.symm], hFe ▸ hclimb, ?_, ?_,
    fun D c hD => ?_⟩
  · simp only [e, pointCoord_ofCoord]
    split_ifs with h1 h2
    · subst h1; exact ha' hr
    · subst h2; exact hb' hr
    · rfl
  · rw [M.faceShare_eq, M.share_eq, hTe, M.fderiv_faceShare, heA, heB, ha, hb]
    exact hbal
  · rw [M.faceShare_eq, M.fun_eq, hFe, M.fderiv_faceShare, heA, heB, ha, hb]
    exact hface
  -- both axes move the indicator upwards
  set eA : ℝ × ℝ × ℝ := ofCoord fun r => if r = A then a else 0
  set eB : ℝ × ℝ × ℝ := ofCoord fun r => if r = B then b else 0
  have hsum : e = eA + eB := ext_pointCoord fun r => by
    have hadd : pointCoord r (eA + eB) = pointCoord r eA + pointCoord r eB := by cases r <;> rfl
    rw [hadd]
    simp only [e, eA, eB, pointCoord_ofCoord]
    split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h.ne | simp
  have hDXA : 0 ≤ planeFunDX M.sector Z :=
    planeFunDX_nonneg M.isUp (axisShare_mem _ _ _ _)
  have hDXB : 0 ≤ planeFunDX (fun i j => M.sector j i) X :=
    planeFunDX_nonneg M.isUp.swap (axisShare_mem _ _ _ _)
  have hA : fderiv ℝ (sectorFun sheets v o) p eA = planeFunDX M.sector Z * u := by
    rw [M.fderiv_sectorFun]
    simp [eA, ha, h.ne.symm, Z]
  have hB : fderiv ℝ (sectorFun sheets v o) p eB =
      planeFunDX (fun i j => M.sector j i) X * u' := by
    rw [M.fderiv_sectorFun]
    simp [eB, hb, h.ne, X]
  have h1 := hD A eA h.neA fun s hs => by simp [eA, hs]
  have h2 := hD B eB h.neB fun s hs => by simp [eB, hs]
  rw [hA, abs_of_nonneg (mul_nonneg hDXA hu)] at h1
  rw [hB, abs_of_nonneg (mul_nonneg hDXB hu')] at h2
  rw [hFe, hsum, map_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end FloerLinks.Lattice

end
