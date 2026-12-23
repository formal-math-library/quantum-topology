/-
Lemmas only: the ascent next to the rim of an extended parallel sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.BalanceClimb
import Canon.Lemmas.FloerLinks.Detection.Collar.RimEnds
import Canon.Lemmas.FloerLinks.Detection.Collar.RimSigns
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.MixedTangent
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.SignBalance
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Band

/-!
# The ascent next to the rim

The potential is the sum of the cosines of the lattice coordinates of a point, so it rises wherever
a coordinate moves towards the nearest plane.  From a point of a face of the sign `-a` where the
sign of an extended sheet is above its own it rises into that face.  Near the rim the end of the
point is on the band of the balance, where moving the axes at the edge of the overlap towards their
planes raises the balance along the level, so there the sign times the sheet rises as well.

## Main results

* `FloerLinks.Lattice.exists_rimAscent`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A vector is a climb at a point: it moves axes at the edge of the overlap towards their planes
and `a` times `h` rises along its correction to the level. -/
def IsRimClimb (sheets : Set Square) (κ ζ a : ℝ) (h : ℝ × ℝ × ℝ → ℝ) (x u : ℝ × ℝ × ℝ) : Prop :=
  u ≠ 0 ∧
    (∀ r, pointCoord r u ≠ 0 → ∃ n : ℤ, ζ * κ < |pointCoord r x - n| ∧
      |pointCoord r x - n| < κ / 4 ∧ pointCoord r u * (pointCoord r x - n) < 0) ∧
    0 < a * fderiv ℝ h x (u - (fderiv ℝ (cellValue sheets κ) x u /
      fderiv ℝ (cellValue sheets κ) x (collarField sheets x)) • collarField sheets x)

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ} {v : Vertex} {o : Octant}

/-- On the axes on which the indicator of the sector moves, the field is against its direction. -/
theorem pointCoord_collarField_of_active (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ openCells sheets R) (hv : IsNear v q)
    (ho : octantCube v o ∈ cubesAt q) {d : Plane → ℤ} (hd : IsDirection sheets v o d) {r : Plane}
    (h : deriv step (pointCoord r (magnify κ v q) - normalCoord r v) *
      exposedWeight sheets v o r (magnify κ v q) ≠ 0) :
    pointCoord r (collarField sheets q) = -d r := by
  classical
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
  obtain ⟨hb, he⟩ := Finset.mem_filter.1 hb
  have hr : |pointCoord r q - normalCoord r v| < 1 / 4 := by
    by_contra hle
    refine h₁ (deriv_step_eq_zero ?_)
    rw [pointCoord_magnify, abs_div, abs_of_pos hκ, le_div_iff₀ hκ]
    nlinarith [not_lt.1 hle]
  rw [collarField]
  refine pointCoord_mixedField hac hq.2 hv ho ho hd (mem_sector.1 hb) he hr fun s hs => ?_
  have hsr : s ≠ r := fun e => (e ▸ hr).not_ge hs
  have hw := Finset.prod_ne_zero_iff.1 hne s (Finset.mem_erase.2 ⟨hsr, mem_planes s⟩)
  have hpos := sideWeight_pos_iff.1 ((sideWeight_nonneg _ _).lt_of_ne' hw)
  rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ] at hpos
  rcases le_abs.1 hs with h | h <;> cases hsd : b.side s <;>
    simp [hsd, sideSgn] at hpos ⊢ <;> linarith

/-- A small step moves the indicator less than a vector against its direction does. -/
theorem abs_fderiv_sectorFun_le {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    {p u W : ℝ × ℝ × ℝ} (hu : ∀ r, |pointCoord r u| ≤ 1)
    (hW : ∀ r, deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets v o r p ≠ 0 →
      pointCoord r W = -d r) :
    |fderiv ℝ (sectorFun sheets v o) p u| ≤ fderiv ℝ (sectorFun sheets v o) p W := by
  rw [fderiv_sectorFun_apply hd, fderiv_sectorFun_apply hd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  by_cases h : deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets v o r p = 0
  · simp [h]
  have hpos : 0 ≤ deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets v o r p :=
    mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg _ _)
  rw [hW r h, abs_mul, abs_neg, abs_mul, abs_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  calc |pointCoord r u| * |(d r : ℝ)| ≤ 1 * |(d r : ℝ)| :=
        mul_le_mul_of_nonneg_right (hu r) (abs_nonneg _)
    _ ≤ -(-(d r : ℝ) * d r) := by
      rw [one_mul, neg_mul, neg_neg, ← abs_mul_abs_self]
      rcases eq_or_ne (d r) 0 with e | e
      · simp [e]
      · exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs e)

variable {N : ℕ}

/-- The potential of the lattice rises along steps towards the nearest planes. -/
theorem fderiv_potential_pos (hN : 0 < N) {y : Space} {u : ℝ × ℝ × ℝ} (hu0 : u ≠ 0)
    (hu : ∀ r, pointCoord r u ≠ 0 → ∃ n : ℤ, |y (axisIndex r) * N - n| < 1 / 2 ∧
      pointCoord r u * (y (axisIndex r) * N - n) < 0) :
    0 < fderiv ℝ (fun z : Space => ∑ r ∈ planes,
      Real.cos (2 * Real.pi * (z (axisIndex r) * N))) y (latticeSpace N u) := by
  have hd : HasFDerivAt (fun z : Space => ∑ r ∈ planes,
      Real.cos (2 * Real.pi * (z (axisIndex r) * N))) (∑ r ∈ planes,
        (-Real.sin (2 * Real.pi * (y (axisIndex r) * N))) •
          ((2 * Real.pi) • ((N : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (axisIndex r)))) y :=
    HasFDerivAt.fun_sum fun r _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) (axisIndex r)).hasFDerivAt.mul_const (N : ℝ)).const_mul
        (2 * Real.pi)).cos
  rw [hd.fderiv, sum_apply]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hterm : ∀ r, pointCoord r u ≠ 0 →
      0 < -Real.sin (2 * Real.pi * (y (axisIndex r) * N)) * (2 * Real.pi * pointCoord r u) := by
    intro r hr
    obtain ⟨n, hn, hneg⟩ := hu r hr
    obtain ⟨hn₁, hn₂⟩ := abs_lt.1 hn
    have hsin : Real.sin (2 * Real.pi * (y (axisIndex r) * N)) =
        Real.sin (2 * Real.pi * (y (axisIndex r) * N - n)) := by
      rw [← Real.sin_add_int_mul_two_pi (2 * Real.pi * (y (axisIndex r) * N - n)) n]
      ring_nf
    rw [hsin]
    rcases lt_or_gt_of_ne hr with h | h
    · have ht : 0 < y (axisIndex r) * N - n := by nlinarith
      have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos ht) (by nlinarith [Real.pi_pos])
      nlinarith [mul_pos (mul_pos Real.two_pi_pos this) (neg_pos.2 h)]
    · have ht : y (axisIndex r) * N - n < 0 := by nlinarith
      have := Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.two_pi_pos ht)
        (by nlinarith [Real.pi_pos])
      nlinarith [mul_pos (mul_pos Real.two_pi_pos h) (neg_pos.2 this)]
  have hval : ∀ r, (N : ℝ) * latticeSpace N u (axisIndex r) = pointCoord r u := fun r => by
    rw [mul_comm, ← pointCoord_latticeCoords, latticeCoords_latticeSpace hN]
  simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, hval]
  obtain ⟨r, hr⟩ : ∃ r, pointCoord r u ≠ 0 := by
    by_contra! h0
    exact hu0 (ext_pointCoord fun r => by rw [h0 r]; cases r <;> rfl)
  refine Finset.sum_pos' (fun s _ => ?_) ⟨r, mem_planes r, hterm r hr⟩
  rcases eq_or_ne (pointCoord s u) 0 with h | h
  · simp [h]
  · exact (hterm s h).le

variable {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **A climb on the level.**  Where a carried sheet, in the band of the balance, rises along the
tangents of the level along which the balance rises steadily, it has a climb. -/
theorem exists_rimClimb_level {a : ℝ} (ha : a = 1 ∨ a = -1) {ζ : ℝ}
    (hζ' : ζ < 1 / 4) :
    ∃ c < (1 : ℝ), ∀ δ > 0, ∃ Lam : ℝ, ∀ {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex}
      {P : Piece SphereThree} {φ : SphereThree → ℂ}
      {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ},
      0 < N → L.IsRegular → IsCarriedSheet N κ L c₀ P φ e g →
      (∀ y ∈ frontier (roundedPart N κ L.sheets c₀), |(g y).im| ≤ 3 / 4 →
        -1 + δ ≤ a * signBalance N κ L y ∧ a * signBalance N κ L y < -c ∧
          ∀ w, fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 →
            0 < a * fderiv ℝ (signBalance N κ L) y w →
            ‖w‖ ≤ Lam * (a * fderiv ℝ (signBalance N κ L) y w) →
              0 < a * fderiv ℝ (fun z => (g z).im) y w) →
      ∀ q ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c},
        cellValue L.sheets κ q = 15 / 16 → |(g (latticeSpace N q)).im| ≤ 3 / 4 →
          ∃ u, IsRimClimb L.sheets κ ζ a (fun x => (unitValue (g (latticeSpace N x))).im) q u := by
  obtain ⟨c, hc, hclimb⟩ := exists_balanceClimb (θ := (ζ + 1 / 4) / 2) (by linarith)
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨lam, hlam, hclimb⟩ := hclimb δ hδ
  refine ⟨4 / lam, fun {N κ L c₀ P φ e g} hN hreg hg htwin q hq hval him => ?_⟩
  have hac := hreg.acute
  have hκ := hg.model.pos
  have hκ1 := hg.model.le_one
  set y := latticeSpace N q with hy
  set v := nearestVertex q
  set o := nearOctant q
  set p := magnify κ v q
  set F := sectorFun L.sheets v o
  set W := collarField L.sheets q
  have hv : IsNear v q := isNear_nearestVertex q
  have ho : octantCube v o ∈ cubesAt q := nearOctant_mem q
  have hyq : latticeCoords N y = q := latticeCoords_latticeSpace hN q
  have hFp : F p = 15 / 16 := hval
  have hvy : vertexNear N y = v := congrArg nearestVertex hyq
  have hoy : octantOf N y = o := congrArg nearOctant hyq
  have hmag : magnified N κ v y = p := congrArg (magnify κ v) hyq
  have hfr : y ∈ frontier (roundedPart N κ L.sheets c₀) := by
    rw [mem_frontier_roundedPart_iff hN hac hκ hκ1, mem_roundedPart_iff_cellValue hac hκ hκ1, hyq,
      hvy, hoy, sectorValue, hmag]
    exact ⟨⟨hq, hval.ge⟩, hFp⟩
  obtain ⟨hlo, hhi, hrise⟩ := htwin y hfr him
  have hbal : signBalance N κ L y =
      signShare L.sheets L.neg v o p / faceShare L.sheets v o p := by
    rw [signBalance, hvy, hoy, hmag]
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  have hact : ∀ r, deriv step (pointCoord r p - normalCoord r v) *
      exposedWeight L.sheets v o r p ≠ 0 → pointCoord r W = -d r :=
    fun r hr => pointCoord_collarField_of_active hac hκ hκ1 hq hv ho hd hr
  obtain ⟨u, hu1, hu, hu0, hdW, hlift⟩ := hclimb ha hd
    (fun r => abs_pointCoord_collarField_le r q) hact hFp (hbal ▸ hlo) (hbal ▸ hhi.le)
  set s := fderiv ℝ F p u / fderiv ℝ F p W with hs
  have hs1 : |s| ≤ 1 := by
    rw [hs, abs_div, abs_of_pos hdW, div_le_one hdW]
    exact abs_fderiv_sectorFun_le hd hu1 hact
  set w := u - s • W
  have hFw : fderiv ℝ F p w = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hs, div_mul_cancel₀ _ hdW.ne', sub_self]
  have hw : ∀ r, |pointCoord r w| ≤ 2 := fun r => by
    have h₁ : pointCoord r w = pointCoord r u - s * pointCoord r W := by cases r <;> rfl
    have h₂ : |s * pointCoord r W| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hs1 (abs_nonneg _) (abs_pointCoord_collarField_le r q)
    rw [h₁]
    exact (abs_sub _ _).trans (by linarith [hu1 r])
  obtain ⟨T, hT, hTs⟩ := exists_latticeEquiv (N := N) hN
  have hTsymm : ∀ x, T.symm x = latticeSpace N x := fun x => T.injective <| by
    rw [T.apply_symm_apply, hT, latticeCoords_latticeSpace hN]
  -- the tangent in space
  have hFy : fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y
      (latticeSpace N w) = 0 := by
    rw [hvy, hoy, fderiv_sectorValue, hmag, latticeCoords_latticeSpace hN, map_smul, hFw,
      smul_zero]
  have hEpos : 0 < faceShare L.sheets v o p :=
    faceShare_pos (show 0 < F p by rw [hFp]; norm_num) (show F p < 1 by rw [hFp]; norm_num)
  have hBy : fderiv ℝ (signBalance N κ L) y (latticeSpace N w) = κ⁻¹ *
      fderiv ℝ (fun z => signShare L.sheets L.neg v o z / faceShare L.sheets v o z) p w := by
    have hev := eventually_signBalance_eq (N := N) hκ hκ1 hac (y := y) (by
      rw [hvy, hoy, sectorValue, hmag]
      show 7 / 8 < F p
      rw [hFp]
      norm_num)
    rw [hvy, hoy] at hev
    rw [hev.fderiv_eq, fderiv_comp_magnified
      (G := fun z => signShare L.sheets L.neg v o z / faceShare L.sheets v o z)
      (by rw [hmag]; exact (contDiff_signShare.contDiffAt.div contDiff_faceShare.contDiffAt
        hEpos.ne').differentiableAt (n := (⊤ : ℕ∞)) (by simp)),
      hmag, latticeCoords_latticeSpace hN, map_smul, smul_eq_mul]
  have hnorm : ‖latticeSpace N w‖ ≤ 4 := by
    have h : ∀ i, |latticeSpace N w i| ≤ 2 := fun i => by
      obtain ⟨r, rfl⟩ : ∃ r, axisIndex r = i := by
        fin_cases i
        exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
      rw [latticeSpace_apply, abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 hN)).trans (hw r)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [h 0, h 1, h 2, abs_nonneg (latticeSpace N w 0), abs_nonneg (latticeSpace N w 1),
      abs_nonneg (latticeSpace N w 2)]
  have hup := hrise _ hFy (by
    rw [hBy, mul_left_comm]
    exact mul_pos (inv_pos.2 hκ) (hlam.trans_le hlift)) (hnorm.trans (by
    rw [hBy, mul_left_comm a, div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith [one_le_inv₀ hκ |>.2 hκ1]))
  -- on the level the radial retraction keeps the differential along the tangents
  set gL := fun x => g (latticeSpace N x)
  have hgLs : ContDiff ℝ ∞ gL := hg.contDiff.comp contDiff_latticeSpace
  have hnorm1 : ∀ x ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c},
      15 / 16 ≤ cellValue L.sheets κ x → ‖gL x‖ = 1 := fun x hx hle => hg.norm_eq_one _ <| by
    rw [mem_roundedPart_iff_cellValue hac hκ hκ1, latticeCoords_latticeSpace hN]
    exact ⟨hx, hle⟩
  have hcv := eventually_cellValue_eq hac hκ hκ1 hq hv ho
  have hdf : ∀ z, fderiv ℝ (cellValue L.sheets κ) q z = κ⁻¹ * fderiv ℝ F p z := fun z => by
    have hF' : HasFDerivAt F (fderiv ℝ F p) p :=
      ((contDiff_sectorFun (sheets := L.sheets) (v := v) (o := o)).differentiable (by simp)
        p).hasFDerivAt
    have hd : HasFDerivAt (fun x => F (magnify κ v x)) _ q :=
      HasFDerivAt.comp (g := F) (f := magnify κ v) q hF' (hasFDerivAt_magnify κ v q)
    rw [hcv.fderiv_eq, hd.fderiv]
    simp [F]
  have hg0 : gL q ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm1 q hq hval.ge]; norm_num)
  have hunit : DifferentiableAt ℝ (fun x => (unitValue (gL x)).im) q :=
    Complex.imCLM.differentiableAt.comp q <| ((contDiffOn_unitValue hgLs.contDiffOn fun _ h => h)
      |>.contDiffAt ((isOpen_ne_fun hgLs.continuous continuous_const).mem_nhds
          hg0)).differentiableAt
        (by simp)
  have hgim : DifferentiableAt ℝ (fun x => (gL x).im) q :=
    Complex.imCLM.differentiableAt.comp q (hgLs.differentiable (by simp) q)
  obtain ⟨k, hk⟩ := exists_eq_smul_of_eventually_nonneg
    (F := cellValue L.sheets κ) (H := fun x => (unitValue (gL x)).im - (gL x).im) (a := 15 / 16)
    (((contDiffOn_cellValue hac hκ hκ1).differentiableOn (by simp)).differentiableAt
      ((isOpen_openCells _ _).mem_nhds hq)).hasFDerivAt (hunit.sub hgim).hasFDerivAt hval
    (by simp [unitValue_eq_self (hnorm1 q hq hval.ge)])
    (fun h0 => (fderiv_cellValue_collarField_pos hac hκ hκ1 hq (by rw [hval]; norm_num)).ne'
      (by simp [h0]))
    (by
      filter_upwards [(isOpen_openCells _ _).mem_nhds hq] with x hx hle
      simp [unitValue_eq_self (hnorm1 x hx hle)])
  have hfw : fderiv ℝ (cellValue L.sheets κ) q w = 0 := by rw [hdf, hFw, mul_zero]
  have hsame : fderiv ℝ (fun x => (unitValue (gL x)).im) q w =
      fderiv ℝ (fun z => (g z).im) y (latticeSpace N w) := by
    have h₁ := congrArg (fun A => A w) (fderiv_sub hunit hgim ▸ hk)
    simp only [sub_apply, smul_apply, hfw, smul_zero, sub_eq_zero] at h₁
    rw [h₁, hy, ← hTsymm, ← hTsymm]
    have h₂ := T.symm.comp_right_fderiv (f := fun z => (g z).im) (x := q)
    rw [show (fun x => (gL x).im) = (fun z => (g z).im) ∘ T.symm from funext fun x => by
      simp [gL, hTsymm], h₂]
    rfl
  refine ⟨u, hu0, fun r hr => ⟨normalCoord r v, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hu r hr
    rw [pointCoord_magnify] at h₁ h₂ h₃
    rw [abs_div, abs_of_pos hκ] at h₁ h₂
    rw [le_div_iff₀ hκ] at h₁
    rw [div_lt_iff₀ hκ] at h₂
    rw [mul_div, div_lt_iff₀ hκ, zero_mul] at h₃
    exact ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hκ) h₁, by linarith, h₃⟩
  · rw [hdf, hdf, mul_div_mul_left _ _ (inv_ne_zero hκ.ne'), hsame]
    exact hup

/-- **Climbs in a band below the level.**  Climbs on the level where the imaginary part is at most
three quarters of the size persist in a band below it. -/
theorem IsCarriedSheet.exists_rimClimb_band (hreg : L.IsRegular) (hN : 0 < N)
    (hg : IsCarriedSheet N κ L c₀ P φ e g) {ζ a : ℝ}
    (hlev : ∀ q ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c},
      cellValue L.sheets κ q = 15 / 16 → |(g (latticeSpace N q)).im| ≤ 3 / 4 →
        ∃ u, IsRimClimb L.sheets κ ζ a (fun x => (unitValue (g (latticeSpace N x))).im) q u) :
    ∃ b₀ < (15 / 16 : ℝ), ∀ q ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c},
      cellValue L.sheets κ q ∈ Icc b₀ (15 / 16) → g (latticeSpace N q) ≠ 0 ∧
        (|(unitValue (g (latticeSpace N q))).im| ≤ 3 / 4 →
          ∃ u, IsRimClimb L.sheets κ ζ a (fun x => (unitValue (g (latticeSpace N x))).im) q u) := by
  have hac := hreg.acute
  have hκ := hg.model.pos
  have hκ1 := hg.model.le_one
  set U := openCells L.sheets {c | SameRegion L.sheets c₀ c}
  set f := cellValue L.sheets κ
  set W := collarField L.sheets
  set gL := fun x => g (latticeSpace N x)
  set h := fun x => (unitValue (gL x)).im
  have hgLs : ContDiff ℝ ∞ gL := hg.contDiff.comp contDiff_latticeSpace
  have hR : ∀ s : Square, s ∉ L.sheets → (s.cubeOn true ∈ {c | SameRegion L.sheets c₀ c} ↔
      s.cubeOn false ∈ {c | SameRegion L.sheets c₀ c}) := fun s hs =>
    ⟨fun h => Relation.ReflTransGen.tail h ⟨s, hs, true, rfl, rfl⟩,
      fun h => Relation.ReflTransGen.tail h ⟨s, hs, false, rfl, rfl⟩⟩
  have hUo : IsOpen U := isOpen_openCells _ _
  have hfd : ContinuousOn (fderiv ℝ f) U :=
    (contDiffOn_cellValue hac hκ hκ1).continuousOn_fderiv_of_isOpen hUo (by simp)
  have hWc : ContinuousOn W U := (contDiffOn_collarField hac _).continuousOn
  -- where everything is smooth
  set O := (U ∩ {x | gL x ≠ 0}) ∩ (fun x => fderiv ℝ f x (W x)) ⁻¹' {0}ᶜ
  have hO₁ : IsOpen (U ∩ {x | gL x ≠ 0}) :=
    hUo.inter (isOpen_ne_fun hgLs.continuous continuous_const)
  have hO : IsOpen O := ((hfd.clm_apply hWc).mono inter_subset_left).isOpen_inter_preimage hO₁
    isOpen_compl_singleton
  have hhd : ContinuousOn (fderiv ℝ h) O :=
    ((Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_unitValue hgLs.contDiffOn
      fun x (hx : x ∈ U ∩ {x | gL x ≠ 0}) => hx.2)).continuousOn_fderiv_of_isOpen hO₁
        (by simp)).mono inter_subset_left
  have hgood : IsOpen (⋃ u, O ∩ {x | IsRimClimb L.sheets κ ζ a h x u}) := by
    refine isOpen_iUnion fun u => isOpen_iff_mem_nhds.2 fun x ⟨hx, hu0, hu, hup⟩ => ?_
    have hcont : ContinuousOn (fun x => a * fderiv ℝ h x (u - (fderiv ℝ f x u /
        fderiv ℝ f x (W x)) • W x)) O := by
      have hsub : O ⊆ U := inter_subset_left.trans inter_subset_left
      exact continuousOn_const.mul (hhd.clm_apply (continuousOn_const.sub
        ((((hfd.mono hsub).clm_apply continuousOn_const).div
          ((hfd.mono hsub).clm_apply (hWc.mono hsub)) fun x hx => hx.2).smul (hWc.mono hsub))))
    have hax : ∀ᶠ z in 𝓝 x, ∀ r ∈ planes, pointCoord r u ≠ 0 → ∃ n : ℤ,
        ζ * κ < |pointCoord r z - n| ∧ |pointCoord r z - n| < κ / 4 ∧
          pointCoord r u * (pointCoord r z - n) < 0 := by
      refine (eventually_all_finset planes).2 fun r _ => ?_
      by_cases hr : pointCoord r u = 0
      · exact .of_forall fun z h0 => (h0 hr).elim
      obtain ⟨n, h₁, h₂, h₃⟩ := hu r hr
      have hc : ContinuousAt (fun z => pointCoord r z - (n : ℝ)) x :=
        ((contDiff_pointCoord r).continuous.sub continuous_const).continuousAt
      filter_upwards [hc.abs.eventually (lt_mem_nhds h₁), hc.abs.eventually (gt_mem_nhds h₂),
        (continuousAt_const.mul hc).eventually (gt_mem_nhds h₃)] with z e₁ e₂ e₃ _
      exact ⟨n, e₁, e₂, e₃⟩
    filter_upwards [hO.mem_nhds hx, hax,
      (hcont.continuousAt (hO.mem_nhds hx)).eventually (lt_mem_nhds hup)] with z hz hzu hzup
    exact ⟨hz, hu0, fun r => hzu r (mem_planes r), hzup⟩
  obtain ⟨b₀, hb₀, hlow⟩ := exists_level_of_disjoint hac L.squares.finite_toSet hR hκ hκ1
    (C := {x | gL x = 0} ∪
      ({x | |(gL x).im| ≤ 3 / 4 * ‖gL x‖} ∩ (⋃ u, O ∩ {x | IsRimClimb L.sheets κ ζ a h x u})ᶜ))
    ((isClosed_eq hgLs.continuous continuous_const).union ((isClosed_le
      (Complex.continuous_im.comp hgLs.continuous).abs
      (continuous_const.mul hgLs.continuous.norm)).inter hgood.isClosed_compl))
    fun x hx hval hmem => by
      have h1 : ‖gL x‖ = 1 := hg.norm_eq_one _ <| by
        rw [mem_roundedPart_iff_cellValue hac hκ hκ1, latticeCoords_latticeSpace hN]
        exact ⟨hx, hval.ge⟩
      rcases hmem with (h0 : gL x = 0) | ⟨him, hnot⟩
      · simp [h0] at h1
      obtain ⟨u, hu⟩ := hlev x hx hval (by simpa [gL, h1] using him)
      refine hnot (mem_iUnion.2 ⟨u, ⟨⟨hx, fun h0 => by simp [h0] at h1⟩, ?_⟩, hu⟩)
      exact (fderiv_cellValue_collarField_pos hac hκ hκ1 hx (by rw [hval]; norm_num)).ne'
  refine ⟨b₀, hb₀, fun q hq hb => ?_⟩
  have hC := hlow q hq hb
  have h0 : gL q ≠ 0 := fun h => hC (Or.inl h)
  refine ⟨h0, fun him => ?_⟩
  have hn := norm_pos_iff.2 h0
  have him' : |(gL q).im| ≤ 3 / 4 * ‖gL q‖ := by
    have e : (unitValue (gL q)).im = ‖gL q‖⁻¹ * (gL q).im := by simp [unitValue]
    rw [e, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ hn] at him
    linarith
  by_contra hne
  exact hC (Or.inr ⟨him', fun hmem => hne ((mem_iUnion.1 hmem).imp fun u hu => hu.2)⟩)

/-- An axis off the middles and the planes, at a point where the sign is not that of the face. -/
theorem exists_axis_of_near {a δ : ℝ} (hδ : δ < 1 / 4) {o₀ : Octant} {f : Octant × Plane}
    {y : Space} (hy : y ∈ faceBox N v f.1 f.2)
    (h58 : ∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8)
    (hoff : ∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
      y ∉ faceBox N v h.1 h.2)
    (hnear : ¬∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
      ∀ z ∈ faceBox N v h.1 h.2, ∃ q, δ < |y (axisIndex q) - z (axisIndex q)| * N) :
    ∃ r, r ≠ f.2 ∧ ∃ n : ℤ, 0 < |y (axisIndex r) * N - n| ∧
      |y (axisIndex r) * N - n| < 1 / 2 := by
  push Not at hnear
  obtain ⟨h, hh, hha, z, hz, hd⟩ := hnear
  by_contra hnot
  have key : ∀ r, y (axisIndex r) * N - normalCoord r v = 0 ∨
      |y (axisIndex r) * N - normalCoord r v| = 1 / 2 := fun r => by
    rcases eq_or_ne r f.2 with rfl | hr
    · exact .inl (sub_eq_zero.2 hy.2)
    set t := y (axisIndex r) * N - normalCoord r v with ht
    by_contra hne
    rw [not_or] at hne
    rcases lt_or_gt_of_ne hne.2 with hlt | hgt
    · exact hnot ⟨r, hr, normalCoord r v, abs_pos.2 hne.1, hlt⟩
    · rcases lt_or_gt_of_ne hne.1 with hs | hs
      · rw [abs_of_neg hs] at hgt
        have := (abs_le.1 (h58 r)).1
        refine hnot ⟨r, hr, normalCoord r v - 1, ?_, ?_⟩ <;> push_cast <;>
          rw [abs_of_pos (by linarith)] <;> linarith
      · rw [abs_of_pos hs] at hgt
        have := (abs_le.1 (h58 r)).2
        refine hnot ⟨r, hr, normalCoord r v + 1, ?_, ?_⟩ <;> push_cast <;>
          rw [abs_of_neg (by linarith)] <;> linarith
  have hclose : ∀ q, |y (axisIndex q) * N - z (axisIndex q) * N| ≤ δ := fun q => by
    rw [← sub_mul, abs_mul, Nat.abs_cast]
    exact hd q
  refine hoff h hh hha ⟨fun q => ?_, ?_⟩
  · have h₁ := hz.1 q
    obtain ⟨h₂, h₃⟩ := abs_le.1 (hclose q)
    rcases key q with h0 | h0
    · simp only [h0]
      cases h.1.side q <;> simp
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h0 with e | e <;>
        cases hs : h.1.side q <;> simp [hs, e] at h₁ ⊢ <;>
          first | (constructor <;> linarith) | linarith
  · rcases key h.2 with h0 | h0
    · exact sub_eq_zero.1 h0
    · have := hclose h.2
      rw [hz.2] at this
      linarith

/-- **The ascent of an extended sheet.**  If a carried sheet is in the band of the balance where
its imaginary part is at most three quarters and rises along the tangents of the level with the
balance, extensions from levels high enough have an ascent into each face of the sign `-a`. -/
theorem exists_rimAscent {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ∃ c < (1 : ℝ), ∀ δ > 0, ∃ Lam : ℝ, ∀ {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex}
      {P : Piece SphereThree} {φ : SphereThree → ℂ}
      {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ},
      0 < N → L.IsRegular → κ ≤ 1 / 16 → IsCarriedSheet N κ L c₀ P φ e g →
      (∀ y ∈ frontier (roundedPart N κ L.sheets c₀), |(g y).im| ≤ 3 / 4 →
        -1 + δ ≤ a * signBalance N κ L y ∧ a * signBalance N κ L y < -c ∧
          ∀ w, fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 →
            0 < a * fderiv ℝ (signBalance N κ L) y w →
            ‖w‖ ≤ Lam * (a * fderiv ℝ (signBalance N κ L) y w) →
              0 < a * fderiv ℝ (fun z => (g z).im) y w) →
      ∃ b₀ < (15 / 16 : ℝ), ∀ (b : ℝ) (g' : Space → ℂ), b₀ ≤ b → 7 / 8 < b → b < 15 / 16 →
        (∃ (r : Space → ℝ × ℝ × ℝ) (c' : ℝ), ContDiffOn ℝ ∞ r (openRegion N L.sheets c₀) ∧
          (∀ y ∈ openRegion N L.sheets c₀,
            sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ b →
              cellValue L.sheets κ (r y) = c') ∧
          ∀ y ∈ openRegion N L.sheets c₀,
          sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
            ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
              (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
                ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
              b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
              ∀ z, latticeCoords N z = γ τ → g' y = unitValue (g z)) →
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g' G → ∀ f ∈ sectorFaces L.sheets v o₀,
            faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ y ∈ faceBox N v f.1 f.2,
              (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
                (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
                  ∀ z ∈ faceBox N v h.1 h.2,
                    ∃ q, κ / 2 < |y (axisIndex q) - z (axisIndex q)| * N) →
                a * (G y).im ≤ -(3 / 4)) →
        ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g' G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
            ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
              ∀ y ∈ faceBox N v f.1 f.2,
                (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
                -(3 / 4) ≤ a * (G y).im →
                (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
                  y ∉ faceBox N v h.1 h.2) →
                ∃ u : Space, u (axisIndex f.2) = 0 ∧
                  (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
                    0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
                  0 < fderiv ℝ W₀ y u ∧
                  (|(G y).im| ≤ 3 / 4 → 0 < a * fderiv ℝ (fun z => (G z).im) y u) := by
  obtain ⟨ζ, hζ, hζ', hstep⟩ := exists_lt_step (r := 1 - 1 / 128) (by norm_num)
  obtain ⟨c, hc, hlevel⟩ := exists_rimClimb_level ha hζ'
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨Lam, hlevel⟩ := hlevel δ hδ
  refine ⟨Lam, fun {N κ L c₀ P φ e g} hN hreg hκ₁ hg htwin => ?_⟩
  obtain ⟨b₀, hb₀, hband⟩ := hg.exists_rimClimb_band hreg hN (hlevel hN hreg hg htwin)
  refine ⟨b₀, hb₀, fun b g' hb h78 hb15 hcurve hopp => ?_⟩
  obtain ⟨r, c', hr, hlev, hcurve⟩ := hcurve
  have hac := hreg.acute
  have hκ := hg.model.pos
  have hR : ∀ s : Square, s ∉ L.sheets → (s.cubeOn true ∈ {c | SameRegion L.sheets c₀ c} ↔
      s.cubeOn false ∈ {c | SameRegion L.sheets c₀ c}) := fun s hs =>
    ⟨fun h => Relation.ReflTransGen.tail h ⟨s, hs, true, rfl, rfl⟩,
      fun h => Relation.ReflTransGen.tail h ⟨s, hs, false, rfl, rfl⟩⟩
  set U := openCells L.sheets {c | SameRegion L.sheets c₀ c}
  set gL := fun x => g (latticeSpace N x)
  have hopen : ∀ x ∈ U, latticeSpace N x ∈ openRegion N L.sheets c₀ := fun x hx => by
    rwa [openRegion_eq hac, mem_preimage, latticeCoords_latticeSpace hN]
  have hcell : ∀ x, sectorValue N κ L.sheets (vertexNear N (latticeSpace N x))
      (octantOf N (latticeSpace N x)) (latticeSpace N x) = cellValue L.sheets κ x := fun x => by
    conv_rhs => rw [← latticeCoords_latticeSpace hN x]
    rfl
  have hlines : ∀ x ∈ U, cellValue L.sheets κ x ≤ b → ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ),
      0 ≤ τ ∧ γ 0 = x ∧ γ τ = r (latticeSpace N x) ∧
        (∀ t ∈ Icc 0 τ, γ t ∈ U ∧
          ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
        b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
        g' (latticeSpace N x) = unitValue (gL (γ τ)) := fun x hx hle => by
    obtain ⟨τ, γ, hτ, hγ₀, hγτ, hγ, hlo, hhi, hval⟩ :=
      hcurve _ (hopen x hx) (by rw [hcell]; exact hle.trans hb15.le)
    exact ⟨τ, γ, hτ, hγ₀.trans (latticeCoords_latticeSpace hN x), hγτ, hγ, hlo, hhi,
      hval _ (latticeCoords_latticeSpace hN _)⟩
  refine ⟨fun z => ∑ q ∈ planes, Real.cos (2 * Real.pi * (z (axisIndex q) * N)),
    fun v o₀ ho₀ G hG => ⟨_, ⟨ContDiff.sum fun q _ => Real.contDiff_cos.comp (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (axisIndex q)).contDiff.mul contDiff_const)),
        fun z _ => rfl⟩, fun f hf hfa y hy h58 hlow hoff => ?_⟩⟩
  -- a step of coordinates off the planes, towards them
  have hstep' : ∀ u : ℝ × ℝ × ℝ, u ≠ 0 → pointCoord f.2 u = 0 →
      (∀ q, pointCoord q u ≠ 0 → ∃ n : ℤ, |y (axisIndex q) * N - n| < 1 / 2 ∧
        pointCoord q u * (y (axisIndex q) * N - n) < 0) →
      latticeSpace N u (axisIndex f.2) = 0 ∧
        (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
          0 ≤ sideSgn (f.1.side q) * latticeSpace N u (axisIndex q)) ∧
        0 < fderiv ℝ (fun z : Space => ∑ q ∈ planes,
          Real.cos (2 * Real.pi * (z (axisIndex q) * N))) y (latticeSpace N u) :=
    fun u hu0 huf hu => by
    refine ⟨by rw [latticeSpace_apply, huf, zero_div], fun q _ hq => ?_,
      fderiv_potential_pos hN hu0 hu⟩
    have h0 : pointCoord q u = 0 := by
      by_contra hne
      obtain ⟨n, hn, hneg⟩ := hu q hne
      rw [hq] at hn hneg
      have hz : normalCoord q v - n = 0 := by
        have h' : |((normalCoord q v - n : ℤ) : ℝ)| < 1 := by push_cast; linarith
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h')
      rw [show (normalCoord q v : ℝ) - n = ((normalCoord q v - n : ℤ) : ℝ) by push_cast; rfl,
        hz, Int.cast_zero, mul_zero] at hneg
      exact lt_irrefl _ hneg
    rw [latticeSpace_apply, h0, zero_div, mul_zero]
  obtain ⟨hfs, hfe⟩ := mem_sectorFaces.1 hf
  by_cases him : |(G y).im| ≤ 3 / 4
  · -- near the rim: the climb at the end
    obtain ⟨T, hT, hTs⟩ := exists_latticeEquiv (N := N) hN
    have hTsymm : ∀ x, T.symm x = latticeSpace N x := fun x => T.injective <| by
      rw [T.apply_symm_apply, hT, latticeCoords_latticeSpace hN]
    have hyL : pointCoord f.2 (latticeCoords N y) = normalCoord f.2 v := by
      rw [pointCoord_latticeCoords, hy.2]
    set yL := latticeCoords N y
    have hyo : octantCube v f.1 ∈ cubesAt yL := mem_octantBox_iff.1 hy.1
    have hfR := mem_of_sameSector hR hfs ho₀
    have hh : ∀ x ∈ U, cellValue L.sheets κ x ∈ Icc b₀ (15 / 16) →
        ContDiffAt ℝ ∞ (fun x => unitValue (gL x)) x := fun x hx hxc =>
      (contDiffOn_unitValue (hg.contDiff.comp contDiff_latticeSpace).contDiffOn fun _ h => h
        ).contDiffAt ((isOpen_ne_fun (hg.contDiff.comp contDiff_latticeSpace).continuous
          continuous_const).mem_nhds (hband x hx hxc).1)
    obtain ⟨x₀, hx₀, hx₀b⟩ : ∃ x ∈ U, cellValue L.sheets κ x ≤ b := by
      by_contra! hnone
      obtain ⟨q, -, hq0, -⟩ := exists_rimEnd (sheets := L.sheets) (h := fun _ => (0 : ℂ))
        (G := fun x => G (latticeSpace N x)) (r := id) (b := b) (c := 0) hac
        L.squares.finite_toSet hR hκ hκ₁ h78 contDiffOn_id
        (fun x hx hle => absurd hle (hnone x hx).not_ge)
        (fun x hx hle => absurd hle (hnone x hx).not_ge) (fun _ _ _ => contDiffAt_const)
        (hG.1.comp contDiff_latticeSpace) hfR hfe hyo hyL
        (fun x hx _ hle => absurd hle (hnone x hx).not_ge)
      linarith [eighth_le_cellValue (sheets := L.sheets) (p := q) hκ]
    have hc' : c' ∈ Icc b₀ (15 / 16) := by
      obtain ⟨τ, γ, -, -, hγτ, -, hlo, hhi, -⟩ := hlines x₀ hx₀ hx₀b
      have h' := hlev _ (hopen x₀ hx₀) (by rwa [hcell])
      rw [hγτ, h'] at hlo hhi
      exact ⟨hb.trans hlo, hhi⟩
    obtain ⟨q, hqU, hqc, hqy, -, hGy, hdG⟩ :=
      exists_rimEnd (sheets := L.sheets) (h := fun x => unitValue (gL x))
        (G := fun x => G (latticeSpace N x)) (r := fun x => r (latticeSpace N x)) (b := b)
        (c := c') hac L.squares.finite_toSet hR hκ hκ₁ h78
        (hr.comp contDiff_latticeSpace.contDiffOn fun x hx => hopen x hx)
        (fun x hx hle => hlev _ (hopen x hx) (by rwa [hcell]))
        (fun x hx hle => by
          obtain ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hlines x hx hle
          exact ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆⟩)
        (fun x hx hxc => hh x hx (hxc ▸ hc')) (hG.1.comp contDiff_latticeSpace) hfR hfe hyo hyL
        (fun x hx hxo hle => by
          obtain ⟨τ, γ, -, -, hγτ, -, -, -, hval⟩ := hlines x hx hle
          rw [hG.2 ⟨by rw [sectorBox_eq, mem_preimage, latticeCoords_latticeSpace hN]
                       exact ⟨_, ⟨f.1, hfs, rfl⟩, hxo⟩, hopen x hx⟩, hval, hγτ])
    have hqband : cellValue L.sheets κ q ∈ Icc b₀ (15 / 16) := hqc ▸ hc'
    have hyy : latticeSpace N yL = y := latticeSpace_latticeCoords hN y
    obtain ⟨u, hu0, hu, hup⟩ := (hband q hqU hqband).2 (by
      rw [← hGy]
      show |(G (latticeSpace N yL)).im| ≤ 3 / 4
      rwa [hyy])
    -- the coordinates of the point keep the sides of those of the end
    have hclose : ∀ p, pointCoord p u ≠ 0 → ∃ n : ℤ, |y (axisIndex p) * N - n| < κ / 2 ∧
        pointCoord p u * (y (axisIndex p) * N - n) < 0 := fun p hp => by
      obtain ⟨n, h₁, h₂, h₃⟩ := hu p hp
      have hm := (hqy p).2 ζ hζ.le hζ' hstep
      rw [pointCoord_latticeCoords] at hm
      obtain ⟨hm₁, hm₂⟩ := abs_le.1 hm
      obtain ⟨h₂₁, h₂₂⟩ := abs_lt.1 h₂
      have hζκ : ζ * κ ≤ κ / 4 := by nlinarith
      refine ⟨n, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
      rcases lt_or_gt_of_ne hp with h | h
      · have ht : 0 < pointCoord p q - n := by nlinarith
        rw [abs_of_pos ht] at h₁
        exact mul_neg_of_neg_of_pos h (by linarith)
      · have ht : pointCoord p q - n < 0 := by nlinarith
        rw [abs_of_neg ht] at h₁
        exact mul_neg_of_pos_of_neg h (by linarith)
    obtain ⟨h₁, h₂, h₃⟩ := hstep' u hu0 (by
        by_contra hne
        obtain ⟨n, hn, hneg⟩ := hclose f.2 hne
        rw [hy.2] at hn hneg
        have hz : normalCoord f.2 v - n = 0 := by
          have h' : |((normalCoord f.2 v - n : ℤ) : ℝ)| < 1 := by push_cast; linarith
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast h')
        rw [show (normalCoord f.2 v : ℝ) - n = ((normalCoord f.2 v - n : ℤ) : ℝ) by
          push_cast; rfl, hz, Int.cast_zero, mul_zero] at hneg
        exact lt_irrefl _ hneg)
      fun p hp => (hclose p hp).imp fun n hn => ⟨hn.1.trans (by linarith), hn.2⟩
    refine ⟨latticeSpace N u, h₁, h₂, h₃, fun _ => ?_⟩
    have hd := hdG u fun p hp => (hclose p hp).imp fun n hn => by
      rw [pointCoord_latticeCoords]
      linarith [hn.1]
    have hGd : DifferentiableAt ℝ G y := hG.1.differentiable (by simp) y
    have hGL : fderiv ℝ (fun x => G (latticeSpace N x)) yL u =
        fderiv ℝ G y (latticeSpace N u) := by
      rw [show (fun x => G (latticeSpace N x)) = G ∘ T.symm from funext fun x => by
        rw [Function.comp_apply, hTsymm], T.symm.comp_right_fderiv,
        ContinuousLinearMap.comp_apply, hTsymm, hyy, ← hTsymm]
      rfl
    have hGim : fderiv ℝ (fun z => (G z).im) y = Complex.imCLM.comp (fderiv ℝ G y) :=
      (Complex.imCLM.hasFDerivAt.comp y hGd.hasFDerivAt).fderiv
    have hhim : fderiv ℝ (fun x => (unitValue (gL x)).im) q =
        Complex.imCLM.comp (fderiv ℝ (fun x => unitValue (gL x)) q) :=
      (Complex.imCLM.hasFDerivAt.comp q
        ((hh q hqU hqband).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hGim, ContinuousLinearMap.comp_apply, ← hGL, hd]
    rw [hhim, ContinuousLinearMap.comp_apply] at hup
    exact hup
  · -- elsewhere: any axis off the planes and the middles
    have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> simp
    obtain ⟨q, hqf, n, hn₀, hn⟩ := exists_axis_of_near (a := a) (δ := κ / 2) (o₀ := o₀)
      (by linarith) hy h58 hoff fun hfar => by
        have h := hopp v o₀ ho₀ G hG f hf hfa y hy h58 hfar
        refine him ?_
        rw [← one_mul |(G y).im|, ← ha1, ← abs_mul, abs_le]
        constructor <;> linarith
    set u : ℝ × ℝ × ℝ := ofCoord fun p => if p = q then -(y (axisIndex q) * N - n) else 0 with hu
    have huq : pointCoord q u = -(y (axisIndex q) * N - n) := by
      rw [hu, pointCoord_ofCoord, if_pos rfl]
    obtain ⟨h₁, h₂, h₃⟩ := hstep' u (fun h0 => by
        rw [h0] at huq
        exact abs_pos.1 hn₀ (by
          have : pointCoord q (0 : ℝ × ℝ × ℝ) = 0 := by cases q <;> rfl
          linarith))
      (by rw [hu, pointCoord_ofCoord, if_neg hqf.symm]) fun p hp => by
        rw [hu, pointCoord_ofCoord] at hp ⊢
        obtain rfl : p = q := by by_contra hne; exact hp (if_neg hne)
        refine ⟨n, hn, ?_⟩
        rw [if_pos rfl, neg_mul]
        exact neg_neg_of_pos (mul_self_pos.2 (abs_pos.1 hn₀))
    exact ⟨latticeSpace N u, h₁, h₂, h₃, fun h => absurd h him⟩

end FloerLinks.Lattice

end
