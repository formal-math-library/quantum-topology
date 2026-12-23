/-
The level cut inside a hollow ball over two columns of holes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowRates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HollowLevel
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.PoleChoice

/-!
# The column level

`k` holes stand at equal distances over one vertical line left of the centre, or these and their
mirror images right of it.  The cut of the hollow ball with these holes has a level with
coordinates, and it is surgery with framings zero on the circles over the centres, the pole lying
on the right.

## Main definitions

* `HandleCalculus.Calculus.rowCentre`, `HandleCalculus.Calculus.pairCentre`: the centres.
* `HandleCalculus.Calculus.columnCut`, `HandleCalculus.Calculus.columnNode`: the cut and its node.
* `HandleCalculus.Calculus.IsColumnLevel`: a copy of the level with its surgery map.

## Main results

* `HandleCalculus.Calculus.exists_isColumnLevel`
* `HandleCalculus.Calculus.IsColumnLevel.exists_pos_smul_eq`: seen from a centre, the surgery map
  changes the second coordinate by a positive factor only.
-/

noncomputable section

open Set Metric Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k n : ℕ} {c : Fin n → ℂ}

/-- The distance of two rows. -/
def rowGap (k : ℕ) : ℝ := (4 * (k + 1 : ℝ))⁻¹

/-- The height of a row. -/
def rowHeight (k : ℕ) (l : Fin k) : ℝ := (l + 1) * rowGap k - 1 / 8

/-- The centres of the left column. -/
def rowCentre (k : ℕ) (l : Fin k) : ℂ := ⟨-(1 / 8), rowHeight k l⟩

/-- The centres of both columns, those of the left one first. -/
def pairCentre (k : ℕ) : Fin (k + k) → ℂ :=
  Fin.append (rowCentre k) fun l => ⟨1 / 8, rowHeight k l⟩

/-- The radius within which a hole changes the sphere. -/
def holeRadius (k : ℕ) : ℝ := rowGap k / 8

/-- The cut of the hollow ball with the holes at `c`, sized for `k` rows. -/
def columnCut (k : ℕ) (c : Fin n → ℂ) : E4 → ℝ :=
  cutFun c (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2)

/-- The node with this cut and without tubes. -/
def columnNode (k : ℕ) (c : Fin n → ℂ) : Cerf.Node E4 :=
  ⟨columnCut k c, 0, Fin.elim0⟩

/-- The gap is positive and at most a quarter. -/
theorem rowGap_mem (k : ℕ) : rowGap k ∈ Ioc (0 : ℝ) (1 / 4) := by
  refine ⟨by rw [rowGap]; positivity, ?_⟩
  rw [rowGap, one_div]
  exact inv_anti₀ four_pos (le_mul_of_one_le_right four_pos.le (by simp))

/-- The radius is positive and at most `1/32`. -/
theorem holeRadius_mem (k : ℕ) : holeRadius k ∈ Ioc (0 : ℝ) (1 / 32) := by
  obtain ⟨h0, h1⟩ := rowGap_mem k
  exact ⟨by rw [holeRadius]; linarith, by rw [holeRadius]; linarith⟩

/-- The rows lie within `1/8` of the axis, a gap from that bound. -/
theorem abs_rowHeight_le (l : Fin k) : |rowHeight k l| ≤ 1 / 8 - rowGap k := by
  obtain ⟨h0, -⟩ := rowGap_mem k
  have hl : (l : ℝ) + 1 ≤ k := by exact_mod_cast l.2
  have he : (k + 1 : ℝ) * rowGap k = 1 / 4 := by
    rw [rowGap]
    field_simp
  rw [abs_le, rowHeight]
  constructor <;> nlinarith

/-- Different rows are a gap apart. -/
theorem rowGap_le_abs_sub {l l' : Fin k} (h : l ≠ l') :
    rowGap k ≤ |rowHeight k l - rowHeight k l'| := by
  have h1 : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
    have : (1 : ℤ) ≤ |(l : ℤ) - l'| := Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (by
      exact_mod_cast e)))
    exact_mod_cast this
  rw [show rowHeight k l - rowHeight k l' = ((l : ℝ) - l') * rowGap k by
    simp only [rowHeight]; ring, abs_mul, abs_of_pos (rowGap_mem k).1]
  exact le_mul_of_one_le_left (rowGap_mem k).1.le h1

/-- The centres of one column and of both are rows at the abscissae `-1/8` and `1/8`. -/
theorem pairCentre_eq (i : Fin (k + k)) :
    ∃ (a : ℝ) (l : Fin k), (a = -(1 / 8) ∧ i = Fin.castAdd k l ∨ a = 1 / 8 ∧ i = Fin.natAdd k l) ∧
      pairCentre k i = ⟨a, rowHeight k l⟩ := by
  induction i using Fin.addCases with
  | left l => exact ⟨_, l, .inl ⟨rfl, rfl⟩, Fin.append_left ..⟩
  | right l => exact ⟨_, l, .inr ⟨rfl, rfl⟩, Fin.append_right ..⟩

/-- The conditions on the radii hold for such centres. -/
theorem isCutData_column (hc : ∀ i, |(c i).re| = 1 / 8 ∧ |(c i).im| ≤ 1 / 8)
    (hsep : ∀ i j, i ≠ j → rowGap k ≤ ‖c i - c j‖) :
    IsCutData c (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2) := by
  obtain ⟨h0, h1⟩ := holeRadius_mem k
  refine ⟨by linarith, by nlinarith, by nlinarith, by norm_num, by norm_num, fun i => ?_,
    fun i j hij => ?_⟩
  · rw [Real.sqrt_sq h0.le]
    linarith [Complex.norm_le_abs_re_add_abs_im (c i), (hc i).1, (hc i).2]
  · rw [Real.sqrt_sq h0.le]
    have := hsep i j hij
    have h8 : holeRadius k = rowGap k / 8 := rfl
    linarith [(rowGap_mem k).1]

/-- The left column is cut. -/
theorem isCutData_rowCentre (k : ℕ) :
    IsCutData (rowCentre k) (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)
      (1 / 2) :=
  isCutData_column (fun l => ⟨by norm_num [rowCentre],
      show |rowHeight k l| ≤ 1 / 8 by linarith [abs_rowHeight_le l, (rowGap_mem k).1]⟩)
    fun i j h => (rowGap_le_abs_sub h).trans
      (Complex.abs_im_le_norm (rowCentre k i - rowCentre k j))

/-- Both columns are cut. -/
theorem isCutData_pairCentre (k : ℕ) :
    IsCutData (pairCentre k) (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)
      (1 / 2) := by
  refine isCutData_column (fun i => ?_) fun i j h => ?_
  · obtain ⟨a, l, ha, e⟩ := pairCentre_eq i
    rw [e]
    refine ⟨?_, by linarith [abs_rowHeight_le l, (rowGap_mem k).1]⟩
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  · obtain ⟨a, l, ha, e⟩ := pairCentre_eq i
    obtain ⟨b, l', hb, e'⟩ := pairCentre_eq j
    rw [e, e']
    rcases eq_or_ne l l' with rfl | hl
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      obtain ⟨-, hgap⟩ := rowGap_mem k
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
          | exact absurd rfl h
          | (norm_num; linarith)
    · exact (rowGap_le_abs_sub hl).trans
        (Complex.abs_im_le_norm (⟨a, rowHeight k l⟩ - ⟨b, rowHeight k l'⟩))

variable {ε μ ν ρ : ℝ}

/-- The cut of a hollow ball gives a regular node without tubes. -/
theorem isRegular_cut (h : IsCutData c ε μ ν ρ) :
    (⟨cutFun c μ ν ρ, 0, Fin.elim0⟩ : Cerf.Node E4).IsRegular := by
  refine ⟨HollowCut.contDiff_cutFun.contMDiff, fun p hp h0 => ?_,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  have hD : ∀ v, fderiv ℝ (cutFun c μ ν ρ) p v = 0 := fun v => by
    rw [mfderiv_eq_fderiv] at h0
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L v) h0
  simp only [HollowModel.fderiv_cutFun (ε := ε), HollowModel.fderiv_hollowFun_none,
    HollowModel.fderiv_hollowFun_some] at hD
  have hin : ∀ z w : ℂ, ⟪p, join z w⟫ = ⟪firstCoord p, z⟫ + ⟪secondCoord p, w⟫ := fun z w => by
    simp [PiLp.inner_apply, Fin.sum_univ_four, join, firstCoord, secondCoord, Complex.inner]
    ring_nf
  have hz : firstCoord p = 0 := by
    have := hD (join (firstCoord p) 0)
    rw [hin] at this
    simp only [Kirby.Straightening.secondCoord_join, inner_zero_right, mul_zero, zero_mul,
      sub_zero, neg_zero, Finset.sum_const_zero, add_zero] at this
    simpa using this
  set w := secondCoord p
  have hp0 : (ρ ^ 2 - ‖w‖ ^ 2) * (1 - ∑ i, bump μ ν (‖w - c i‖ ^ 2)) = 0 := by
    have hp' : cutFun c μ ν ρ p = 0 := hp
    have e : p 0 ^ 2 + p 1 ^ 2 = 0 := by
      have h0 : p 0 = 0 := congrArg Complex.re hz
      have h1 : p 1 = 0 := congrArg Complex.im hz
      rw [h0, h1]
      ring
    rw [cutFun, e] at hp'
    linarith
  by_cases hnear : ∃ i, ‖w - c i‖ ^ 2 < ν
  · obtain ⟨i, hi⟩ := hnear
    have hlt : 0 < ρ ^ 2 - ‖w‖ ^ 2 := sub_pos.2
      (pow_lt_pow_left₀ (h.norm_secondCoord_lt hi.le) (norm_nonneg _) two_ne_zero)
    have hsum : ∀ f : Fin n → ℝ, (∀ j, bump μ ν (‖w - c j‖ ^ 2) = 0 → f j = 0) →
        ∑ j, f j = f i := fun f hf =>
      Finset.sum_eq_single i (fun j _ hj => hf j (h.bump_eq_zero_of_ne hi.le hj)) (by simp)
    rw [hsum _ fun _ e => e] at hp0
    have hb : bump μ ν (‖w - c i‖ ^ 2) = 1 := by
      linarith [(mul_eq_zero.1 hp0).resolve_left hlt.ne']
    have hd := hD (join 0 (w - c i))
    rw [hin, hsum _ fun _ e => e, hsum _ fun _ e => by rw [e, mul_zero, zero_mul]] at hd
    simp only [Kirby.Straightening.secondCoord_join, inner_zero_right, zero_add, hb, mul_one,
      real_inner_self_eq_norm_sq] at hd
    have hwne : 0 < ‖w - c i‖ ^ 2 := by
      refine lt_of_lt_of_le ((sq_nonneg ε).trans_lt h.sq_lt) (not_lt.1 fun hlt' => ?_)
      exact (HollowCut.one_lt_bump h.lt hlt').ne' hb
    have hr : 0 < (ν - ‖w - c i‖ ^ 2)⁻¹ ^ 2 := pow_pos (inv_pos.2 (sub_pos.2 hi)) 2
    nlinarith [mul_pos (mul_pos hlt hr) hwne]
  · simp only [not_exists, not_lt] at hnear
    have hb : ∀ i, bump μ ν (‖w - c i‖ ^ 2) = 0 := fun i => HollowCut.bump_eq_zero (hnear i)
    have hd := hD (join 0 w)
    rw [hin] at hd
    simp only [Kirby.Straightening.secondCoord_join, inner_zero_right, zero_add, hb,
      Finset.sum_const_zero, mul_zero, zero_mul, sub_zero, add_zero,
      real_inner_self_eq_norm_sq] at hd
    rw [Finset.sum_eq_zero fun i _ => hb i, sub_zero, mul_one, sub_eq_zero] at hp0
    nlinarith [pow_pos h.pos 2]

/-- The values of the cut up to one form a compact set. -/
theorem isCompact_abs_cutFun_le (h : IsCutData c ε μ ν ρ) :
    IsCompact {p : E4 | |cutFun c μ ν ρ p| ≤ 1} := by
  refine (isCompact_closedBall (0 : E4) 2).of_isClosed_subset
    (isClosed_le HollowCut.contDiff_cutFun.continuous.abs continuous_const) fun p hp => ?_
  rw [mem_closedBall_zero_iff]
  have key : ‖p‖ ^ 2 - ρ ^ 2 ≤ cutFun c μ ν ρ p := by
    by_cases hi : ∃ i, ‖secondCoord p - c i‖ ^ 2 ≤ ν
    · obtain ⟨i, hi⟩ := hi
      rw [h.cutFun_eq hi, Kirby.DottedCircle.norm_sq_eq]
      have h2 : 0 ≤ ρ ^ 2 - ‖secondCoord p‖ ^ 2 :=
        sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (h.norm_secondCoord_lt hi).le 2)
      nlinarith [mul_nonneg h2 (HollowCut.bump_nonneg (μ := μ) (ν := ν)
        (q := ‖secondCoord p - c i‖ ^ 2))]
    · simp only [not_exists, not_le] at hi
      rw [IsCutData.cutFun_eq_of_forall fun i => (hi i).le]
  have hρ : ρ ^ 2 < 1 := pow_lt_one₀ h.pos.le h.lt_one two_ne_zero
  nlinarith [abs_le.1 (show |cutFun c μ ν ρ p| ≤ 1 from hp), norm_nonneg p]

/-- The centres seen on the unit sphere. -/
def unitCentre (c : Fin n → ℂ) (i : Fin n) : ℂ := (1 / 2 : ℝ)⁻¹ • c i

/-- A copy of the level of the node over the centres `c`, and its presentation as surgery with
framings zero on the circles over them, seen from a pole on the right. -/
structure IsColumnLevel (k : ℕ) (c : Fin n → ℂ) (Y : ClosedOrientedManifold 3)
    (j : Y.carrier → E4) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier)
    (σ : Fin n → ℝ × ℂ → Y.carrier) (α β m : ℝ → ℝ) : Prop where
  /-- The conditions on the radii. -/
  cutData : IsCutData c (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2)
  /-- The copy of the level. -/
  isLevelCopy : IsLevelCopy (columnNode k c) (Manifold.Orientation.euclidean 4) Y j
  /-- The rotation keeps the orientation. -/
  det_pos : 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4)
  /-- The pole is the point `(0, 1)`. -/
  pole : A.symm SphereThree.northPole.1 = join 0 1
  /-- The change of the radii in the holes. -/
  radial : IsRadialChange (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) (holeRadius k ^ 2)
    (holeRadius k ^ 2 / 4) α β m
  /-- The circles form a system. -/
  circles : IsCircleSystem A (unitCentre c) (√(holeRadius k ^ 2) / (1 / 2))
  /-- The level is surgery on them. -/
  gluing : (roundFramedLink circles).toLink.IsSurgeryGluing Y.orientation
    (roundTube A (unitCentre c) (√(holeRadius k ^ 2) / (1 / 2))) ψ σ
  /-- The surgery map in coordinates. -/
  apply : ∀ q ∉ (roundFramedLink circles).toLink.sphereImage,
    j (ψ q) = holeMap (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) α c (holeRadius k ^ 2)
      (1 / 2) ((1 / 2 : ℝ) • A.symm q.1)

/-- One rotation serves all centres. -/
theorem exists_poleTurn : ∃ A : E4 ≃ₗᵢ[ℝ] E4, 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4) ∧
    A.symm SphereThree.northPole.1 = join 0 1 := by
  have hq : join 0 1 ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 (by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Kirby.Straightening.norm_sq_join]
    simp)
  obtain ⟨A, hA, he⟩ := exists_det_pos_apply_eq_northPole (⟨join 0 1, hq⟩ : SphereThree)
  exact ⟨A, hA, by rw [← he, A.symm_apply_apply]⟩

/-- The pole lies off the holes. -/
theorem holeRadius_sq_le_of_pole (h : IsCutData c ε μ (holeRadius k ^ 2) (1 / 2))
    {A : E4 ≃ₗᵢ[ℝ] E4} (hA : A.symm SphereThree.northPole.1 = join 0 1) (i : Fin n) :
    holeRadius k ^ 2 ≤ ‖(1 / 2 : ℝ) • poleCoord A - c i‖ ^ 2 := by
  refine pow_le_pow_left₀ (holeRadius_mem k).1.le ?_ 2
  have h1 := h.norm_add_lt i
  rw [Real.sqrt_sq (holeRadius_mem k).1.le] at h1
  have h2 : ‖(1 / 2 : ℝ) • poleCoord A‖ = 1 / 2 := by
    rw [poleCoord, hA, Kirby.Straightening.secondCoord_join]
    simp
  linarith [norm_sub_norm_le ((1 / 2 : ℝ) • poleCoord A) (c i)]

/-- The radii of the holes can be changed. -/
theorem exists_columnRadial (k : ℕ) : ∃ α β m : ℝ → ℝ,
    IsRadialChange (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) (holeRadius k ^ 2)
      (holeRadius k ^ 2 / 4) α β m :=
  (isHoleProfile_bump (by have := (holeRadius_mem k).1; positivity)
    (isCutData_rowCentre k).lt).exists_isRadialChange

/-- **Both column levels exist**, with the rotation and the change of the radii fixed in
advance. -/
theorem exists_isColumnLevel
    (h : IsCutData c (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2))
    {A : E4 ≃ₗᵢ[ℝ] E4} (hA : 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (hpole : A.symm SphereThree.northPole.1 = join 0 1) {α β m : ℝ → ℝ}
    (hα : IsRadialChange (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) (holeRadius k ^ 2)
      (holeRadius k ^ 2 / 4) α β m) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → E4) (ψ : SphereThree → Y.carrier)
      (σ : Fin n → ℝ × ℂ → Y.carrier), IsColumnLevel k c Y j A ψ σ α β m := by
  have hN : (columnNode k c).IsRegular := isRegular_cut h
  obtain ⟨Y, j, hj⟩ := exists_isLevelCopy_of_isCompact hN (isCompact_abs_cutFun_le h)
    (Manifold.Orientation.euclidean 4)
  obtain ⟨ψ, σ, hg, happ⟩ := exists_isSurgeryGluing_holeMap hN hj h (g := id)
    (injOn_id _) (fun _ _ => (Diffeomorph.refl (𝓡 4) E4 ∞).isLocalDiffeomorph _)
    (fun p _ => Manifold.Orientation.preservesAt_id _ p)
    (by rw [image_id]; rfl) (fun p _ => by rfl) hA (holeRadius_sq_le_of_pole h hpole) hα
  exact ⟨Y, j, ψ, σ, h, hj, hA, hpole, hα, _, hg, happ⟩

namespace IsColumnLevel

variable {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin n → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  (h : IsColumnLevel k c Y j A ψ σ α β m)

include h

/-- The points off the circles lie off the centres. -/
theorem ne_centre {q : SphereThree} (hq : q ∉ (roundFramedLink h.circles).toLink.sphereImage)
    (i : Fin n) : (1 / 2 : ℝ) • secondCoord (A.symm q.1) ≠ c i := fun e => hq
  ((mem_sphereImage_roundFramedLink_iff h.circles q).2
    ⟨i, by rw [unitCentre, ← e, inv_smul_smul₀ (by norm_num)]⟩)

/-- Off the holes the surgery map is the coordinate map at half the scale. -/
theorem apply_eq_self {q : SphereThree}
    (hq : ∀ i, holeRadius k ≤ ‖(1 / 2 : ℝ) • secondCoord (A.symm q.1) - c i‖) :
    j (ψ q) = (1 / 2 : ℝ) • A.symm q.1 := by
  have hsec : secondCoord ((1 / 2 : ℝ) • A.symm q.1) = (1 / 2 : ℝ) • secondCoord (A.symm q.1) := by
    apply Complex.ext <;> simp [secondCoord]
  rw [h.apply q, holeMap_eq_self (isHoleSystem_of_isCutData h.cutData) h.radial fun i => by
    rw [hsec]
    exact pow_le_pow_left₀ (holeRadius_mem k).1.le (hq i) 2]
  intro hm
  obtain ⟨i, hi⟩ := (mem_sphereImage_roundFramedLink_iff h.circles q).1 hm
  have := hq i
  rw [hi, unitCentre, smul_inv_smul₀ (by norm_num), sub_self, norm_zero] at this
  linarith [(holeRadius_mem k).1]

/-- The surgery map keeps the phase of the first coordinate. -/
theorem exists_pos_smul_firstCoord {q : SphereThree}
    (hq : q ∉ (roundFramedLink h.circles).toLink.sphereImage) :
    ∃ a : ℝ, 0 < a ∧ firstCoord (j (ψ q)) = a • firstCoord (A.symm q.1) := by
  have hc := isHoleSystem_of_isCutData h.cutData
  have hb := isHoleProfile_bump (by have := (holeRadius_mem k).1; positivity) h.cutData.lt
  have hsec : secondCoord ((1 / 2 : ℝ) • A.symm q.1) = (1 / 2 : ℝ) • secondCoord (A.symm q.1) := by
    apply Complex.ext <;> simp [secondCoord]
  refine ⟨_ * (1 / 2), mul_pos (Real.sqrt_pos.2 (holeFactor_pos hc hb h.radial
    (w := secondCoord ((1 / 2 : ℝ) • A.symm q.1)) fun i => ?_)) (by norm_num), ?_⟩
  · exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hsec ▸ h.ne_centre hq i)))
  · rw [h.apply q hq, holeMap, Kirby.Straightening.firstCoord_join, mul_smul]
    congr 1
    apply Complex.ext <;> simp [firstCoord]

/-- Seen from a centre next to which the point lies, or from any if there is none, the surgery map
changes the second coordinate by a positive factor only. -/
theorem exists_pos_smul_eq {q : SphereThree}
    (hq : q ∉ (roundFramedLink h.circles).toLink.sphereImage) {i : Fin n}
    (hi : ∀ l, l ≠ i → holeRadius k ≤ ‖(1 / 2 : ℝ) • secondCoord (A.symm q.1) - c l‖) :
    ∃ a : ℝ, 0 < a ∧
      secondCoord (j (ψ q)) - c i = a • ((1 / 2 : ℝ) • secondCoord (A.symm q.1) - c i) := by
  have hc := isHoleSystem_of_isCutData h.cutData
  have hsec : secondCoord ((1 / 2 : ℝ) • A.symm q.1) = (1 / 2 : ℝ) • secondCoord (A.symm q.1) := by
    apply Complex.ext <;> simp [secondCoord]
  set w := (1 / 2 : ℝ) • secondCoord (A.symm q.1)
  have hpos : 0 < ‖w - c i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (h.ne_centre hq i)))
  refine ⟨√(α (‖w - c i‖ ^ 2) / ‖w - c i‖ ^ 2), Real.sqrt_pos.2 (div_pos ?_ hpos), ?_⟩
  · have h0 := (holeRadius_mem k).1
    have := h.radial.strictMono hpos
    rw [h.radial.map_zero] at this
    exact (by positivity : 0 < holeRadius k ^ 2 / 4).trans this
  · rw [h.apply q hq, holeMap, Kirby.Straightening.secondCoord_join, hsec,
      hc.holePush_eq h.radial.eq_self fun l hl => pow_le_pow_left₀ (holeRadius_mem k).1.le
        (hi l hl) 2, add_sub_cancel_left]

end IsColumnLevel

end HandleCalculus.Calculus

end
