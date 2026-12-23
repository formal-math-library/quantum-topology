/-
Coordinates on the part of the column level off the axis.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Regions

/-!
# Coordinates on the column level

A point of the level over both columns whose first coordinate is not zero comes, under the surgery
map, from one point of the sphere: that over a point of the open disc off the centres, with a
phase.  Phase and point are coordinates there.  In them the walls are the parts of the rows left
and right of the holes.

## Main definitions

* `HandleCalculus.Calculus.planeDomain`, `HandleCalculus.Calculus.planePush`,
  `HandleCalculus.Calculus.planePoint`.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.bijective_mfderiv_planePoint`,
  `HandleCalculus.Calculus.IsColumnLevel.exists_planePoint_eq`,
  `HandleCalculus.Calculus.IsColumnLevel.mem_leftWall_planePoint_iff`.
-/

noncomputable section

open Set Metric Function Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

/-- The open disc off the centres. -/
def planeDomain (k : ℕ) : Set ℂ := {w | ‖w‖ < 1 / 2 ∧ ∀ i, w ≠ pairCentre k i}

/-- The surgery map seen in the plane. -/
def planePush (k : ℕ) (α : ℝ → ℝ) : ℂ → ℂ := holePush α (pairCentre k)

/-- The point of the sphere with the phase `p.1` over the point `p.2` of the disc. -/
def planePoint (A : E4 ≃ₗᵢ[ℝ] E4) (p : ℝ × ℂ) : SphereThree :=
  if h : ‖(2 : ℝ) • p.2‖ ≤ 1 then
    ⟨A (join (√(1 - ‖(2 : ℝ) • p.2‖ ^ 2) • (Circle.exp p.1 : ℂ)) ((2 : ℝ) • p.2)),
      mem_sphere_zero_iff_norm.2 (by
        rw [A.norm_map, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          Kirby.Straightening.norm_sq_join, norm_smul _ (Circle.exp p.1 : ℂ), Circle.norm_coe,
          mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
        · ring
        · nlinarith [norm_nonneg ((2 : ℝ) • p.2)])⟩
  else SphereThree.northPole

/-- The radius of the circle over a point of the disc. -/
def fibreRadius (w : ℂ) : ℝ := √(1 - ‖(2 : ℝ) • w‖ ^ 2) / 2

/-- The point of the sphere of radius one half in coordinates. -/
def planeLift (p : ℝ × ℂ) : E4 := join (fibreRadius p.2 • (Circle.exp p.1 : ℂ)) p.2

/-- The domain is open. -/
theorem isOpen_planeDomain (k : ℕ) : IsOpen (planeDomain k) := by
  simp only [planeDomain, ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_ne)

/-- Points of the domain are seen at twice their size in the unit disc. -/
theorem norm_two_smul_lt {w : ℂ} (hw : w ∈ planeDomain k) : ‖(2 : ℝ) • w‖ < 1 := by
  rw [norm_smul, Real.norm_ofNat]
  linarith [hw.1]

/-- The circle over a point of the domain is not a point. -/
theorem fibreRadius_pos {w : ℂ} (hw : w ∈ planeDomain k) : 0 < fibreRadius w := by
  have := norm_two_smul_lt hw
  exact div_pos (Real.sqrt_pos.2 (by nlinarith [norm_nonneg ((2 : ℝ) • w)])) two_pos

/-- The radius is smooth on the domain. -/
theorem contDiffAt_fibreRadius {w : ℂ} (hw : w ∈ planeDomain k) :
    ContDiffAt ℝ ∞ fibreRadius w := by
  refine ContDiffAt.div_const (ContDiffAt.sqrt (contDiffAt_const.sub
    ((contDiffAt_id.const_smul (2 : ℝ)).norm_sq ℝ)) ?_) _
  have := norm_two_smul_lt hw
  show 1 - ‖(2 : ℝ) • id w‖ ^ 2 ≠ 0
  rw [id]
  nlinarith [norm_nonneg ((2 : ℝ) • w)]

/-- The lift is smooth over the domain. -/
theorem contDiffAt_planeLift {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    ContDiffAt ℝ ∞ planeLift p :=
  Kirby.Straightening.contDiff_join.contDiffAt.comp p
    ((((contDiffAt_fibreRadius hp).comp p contDiffAt_snd).smul
      (Cerf.contDiff_circleExp.contDiffAt.comp p contDiffAt_fst)).prodMk contDiffAt_snd)

/-- The derivative of the lift is injective. -/
theorem injective_fderiv_planeLift {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    Injective (fderiv ℝ planeLift p) := by
  have hd := ((contDiffAt_planeLift hp).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun q => secondCoord (planeLift q))
      (ContinuousLinearMap.snd ℝ ℝ ℂ) p := by
    simp only [planeLift, Kirby.Straightening.secondCoord_join]
    exact hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q => firstCoord (planeLift q))
      (fderiv ℝ (fun q : ℝ × ℂ => fibreRadius q.2 • (Circle.exp q.1 : ℂ)) p) p := by
    simp only [planeLift, Kirby.Straightening.firstCoord_join]
    exact ((((contDiffAt_fibreRadius hp).comp p contDiffAt_snd).smul
      (Cerf.contDiff_circleExp.contDiffAt.comp p contDiffAt_fst)).differentiableAt
      (by simp)).hasFDerivAt
  have e1 := ((Kirby.Straightening.contDiff_firstCoord.differentiable (by simp)
    (planeLift p)).hasFDerivAt.comp p hd).unique h1
  have e2 := ((Kirby.Straightening.contDiff_secondCoord.differentiable (by simp)
    (planeLift p)).hasFDerivAt.comp p hd).unique h2
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv2 : v.2 = 0 := by simpa [hv] using (DFunLike.congr_fun e2 v).symm
  have hv1 := DFunLike.congr_fun e1 v
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at hv1
  have hexp : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ))
      ((Circle.exp p.1 : ℂ) * Complex.I) p.1 := by
    have h1 := ((hasDerivAt_id p.1).ofReal_comp.mul_const Complex.I).cexp
    simpa [Circle.coe_exp] using h1
  have hf := ((contDiffAt_fibreRadius hp).differentiableAt (by simp)).hasFDerivAt
  have hp' : HasFDerivAt (fun q : ℝ × ℂ => fibreRadius q.2 • (Circle.exp q.1 : ℂ)) _ p :=
    (hf.comp p hasFDerivAt_snd).smul
      (HasFDerivAt.comp (g := fun t : ℝ => (Circle.exp t : ℂ)) p hexp.hasFDerivAt hasFDerivAt_fst)
  rw [hp'.fderiv] at hv1
  obtain ⟨v1, v2⟩ := v
  obtain rfl : v2 = (0 : ℂ) := hv2
  have h1' : (fibreRadius p.2 * v1) • ((Circle.exp p.1 : ℂ) * Complex.I) = 0 := by
    simpa [mul_smul] using hv1.symm
  exact Prod.ext ((mul_eq_zero.1 ((smul_eq_zero.1 h1').resolve_right
    (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero))).resolve_left
      (fibreRadius_pos hp).ne') rfl

/-- The point in coordinates. -/
theorem symm_planePoint {p : ℝ × ℂ} (hp : ‖(2 : ℝ) • p.2‖ ≤ 1) :
    A.symm (planePoint A p).1 =
      join (√(1 - ‖(2 : ℝ) • p.2‖ ^ 2) • (Circle.exp p.1 : ℂ)) ((2 : ℝ) • p.2) := by
  rw [planePoint, dif_pos hp, A.symm_apply_apply]

/-- The point has period `2π` in the phase. -/
theorem planePoint_periodic (φ : ℝ) (w : ℂ) :
    planePoint A (φ + 2 * Real.pi, w) = planePoint A (φ, w) := by
  simp [planePoint]

/-- A point of the sphere with the coordinates of the oval chart is the point over the point of
the oval. -/
theorem eq_planePoint {ε : ℝ} {l : Fin k} {p : ℂ × ℝ} {q : SphereThree}
    (hp : ‖(2 : ℝ) • ovalPoint k ε l p.1‖ ≤ 1) (hq : q.1 = A (ovalChart k ε l p)) :
    q = planePoint A (ε * p.2, ovalPoint k ε l p.1) := by
  apply Subtype.ext
  rw [hq, planePoint, dif_pos hp]
  rfl

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- The holes form a system. -/
theorem holes : IsHoleSystem (pairCentre k) (holeRadius k ^ 2) (1 / 2) :=
  isHoleSystem_of_isCutData h.cutData

omit h in
/-- The profile of the holes. -/
theorem profile (k : ℕ) :
    IsHoleProfile (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) (holeRadius k ^ 2)
      (holeRadius k ^ 2 / 4) :=
  isHoleProfile_bump (by have := (holeRadius_mem k).1; positivity) (isCutData_pairCentre k).lt

omit h in
/-- The points over the domain are off the discs over the centres. -/
theorem join_mem_offDiscs {w : ℂ} (hw : w ∈ planeDomain k) (z : ℂ) :
    join z w ∈ offDiscs (pairCentre k) := fun i => by
  rw [Kirby.Straightening.secondCoord_join]
  exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))

/-- The points over the domain are off the circles. -/
theorem planePoint_notMem {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    planePoint A p ∉ (roundFramedLink h.circles).toLink.sphereImage := by
  intro hm
  obtain ⟨i, hi⟩ := (mem_sphereImage_roundFramedLink_iff h.circles _).1 hm
  rw [symm_planePoint (norm_two_smul_lt hp).le, Kirby.Straightening.secondCoord_join,
    unitCentre] at hi
  refine hp.2 i ((smul_right_injective ℂ (show (2 : ℝ) ≠ 0 by norm_num)) ?_)
  simpa using hi

/-- The surgery map in these coordinates. -/
theorem apply_planePoint {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    j (ψ (planePoint A p)) = holeMap (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) α
      (pairCentre k) (holeRadius k ^ 2) (1 / 2) (planeLift p) := by
  rw [h.apply _ (h.planePoint_notMem hp), symm_planePoint (norm_two_smul_lt hp).le]
  congr 1
  ext i
  fin_cases i <;> simp [planeLift, fibreRadius, join] <;> ring

/-- The second coordinate is pushed. -/
theorem secondCoord_planePoint {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    secondCoord (j (ψ (planePoint A p))) = planePush k α p.2 := by
  rw [h.apply_planePoint hp, holeMap, Kirby.Straightening.secondCoord_join, planeLift,
    Kirby.Straightening.secondCoord_join]
  rfl

/-- The phase is kept. -/
theorem firstCoord_planePoint {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    ∃ a : ℝ, 0 < a ∧ firstCoord (j (ψ (planePoint A p))) = a • (Circle.exp p.1 : ℂ) := by
  rw [h.apply_planePoint hp, holeMap, planeLift, Kirby.Straightening.secondCoord_join,
    Kirby.Straightening.firstCoord_join, Kirby.Straightening.firstCoord_join, smul_smul]
  refine ⟨_, mul_pos (Real.sqrt_pos.2 (holeFactor_pos h.holes (profile k) h.radial fun i =>
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hp.2 i))))) (fibreRadius_pos hp), rfl⟩

/-- The first coordinate does not vanish. -/
theorem firstCoord_planePoint_ne_zero {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    firstCoord (j (ψ (planePoint A p))) ≠ 0 := by
  obtain ⟨a, ha, e⟩ := h.firstCoord_planePoint hp
  rw [e]
  exact smul_ne_zero ha.ne' (Circle.coe_ne_zero _)

/-- The coordinates are one-to-one up to the period. -/
theorem planePoint_injective {p p' : ℝ × ℂ} (hp : p.2 ∈ planeDomain k)
    (hp' : p'.2 ∈ planeDomain k) (e : ψ (planePoint A p) = ψ (planePoint A p')) :
    p.2 = p'.2 ∧ ∃ z : ℤ, p.1 = p'.1 + z * (2 * Real.pi) := by
  have e' := congrArg j e
  rw [h.apply_planePoint hp, h.apply_planePoint hp'] at e'
  have e'' := holeMap_injOn h.holes (profile k) h.radial (join_mem_offDiscs hp _)
    (join_mem_offDiscs hp' _) e'
  have hw : p.2 = p'.2 := by simpa [planeLift] using congrArg secondCoord e''
  refine ⟨hw, Circle.exp_eq_exp.1 (Subtype.ext ?_)⟩
  have hz := congrArg firstCoord e''
  simp only [Kirby.Straightening.firstCoord_join, hw] at hz
  exact smul_right_injective ℂ (fibreRadius_pos hp').ne' hz

/-- The coordinates are smooth. -/
theorem contMDiffOn_planePoint :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (fun p => ψ (planePoint A p))
      (univ ×ˢ planeDomain k) := by
  have : Nonempty Y.carrier := ⟨ψ SphereThree.northPole⟩
  have hN : (columnNode k (pairCentre k)).IsRegular := isRegular_cut h.cutData
  set F : ℝ × ℂ → E4 := fun p => holeMap (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) α
      (pairCentre k) (holeRadius k ^ 2) (1 / 2) (planeLift p)
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ F (univ ×ˢ planeDomain k) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiffOn.contMDiffOn fun p hp => ContDiffAt.contDiffWithinAt ?_
    exact ContDiffAt.comp (g := holeMap (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) α
      (pairCentre k) (holeRadius k ^ 2) (1 / 2)) p (contDiffAt_holeMap h.holes (profile k) h.radial
        (join_mem_offDiscs hp.2 _)) (contDiffAt_planeLift hp.2)
  refine (h.isLevelCopy.contMDiffOn_invFun hN hF fun p hp => ?_).congr fun p hp => ?_
  · rw [show F p = j (ψ (planePoint A p)) from (h.apply_planePoint hp.2).symm,
      ← h.isLevelCopy.2.2.1]
    exact mem_range_self _
  · show ψ (planePoint A p) = invFun j (F p)
    rw [show F p = j (ψ (planePoint A p)) from (h.apply_planePoint hp.2).symm]
    exact (leftInverse_invFun h.isLevelCopy.2.1.injective _).symm

/-- The coordinates have bijective differentials. -/
theorem bijective_mfderiv_planePoint {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => ψ (planePoint A p)) p) := by
  have hU : (univ : Set ℝ) ×ˢ planeDomain k ∈ 𝓝 p :=
    (isOpen_univ.prod (isOpen_planeDomain k)).mem_nhds ⟨mem_univ _, hp⟩
  set H := holeMap (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) α (pairCentre k)
    (holeRadius k ^ 2) (1 / 2)
  refine h.isLevelCopy.bijective_mfderiv (F := H ∘ planeLift)
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])
    ((h.contMDiffOn_planePoint.contMDiffAt hU).mdifferentiableAt (by simp)) ?_ ?_
  · filter_upwards [hU] with q hq
    exact h.apply_planePoint hq.2
  have hH : HasFDerivAt H (fderiv ℝ H (planeLift p)) (planeLift p) :=
    ((contDiffAt_holeMap h.holes (profile k) h.radial
      (join_mem_offDiscs hp _)).differentiableAt (by simp)).hasFDerivAt
  have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (H ∘ planeLift) p =
      (fderiv ℝ H (planeLift p)).comp (fderiv ℝ planeLift p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (mfderiv_eq_fderiv).trans
      (hH.comp p ((contDiffAt_planeLift hp).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hm]
  exact (fderiv_holeMap_injective h.holes (profile k) h.radial (join_mem_offDiscs hp _)).comp
    (injective_fderiv_planeLift hp)

/-- Every point with nonzero first coordinate has coordinates. -/
theorem exists_planePoint_eq {y : Y.carrier} (hy : firstCoord (j y) ≠ 0) :
    ∃ p : ℝ × ℂ, p.2 ∈ planeDomain k ∧ ψ (planePoint A p) = y := by
  set μ := holeRadius k ^ 2 / 4
  set ν := holeRadius k ^ 2
  have hcut : HollowCut.cutFun (pairCentre k) μ ν (1 / 2) (j y) = 0 := by
    have : j y ∈ (columnNode k (pairCentre k)).level :=
      h.isLevelCopy.2.2.1 ▸ mem_range_self y
    exact this
  have hq : ∀ i, μ < ‖secondCoord (j y) - pairCentre k i‖ ^ 2 := fun i => by
    obtain ⟨-, hμ⟩ := h.cutData.norm_le_of_le hcut.le
    refine lt_of_le_of_ne (hμ i) fun e => hy ?_
    have hz := h.cutData.cutFun_eq (p := j y) (i := i) (e ▸ h.cutData.lt.le)
    rw [hcut, ← e, HollowCut.bump_self h.cutData.lt, sub_self, mul_zero, sub_zero] at hz
    have h1 : (j y) 0 = 0 := by nlinarith [sq_nonneg ((j y) 0), sq_nonneg ((j y) 1)]
    have h2 : (j y) 1 = 0 := by nlinarith [sq_nonneg ((j y) 0), sq_nonneg ((j y) 1)]
    simp [firstCoord, Complex.ext_iff, h1, h2]
  obtain ⟨x, hx, hxy⟩ := exists_holeMap_eq (ν := ν) (ρ := 1 / 2) h.holes (profile k) h.radial hq
  have hnorm : ‖x‖ ^ 2 = (1 / 2) ^ 2 := by
    have e := cutFun_holeMap h.holes (profile k) h.radial hx
    rw [hxy, hcut, eq_comm, mul_eq_zero] at e
    linarith [e.resolve_left (holeFactor_pos h.holes (profile k) h.radial hx).ne']
  set w := secondCoord x with hw
  have hz : firstCoord x ≠ 0 := fun h0 => hy (by
    rw [← hxy, holeMap, Kirby.Straightening.firstCoord_join, h0, smul_zero])
  have hsum := Kirby.Straightening.norm_sq_eq x
  have hlt : ‖w‖ < 1 / 2 := by
    nlinarith [pow_pos (norm_pos_iff.2 hz) 2, norm_nonneg w, hsum.symm.trans hnorm]
  have hwD : w ∈ planeDomain k := ⟨hlt, fun i e => (hx i).ne' (by simp [← hw, e])⟩
  refine ⟨(Complex.arg (firstCoord x), w), hwD, h.isLevelCopy.2.1.injective ?_⟩
  rw [h.apply_planePoint hwD, ← hxy]
  congr 1
  conv_rhs => rw [← Kirby.Straightening.join_coords x]
  rw [planeLift]
  congr 1
  have h1 : √(1 - ‖(2 : ℝ) • w‖ ^ 2) / 2 = ‖firstCoord x‖ := by
    rw [div_eq_iff (two_ne_zero' ℝ), norm_smul, Real.norm_ofNat, Real.sqrt_eq_iff_mul_self_eq
      (by nlinarith [norm_nonneg w]) (by positivity)]
    nlinarith [hsum.symm.trans hnorm]
  show fibreRadius w • (Circle.exp (firstCoord x).arg : ℂ) = firstCoord x
  rw [fibreRadius]
  rw [h1, Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

end IsColumnLevel

end HandleCalculus.Calculus

end
