/-
Explicit maps for the genus zero decomposition of the four-sphere.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.PointTubularMaps
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Trisection.SphereTrisection
import Canon.Lemmas.Trisection.TorusDiagram

/-!
# Maps for the genus zero trisection of the 4-sphere

Charts of the 4-sphere along the equatorial 2-sphere in which the three pieces
`Trisection.SphereTrisection.piece c` are sectors, the maps of the 4-ball onto the pieces in these
charts, and the maps of the 3-ball onto their common faces.
-/

open Set Metric Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.SphereExample

open Trisection.SphereTrisection

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The splitting `x ↦ ((x₀, x₁), (x₂, x₃))` of four-space. -/
def split : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, (𝓡 2).prod (𝓡 2)⟯
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) where
  toFun x := (!₂[x 0, x 1], !₂[x 2, x 3])
  invFun q := !₂[q.1 0, q.1 1, q.2 0, q.2 1]
  left_inv x := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  right_inv q := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
  contMDiff_toFun := by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        (!₂[x 2, x 3] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact h1.contMDiff.prodMk h2.contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        (!₂[v.1 0, v.1 1, v.2 0, v.2 1] : EuclideanSpace ℝ (Fin 4)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

theorem split_apply (x : EuclideanSpace ℝ (Fin 4)) :
    split x = (!₂[x 0, x 1], !₂[x 2, x 3]) := rfl

/-- The chart of the 2-sphere centred at `p` whose image is all but the antipode. -/
def centred (p : S2) : EuclideanSpace ℝ (Fin 2) → S2 := (stereographic' 2 (-p)).symm

theorem centred_zero (p : S2) : centred p 0 = p := by
  have h : p ∈ (stereographic' 2 (-p)).source := by
    simpa [stereographic'_source] using ne_neg_of_mem_unit_sphere ℝ p
  rw [centred, ← Manifold.PointTubularMaps.stereographic'_neg_self (n := 2) p,
    (stereographic' 2 (-p)).left_inv h]

theorem isLocalDiffeomorph_centred (p : S2) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (centred p) := fun _ =>
  Manifold.isLocalDiffeomorphAt_chart_symm (Manifold.stereographic'_mem_maximalAtlas _)
    (by simp)

theorem injective_centred (p : S2) : Function.Injective (centred p) := fun x y h =>
  (stereographic' 2 (-p)).symm.injOn (by simp) (by simp) h

/-- The chart of the sphere at the point `(p, 0)` of the surface. -/
def chart (p : S2) (x : EuclideanSpace ℝ (Fin 4)) : S4 :=
  tube (centred p (split x).1, (split x).2)

/-- The chart of the ball at the point over `(p, 0)`. -/
def halfChart (p : S2) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  halfTube (centred p (split x).1, (split x).2)

theorem isLocalDiffeomorph_prodCentred (p : S2) :
    IsLocalDiffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞
      fun x => (centred p (split x).1, (split x).2) := fun x =>
  IsLocalDiffeomorphAt.comp ((𝓡 2).prod (𝓡 2)) (S2 × EuclideanSpace ℝ (Fin 2))
    (split.isLocalDiffeomorph x)
    (IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorph_centred p _)
      ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph _))

theorem injective_prodCentred (p : S2) :
    Function.Injective fun x => (centred p (split x).1, (split x).2) := fun x y h => by
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
  exact split.injective (Prod.ext (injective_centred p h1) h2)

theorem isLocalDiffeomorph_chart (p : S2) : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (chart p) :=
  fun x => IsLocalDiffeomorphAt.comp (𝓡 4) S4 (isLocalDiffeomorph_prodCentred p x)
    (isLocalDiffeomorph_tube _)

theorem isOpenEmbedding_chart (p : S2) : IsOpenEmbedding (chart p) :=
  (isLocalDiffeomorph_chart p).isLocalHomeomorph.isOpenEmbedding_of_injective
    (isOpenEmbedding_tube.injective.comp (injective_prodCentred p))

theorem isLocalDiffeomorph_halfChart (p : S2) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (halfChart p) :=
  fun x => IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4))
    (isLocalDiffeomorph_prodCentred p x) (isLocalDiffeomorph_halfTube _)

theorem isOpenEmbedding_halfChart (p : S2) : IsOpenEmbedding (halfChart p) :=
  (isLocalDiffeomorph_halfChart p).isLocalHomeomorph.isOpenEmbedding_of_injective
    (injective_halfTube.comp (injective_prodCentred p))

theorem chart_preimage (p : S2) (c : Fin 3) :
    chart p ⁻¹' piece c = {x | !₂[x 2, x 3] ∈ Trisection.sector c} := by
  ext x
  simp only [mem_preimage, piece, chart, planePoint_tube]
  exact smul_mem_sector (inv_pos.2 (sqrt_pos' _)) c _

theorem mem_iInter_piece_iff (q : S4) : q ∈ ⋂ c, piece c ↔ planePoint q = 0 := by
  rw [← mem_sector_inter_iff, mem_iInter]
  simp only [piece, mem_preimage, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rfl

theorem ballMap_halfChart (c : Fin 3) (p : S2) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 ≤ x 3) :
    ballMap c (halfChart p x) = chart p !₂[x 0, x 1,
      ‖(⟨x 2, x 3⟩ : ℂ)‖ * Real.cos (2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3),
      ‖(⟨x 2, x 3⟩ : ℂ)‖ * Real.sin (2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3)] := by
  set z : ℂ := ⟨x 2, x 3⟩ with hzdef
  have h2 : (split x).2 = Trisection.polar ‖z‖ z.arg := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [split_apply, Trisection.polar, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
        hzdef]
  set α := 2 * π * (c : ℝ) / 3 + 2 * z.arg / 3
  have e : split !₂[x 0, x 1, ‖z‖ * Real.cos α, ‖z‖ * Real.sin α] =
      ((split x).1, Trisection.polar ‖z‖ α) := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
      simp [split_apply, Trisection.polar]
  simp only [halfChart, chart, e, h2]
  exact ballMap_halfTube c _ (norm_nonneg _) (Complex.arg_nonneg_iff.2 hx) (Complex.arg_le_pi _)

theorem halfChart_preimage (p : S2) :
    halfChart p ⁻¹' closedBall 0 1 = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} := by
  ext x
  simp only [mem_preimage, mem_closedBall_zero_iff, halfChart, mem_ofPred_eq]
  rw [← (cap_four_nonneg_iff _).1, cap_halfTube]
  simp only [tube, tubeVal, split_apply]
  simp
  constructor
  · exact fun h => (mul_nonneg_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))).1 h
  · exact fun h => mul_nonneg (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).le h

theorem halfChart_zero (p : S2) : halfChart p 0 = halfTube (p, 0) := by
  have e : split 0 = ((0, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp [split_apply])
      (PiLp.ext fun i => by fin_cases i <;> simp [split_apply])
  simp only [halfChart, e, centred_zero]

theorem diff_preimage_subset (c : Fin 3) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ ballMap c ⁻¹' (⋂ c', piece c') ⊆
      closedBall 0 1 \ halfTube '' (univ ×ˢ {0}) := by
  rintro q ⟨hq, hn⟩
  refine ⟨hq, ?_⟩
  rintro ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
  rw [mem_singleton_iff] at hw
  subst hw
  refine hn ?_
  rw [mem_preimage, mem_iInter_piece_iff, planePoint_eq_zero_iff]
  refine ⟨x, ?_⟩
  have h := ballMap_halfTube c x le_rfl le_rfl Real.pi_pos.le
  have e : ∀ t, Trisection.polar 0 t = 0 := fun t =>
    PiLp.ext fun i => by fin_cases i <;> simp [Trisection.polar]
  rw [e, e] at h
  exact h.symm

theorem continuousOn_ballMap (c : Fin 3) : ContinuousOn (ballMap c) (closedBall 0 1) := by
  intro q hq
  rw [mem_closedBall_zero_iff] at hq
  exact (ContinuousAt.comp
    (g := twist (Trisection.SectorOpening.opening (middle c))
      (Trisection.SectorOpening.norm_opening _)) (f := cap) (x := q)
    (continuousAt_twist _ (Trisection.SectorOpening.continuousAt_opening _
      (show 0 ≤ (planePart (cap q)).im from (cap_four_nonneg_iff q).1.2 hq)))
    contMDiff_cap.continuous.continuousAt).continuousWithinAt

theorem exists_eq_halfTube_zero {c : Fin 3} {q : EuclideanSpace ℝ (Fin 4)}
    (hS : ballMap c q ∈ ⋂ c', piece c') : ∃ y, q = halfTube (y, 0) := by
  have hz : planePart (cap q) = 0 := by
    rw [mem_iInter_piece_iff, planePoint, ballMap, planePart_twist] at hS
    have e : Trisection.SectorOpening.opening (middle c) (planePart (cap q)) = 0 :=
      Complex.ext (by simpa [plane] using congrArg (fun v => v.ofLp 0) hS)
        (by simpa [plane] using congrArg (fun v => v.ofLp 1) hS)
    rwa [← norm_eq_zero, Trisection.SectorOpening.norm_opening, norm_eq_zero] at e
  by_contra h
  push Not at h
  refine planePart_ne_zero (q := q) ?_ hz
  rintro ⟨⟨x, w⟩, ⟨-, hw⟩, e⟩
  rw [mem_singleton_iff] at hw
  exact h x (by simp only at hw; rw [← e, hw])

/-- The ray of the angle at which the sector `c` begins, lifted to the sphere over the 3-ball. -/
def faceVal (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 5) :=
  (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)⁻¹ • !₂[2 * y 0, 2 * y 1, 2 * y 2,
    (1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) * Real.cos (startAngle c),
    (1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) * Real.sin (startAngle c)]

theorem faceVal_mem (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    faceVal c y ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  apply mk_mem_sphere
  have h : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  simp [faceVal]
  field_simp
  linear_combination (1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) ^ 2 *
    Real.sin_sq_add_cos_sq (startAngle c)

/-- The 3-ball onto the common face of the pieces `c + 2` and `c`. -/
def face (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : S4 := ⟨faceVal c y, faceVal_mem c y⟩

theorem contDiff_faceVal (c : Fin 3) : ContDiff ℝ ∞ (faceVal c) := by
  have hd : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) =>
      1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by fun_prop
  refine (hd.inv fun y => by positivity).smul (contDiff_piLp' 2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem contMDiff_face (c : Fin 3) : ContMDiff (𝓡 3) (𝓡 4) ∞ (face c) :=
  (contDiff_faceVal c).contMDiff.codRestrict_sphere (faceVal_mem c)

/-- A left inverse of `face c`. -/
def faceInv (c : Fin 3) (p : S4) : EuclideanSpace ℝ (Fin 3) :=
  (1 + ((p : EuclideanSpace ℝ (Fin 5)) 3 * Real.cos (startAngle c) +
      (p : EuclideanSpace ℝ (Fin 5)) 4 * Real.sin (startAngle c)))⁻¹ • spacePart p

theorem one_add_face (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    1 + ((face c y : EuclideanSpace ℝ (Fin 5)) 3 * Real.cos (startAngle c) +
      (face c y : EuclideanSpace ℝ (Fin 5)) 4 * Real.sin (startAngle c)) =
      2 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  have h : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  simp [face, faceVal]
  field_simp
  linear_combination (1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) *
    Real.sin_sq_add_cos_sq (startAngle c)

theorem faceInv_face (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    faceInv c (face c y) = y := by
  have h : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  rw [faceInv, one_add_face, inv_div]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [spacePart, face, faceVal] <;> field_simp

theorem injective_mfderiv_face (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 4) (face c) y) := by
  have hA : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 5) =>
      ((1 + (v 3 * Real.cos (startAngle c) + v 4 * Real.sin (startAngle c)))⁻¹ •
        !₂[v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)))
      (face c y : EuclideanSpace ℝ (Fin 5)) := by
    have hn : (1 : ℝ) + ((face c y : EuclideanSpace ℝ (Fin 5)) 3 * Real.cos (startAngle c) +
        (face c y : EuclideanSpace ℝ (Fin 5)) 4 * Real.sin (startAngle c)) ≠ 0 := by
      rw [one_add_face]; positivity
    have h3 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
        (!₂[v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    have hd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 5) =>
        1 + (v 3 * Real.cos (startAngle c) + v 4 * Real.sin (startAngle c)))
        (face c y : EuclideanSpace ℝ (Fin 5)) := by fun_prop
    exact (hd.inv hn).smul h3.contDiffAt
  have hi : MDifferentiableAt (𝓡 4) (𝓡 3) (faceInv c) (face c y) :=
    (hA.contMDiffAt.comp _ (contMDiff_coe_sphere (face c y))).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 3) (𝓡 4) (face c) y :=
    (contMDiff_face c y).mdifferentiableAt (by simp)
  have e := mfderiv_comp y hi hf
  rw [show faceInv c ∘ face c = id from funext (faceInv_face c), mfderiv_id] at e
  intro a b hab
  have := congrArg (mfderiv (𝓡 4) (𝓡 3) (faceInv c) (face c y)) hab
  have ha := DFunLike.congr_fun e a
  have hb := DFunLike.congr_fun e b
  simp only [ContinuousLinearMap.id_apply] at ha hb
  exact ha.trans (this.trans hb.symm)

theorem planePoint_face (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    planePoint (face c y) = Trisection.polar
      ((1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)⁻¹ * (1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2))
      (startAngle c) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planePoint, plane, planePart, face, faceVal, Trisection.polar, mul_assoc]

theorem norm_sq_eq_sum (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem image_face (c : Fin 3) :
    face c '' closedBall 0 1 = piece (c + 2) ∩ piece c := by
  ext p
  simp only [mem_image, mem_closedBall_zero_iff, mem_inter_iff, piece, mem_preimage]
  rw [mem_ray_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, ?_, planePoint_face c y⟩
    have := norm_sq_eq_sum y
    exact mul_nonneg (by positivity) (by nlinarith [norm_nonneg y])
  · rintro ⟨r, hr, hw⟩
    have h3 : (p : EuclideanSpace ℝ (Fin 5)) 3 = r * Real.cos (startAngle c) := by
      simpa [planePoint, plane, planePart, Trisection.polar] using congrArg (fun v => v.ofLp 0) hw
    have h4 : (p : EuclideanSpace ℝ (Fin 5)) 4 = r * Real.sin (startAngle c) := by
      simpa [planePoint, plane, planePart, Trisection.polar] using congrArg (fun v => v.ofLp 1) hw
    have hn := norm_eq_one p
    have hs := Real.sin_sq_add_cos_sq (startAngle c)
    have hd : (p : EuclideanSpace ℝ (Fin 5)) 3 * Real.cos (startAngle c) +
        (p : EuclideanSpace ℝ (Fin 5)) 4 * Real.sin (startAngle c) = r := by
      rw [h3, h4]; linear_combination r * hs
    have hsum : (p : EuclideanSpace ℝ (Fin 5)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 5)) 1 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 5)) 2 ^ 2 = 1 - r ^ 2 := by
      rw [h3, h4] at hn; linear_combination hn - r ^ 2 * hs
    have hr1 : (0 : ℝ) < 1 + r := by linarith
    have hr2 : r ≤ 1 := by
      nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 0),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 1), sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 2)]
    set y := faceInv c p with hy
    have hi : y = (1 + r)⁻¹ • spacePart p := by rw [hy, faceInv, hd]
    have hq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = (1 - r) / (1 + r) := by
      rw [hi]
      simp [spacePart]
      field_simp
      linear_combination hsum
    have hle : (1 - r) / (1 + r) ≤ 1 := (div_le_one hr1).2 (by linarith)
    refine ⟨y, ?_, Subtype.ext ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq_sum, hq]
      exact hle
    · change faceVal c y = _
      have e1 : (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)⁻¹ = (1 + r) / 2 := by
        rw [show 1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 2 / (1 + r) by
          rw [add_assoc, add_assoc, ← add_assoc (y 0 ^ 2), hq]; field_simp; ring, inv_div]
      have e2 : 1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 = 2 * r / (1 + r) := by
        rw [show 1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 = 1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) by ring, hq]
        field_simp
        ring
      have ey : ∀ i, y i = (1 + r)⁻¹ * spacePart p i := fun i => by rw [hi]; simp
      rw [faceVal, e1, e2]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [ey, spacePart, h3, h4] <;> field_simp

theorem image_face_sphere (c : Fin 3) :
    face c '' frontier (closedBall 0 1) = ⋂ c', piece c' := by
  rw [frontier_closedBall _ one_ne_zero]
  ext p
  simp only [mem_image, mem_sphere_zero_iff_norm]
  rw [mem_iInter_piece_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := norm_sq_eq_sum y
    rw [hy, one_pow] at h
    rw [planePoint_face, show 1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 = 0 by linarith, mul_zero]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [Trisection.polar]
  · intro hp
    have hr : p ∈ piece (c + 2) ∩ piece c := by
      have h := (mem_iInter.1 ((mem_iInter_piece_iff p).2 hp))
      exact ⟨h _, h _⟩
    rw [← image_face] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    rw [planePoint_face] at hp
    refine ⟨y, ?_, rfl⟩
    have h := norm_sq_eq_sum y
    have hd : (0 : ℝ) < (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)⁻¹ := by positivity
    have e : (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)⁻¹ * (1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) = 0 := by
      have := congrArg norm hp
      rw [norm_zero] at this
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hy1 := mem_closedBall_zero_iff.1 hy
        have : 0 ≤ 1 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 := by nlinarith [norm_nonneg y]
        nlinarith [mul_nonneg hd.le this]
      · rw [norm_polar hgt.le] at this
        linarith
    have := (mul_eq_zero.1 e).resolve_left hd.ne'
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, h]
    linarith

end HandleCalculus.SphereExample
