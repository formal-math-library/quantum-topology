/-
The spheres round a vertex of a web cross its edges.
-/
import Canon.Lemmas.Port.Manifold.InjectiveLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.TightWeb.Basic

/-!
# Crossings on the spheres round a vertex

The round spheres cross the three rays of the standard tripod, so the spheres round a vertex cross
the three edges there.

## Main results

* `FurtherProofs.TightWeb.mem_tripod_iff`: the rays of the tripod, in turned coordinates.
* `FurtherProofs.TightWeb.IsConeChart.crossesAt`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The cosine of the angle of a ray of the tripod. -/
def rayCos (k : Fin 3) : ℝ := Real.cos (2 * Real.pi * k / 3)

/-- The sine of the angle of a ray of the tripod. -/
def raySin (k : Fin 3) : ℝ := Real.sin (2 * Real.pi * k / 3)

theorem rayCos_sq_add_raySin_sq (k : Fin 3) : rayCos k ^ 2 + raySin k ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- Different rays of the tripod make an obtuse angle. -/
theorem rayCos_mul_add_raySin_mul {j k : Fin 3} (h : j ≠ k) :
    rayCos j * rayCos k + raySin j * raySin k = -(1 / 2) := by
  have h1 : Real.cos (2 * Real.pi / 3) = -2⁻¹ := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three, one_div]
  have h2 : Real.cos (2 * Real.pi * 2 / 3) = -2⁻¹ := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three, one_div]
  have h3 : Real.cos (2 * Real.pi * 2 / 3 - 2 * Real.pi / 3) = -2⁻¹ := by
    rw [show 2 * Real.pi * 2 / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring, h1]
  have h4 : Real.cos (2 * Real.pi / 3 - 2 * Real.pi * 2 / 3) = -2⁻¹ := by
    rw [← Real.cos_neg, neg_sub, h3]
  rw [rayCos, rayCos, raySin, raySin, ← Real.cos_sub]
  fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> assumption

/-- In the half-space of the points that make an acute angle with a ray of the tripod, the tripod
is that ray. -/
theorem mem_tripod_iff {k : Fin 3} {y : Space} (hy : 0 < rayCos k * y 0 + raySin k * y 1) :
    y ∈ tripod ↔ rayCos k * y 1 - raySin k * y 0 = 0 ∧ y 2 = 0 := by
  have hk := rayCos_sq_add_raySin_sq k
  constructor
  · rintro ⟨h2, j, t, ht, h0, h1⟩
    refine ⟨?_, h2⟩
    change y 0 = t * rayCos j at h0
    change y 1 = t * raySin j at h1
    rcases eq_or_ne j k with rfl | hj
    · rw [h0, h1]
      ring
    · have := rayCos_mul_add_raySin_mul hj
      rw [h0, h1] at hy
      nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨h2, k, rayCos k * y 0 + raySin k * y 1, hy.le, ?_, ?_⟩
    · change y 0 = (rayCos k * y 0 + raySin k * y 1) * rayCos k
      linear_combination -y 0 * hk + (-raySin k) * h1
    · change y 1 = (rayCos k * y 0 + raySin k * y 1) * raySin k
      linear_combination -y 1 * hk + rayCos k * h1

/-- A sphere round the centre meets the tripod in one point on each ray. -/
theorem mem_tripod_inter_sphere_iff {r : ℝ} (hr : 0 ≤ r) {y : Space} :
    y ∈ tripod ∩ sphere 0 r ↔ ∃ k, y = !₂[r * rayCos k, r * raySin k, 0] := by
  have hn : ∀ y : Space, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  constructor
  · rintro ⟨⟨h2, k, t, ht, h0, h1⟩, hyr⟩
    change y 0 = t * rayCos k at h0
    change y 1 = t * raySin k at h1
    have htr : t = r := by
      refine (sq_eq_sq₀ ht hr).1 ?_
      rw [← mem_sphere_zero_iff_norm.1 hyr, hn, h0, h1, h2]
      linear_combination -t ^ 2 * rayCos_sq_add_raySin_sq k
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · exact htr ▸ h0
    · exact htr ▸ h1
    · exact h2
  · rintro ⟨k, rfl⟩
    refine ⟨⟨rfl, k, r, hr, rfl, rfl⟩, mem_sphere_zero_iff_norm.2 ?_⟩
    refine (sq_eq_sq₀ (norm_nonneg _) hr).1 ?_
    rw [hn]
    change (r * rayCos k) ^ 2 + (r * raySin k) ^ 2 + 0 ^ 2 = _
    linear_combination r ^ 2 * rayCos_sq_add_raySin_sq k

/-- The coordinates of a point in which a round sphere and a ray of the tripod are a plane and a
line: the squared radius, and the coordinates across the ray. -/
def crossingMap (k : Fin 3) (r : ℝ) (y : Space) : Space :=
  !₂[y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - r ^ 2, rayCos k * y 1 - raySin k * y 0, y 2]

/-- The point with given coordinates. -/
def crossingInv (k : Fin 3) (r : ℝ) (z : Space) : Space :=
  !₂[rayCos k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) - raySin k * z 1,
    raySin k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) + rayCos k * z 1, z 2]

theorem contDiff_crossingMap (k : Fin 3) (r : ℝ) : ContDiff ℝ ∞ (crossingMap k r) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [crossingMap] <;> fun_prop

theorem contDiffOn_crossingInv (k : Fin 3) (r : ℝ) :
    ContDiffOn ℝ ∞ (crossingInv k r) {z | 0 < z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2} := by
  have hs : ContDiffOn ℝ ∞ (fun z : Space => √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2))
      {z | 0 < z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2} :=
    ContDiffOn.sqrt (by fun_prop) fun z hz => ne_of_gt hz
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [crossingInv]
  · exact (contDiffOn_const.mul hs).sub (by fun_prop)
  · exact (contDiffOn_const.mul hs).add (by fun_prop)
  · exact (by fun_prop : ContDiff ℝ ∞ fun z : Space => z 2).contDiffOn

theorem crossingMap_radicand (k : Fin 3) (r : ℝ) (y : Space) :
    crossingMap k r y 0 + r ^ 2 - crossingMap k r y 1 ^ 2 - crossingMap k r y 2 ^ 2 =
      (rayCos k * y 0 + raySin k * y 1) ^ 2 := by
  change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - r ^ 2 + r ^ 2 - (rayCos k * y 1 - raySin k * y 0) ^ 2 -
    y 2 ^ 2 = _
  linear_combination -(y 0 ^ 2 + y 1 ^ 2) * rayCos_sq_add_raySin_sq k

theorem crossingInv_coordinate (k : Fin 3) (r : ℝ) (z : Space) :
    rayCos k * crossingInv k r z 0 + raySin k * crossingInv k r z 1 =
      √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) := by
  change rayCos k * (rayCos k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) - raySin k * z 1) +
    raySin k * (raySin k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) + rayCos k * z 1) = _
  linear_combination √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) * rayCos_sq_add_raySin_sq k

/-- These coordinates are a chart on the half-space of the ray. -/
def crossingChart (k : Fin 3) (r : ℝ) : OpenPartialHomeomorph Space Space where
  toFun := crossingMap k r
  invFun := crossingInv k r
  source := {y | 0 < rayCos k * y 0 + raySin k * y 1}
  target := {z | 0 < z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2}
  map_source' y hy := by
    rw [mem_ofPred_eq, crossingMap_radicand]
    exact pow_pos hy 2
  map_target' z hz := by
    rw [mem_ofPred_eq, crossingInv_coordinate]
    exact Real.sqrt_pos.2 hz
  left_inv' y hy := by
    have h := congrArg (√·) (crossingMap_radicand k r y)
    simp only [Real.sqrt_sq (le_of_lt hy)] at h
    have hk := rayCos_sq_add_raySin_sq k
    ext i
    fin_cases i <;> simp only [crossingInv, h]
    · change rayCos k * (rayCos k * y 0 + raySin k * y 1) -
        raySin k * (rayCos k * y 1 - raySin k * y 0) = y 0
      linear_combination y 0 * hk
    · change raySin k * (rayCos k * y 0 + raySin k * y 1) +
        rayCos k * (rayCos k * y 1 - raySin k * y 0) = y 1
      linear_combination y 1 * hk
    · rfl
  right_inv' z hz := by
    have hk := rayCos_sq_add_raySin_sq k
    have hs := Real.sq_sqrt (le_of_lt hz)
    ext i
    fin_cases i
    · change (rayCos k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) - raySin k * z 1) ^ 2 +
        (raySin k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) + rayCos k * z 1) ^ 2 + z 2 ^ 2 - r ^ 2 = z 0
      linear_combination (√(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) ^ 2 + z 1 ^ 2) * hk + hs
    · change rayCos k * (raySin k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) + rayCos k * z 1) -
        raySin k * (rayCos k * √(z 0 + r ^ 2 - z 1 ^ 2 - z 2 ^ 2) - raySin k * z 1) = z 1
      linear_combination z 1 * hk
    · rfl
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := (contDiff_crossingMap k r).continuous.continuousOn
  continuousOn_invFun := (contDiffOn_crossingInv k r).continuousOn

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- The spheres round a vertex cross the web at its points on them. -/
theorem IsConeChart.crossesAt {K V : Set N} {b : Space → N} (hb : IsConeChart K V b) {r : ℝ}
    (hr : 0 < r) {u : Space} (hu : u ∈ tripod ∩ sphere 0 r) {Z W : Set N} (hW : IsOpen W)
    (huW : b u ∈ W) (hZ : ∀ x ∈ W, x ∈ Z ↔ x ∈ b '' sphere 0 r) : CrossesAt K Z (b u) := by
  have hi := hb.isOpenEmbedding.injective
  have hsq : ∀ y : Space, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  obtain ⟨⟨hu2, k, t, ht, hu0, hu1⟩, hur⟩ := hu
  change u 0 = t * rayCos k at hu0
  change u 1 = t * raySin k at hu1
  have hk := rayCos_sq_add_raySin_sq k
  have htr : t ^ 2 = r ^ 2 := by
    rw [← mem_sphere_zero_iff_norm.1 hur, hsq, hu0, hu1, hu2]
    linear_combination -t ^ 2 * hk
  have ht0 : 0 < t := ht.lt_of_ne fun h => by
    rw [← h] at htr
    nlinarith
  let e := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn' hb.isLocalDiffeomorphOn hi.injOn
    isOpen_compl_singleton
  have heb : ∀ z ≠ 0, e.invFun (b z) = z := fun z hz => e.left_inv hz
  let φ := (e.toOpenPartialHomeomorph.symm.trans (crossingChart k r)).restrOpen W hW
  have hφs : ∀ x, x ∈ φ.source ↔ (x ∈ e.target ∧
      0 < rayCos k * e.invFun x 0 + raySin k * e.invFun x 1) ∧ x ∈ W := fun x => Iff.rfl
  have hφ : ∀ x, φ x = crossingMap k r (e.invFun x) := fun x => rfl
  have hu0' : u ≠ 0 := fun h => hr.ne (by rw [← mem_sphere_zero_iff_norm.1 hur, h, norm_zero])
  refine ⟨φ, (hφs _).2 ⟨⟨mem_image_of_mem b hu0', ?_⟩, huW⟩, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [heb u hu0', hu0, hu1]
    have : rayCos k * (t * rayCos k) + raySin k * (t * raySin k) = t := by linear_combination t * hk
    rwa [this]
  · rw [hφ, heb u hu0']
    ext i
    fin_cases i
    · change u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - r ^ 2 = 0
      rw [← hsq, mem_sphere_zero_iff_norm.1 hur, sub_self]
    · change rayCos k * u 1 - raySin k * u 0 = 0
      rw [hu0, hu1]
      ring
    · exact hu2
  · exact (contDiff_crossingMap k r).contMDiff.comp_contMDiffOn
      (e.contMDiffOn_invFun.mono fun x hx => ((hφs x).1 hx).1.1)
  · exact e.contMDiffOn_toFun.comp
      ((contDiffOn_crossingInv k r).contMDiffOn.mono fun z hz => hz.1.1) fun z hz => hz.1.2
  · obtain ⟨⟨⟨z, hz, rfl⟩, hx2⟩, hxW⟩ := (hφs x).1 hx
    change 0 < rayCos k * e.invFun (b z) 0 + raySin k * e.invFun (b z) 1 at hx2
    rw [heb z hz] at hx2
    rw [hφ, hZ _ hxW, hi.mem_set_image]
    change (z ∈ b ⁻¹' K ↔ _) ∧ _
    rw [hb.preimage_web, heb z hz, mem_tripod_iff hx2]
    refine ⟨Iff.rfl, ?_⟩
    change _ ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - r ^ 2 = 0
    rw [← hsq, sub_eq_zero, sq_eq_sq₀ (norm_nonneg z) hr.le, mem_sphere_zero_iff_norm]

end FurtherProofs.TightWeb
