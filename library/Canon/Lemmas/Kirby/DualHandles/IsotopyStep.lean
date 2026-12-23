/-
Self-maps of the ring from isotopies of links beside the standard circle.
-/
import Canon.Lemmas.Kirby.DualHandles.RingCoordMap
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.SliceIsotopy

/-!
# Isotopy steps

A diffeomorphism of the sphere that fixes the solid torus `r ≤ a`, with `1/2 < a`, is in the graph
coordinates `(u, b)` of the upper half `a = √(1 - ‖b‖²)` of the boundary of the ring a map of the
solid torus, the identity for `‖b‖` near one; its cone is a self-map of the ring.  So an isotopy
of links with the great circle as component `0` gives a self-map of the ring that carries the
other components of the first link to those of the second, once these lie where `1/2 < r`.

## Main results

* `Kirby.DualHandles.RingMap.exists_of_diffeomorph`.
* `Kirby.DualHandles.RingMap.exists_of_isotopicB`.
-/

open Set Metric Function
open Manifold.SphereCone
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- The radius increases with the height. -/
theorem rad_le_rad {a a' : ℝ} (h : a ≤ a') (h' : a' < 3) : rad a ≤ rad a' := by
  rw [rad, rad, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The radius is above `1/2` above the height zero. -/
theorem half_lt_rad {a : ℝ} (h : 0 < a) (h' : a < 3) : 1 / 2 < rad a := by
  rw [rad, lt_div_iff₀ (by linarith)]
  linarith

/-- The point of the upper half of the boundary over a point of the solid torus. -/
def upperPoint (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  ringPoint (p.1, √(1 - ‖p.2‖ ^ 2), p.2)

/-- The height on the upper half lies in the domain of the coordinates. -/
theorem upperHeight_mem (b : ℂ) : √(1 - ‖b‖ ^ 2) ∈ Ioo (-3 : ℝ) 3 := by
  have h : √(1 - ‖b‖ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith [sq_nonneg ‖b‖]
  constructor <;> linarith [Real.sqrt_nonneg (1 - ‖b‖ ^ 2)]

/-- The radius on the upper half. -/
theorem norm_zPart_upperPoint {p : ℂ × ℂ} (hu : ‖p.1‖ = 1) :
    ‖zPart (upperPoint p)‖ = rad √(1 - ‖p.2‖ ^ 2) :=
  norm_zPart_ringPoint hu (upperHeight_mem _)

/-- Points over the open solid torus are points of the sphere with radius above `1/2`. -/
theorem upperPoint_mem {p : ℂ × ℂ} (hu : ‖p.1‖ = 1) (hb : ‖p.2‖ < 1) :
    ‖upperPoint p‖ = 1 ∧ 1 / 2 < ‖zPart (upperPoint p)‖ := by
  have hI := upperHeight_mem p.2
  have hs : 0 < √(1 - ‖p.2‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg p.2])
  have hr := half_lt_rad hs hI.2
  refine ⟨?_, by rwa [norm_zPart_upperPoint hu]⟩
  have hw : ‖wPart (upperPoint p)‖ ^ 2 = cap (rad √(1 - ‖p.2‖ ^ 2)) := by
    rw [cap_rad hI, upperPoint, ringPoint, wPart_toR4, norm_smul,
      Real.norm_of_nonneg (width_pos hI).le, mul_pow,
      Real.sq_sqrt (by nlinarith [norm_nonneg p.2] : (0 : ℝ) ≤ 1 - ‖p.2‖ ^ 2)]
    ring
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq, hw,
    norm_zPart_upperPoint hu, cap_eq hr.le]
  ring

/-- The coordinates of a point of the sphere with radius above `1/2`. -/
theorem ringCoord_upper {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hr : 1 / 2 < ‖zPart x‖) :
    x ∈ solidRing ∧ ‖(ringCoord x).2.2‖ < 1 ∧
      (ringCoord x).2.1 = √(1 - ‖(ringCoord x).2.2‖ ^ 2) := by
  have hmem : x ∈ solidRing := (mem_ring_iff_of_half_le hr.le).2 hx.le
  have hz := zPart_ne_zero hmem
  have hI := ringCoord_height_mem hz
  have hu := norm_ringCoord_fst hz
  have hrad : rad (ringCoord x).2.1 = ‖zPart x‖ := rad_height (norm_zPart_pos hz)
  have ha : 0 < (ringCoord x).2.1 := by
    by_contra h
    have := rad_le_rad (not_lt.1 h) (by norm_num : (0 : ℝ) < 3)
    rw [hrad, show rad 0 = 1 / 2 by norm_num [rad]] at this
    linarith
  have hw : ‖wPart x‖ ^ 2 = cap ‖zPart x‖ := by
    rw [cap_eq hr.le]
    linarith [norm_sq_eq x, (show ‖x‖ ^ 2 = 1 by rw [hx, one_pow])]
  have hpt := congrArg (fun y => ‖wPart y‖ ^ 2) (ringPoint_ringCoord hz)
  simp only [ringPoint, wPart_toR4, norm_smul, Real.norm_of_nonneg (width_pos hI).le, mul_pow,
    hw, ← hrad, cap_rad hI] at hpt
  have hb := mul_left_cancel₀ (pow_ne_zero 2 (width_pos hI).ne') hpt
  refine ⟨hmem, ?_, ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _)]
    nlinarith [pow_pos ha 2]
  · rw [hb, sub_sub_cancel, Real.sqrt_sq ha.le]

/-- A point of the sphere with radius above `1/2` lies over its coordinates. -/
theorem upperPoint_ringCoord {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (hr : 1 / 2 < ‖zPart x‖) : upperPoint ((ringCoord x).1, (ringCoord x).2.2) = x := by
  rw [upperPoint, ← (ringCoord_upper hx hr).2.2]
  exact ringPoint_ringCoord (zPart_ne_zero (ringCoord_upper hx hr).1)

/-- The direction of a nonzero complex number is a unit. -/
theorem norm_inv_norm_smul {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

/-- The point over the projection of `(u, b)` to the unit circle in the first coordinate. -/
def upperDir (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) := upperPoint (‖p.1‖⁻¹ • p.1, p.2)

/-- Points over the open solid torus are points of the sphere with radius above `1/2`. -/
theorem upperDir_mem {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    ‖upperDir p‖ = 1 ∧ 1 / 2 < ‖zPart (upperDir p)‖ :=
  upperPoint_mem (norm_inv_norm_smul hp.1) hp.2

/-- The map is smooth on the open solid torus. -/
theorem contDiffAt_upperDir {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    ContDiffAt ℝ ∞ upperDir p := by
  refine (contDiffAt_ringPoint (upperHeight_mem p.2)).comp p
    (f := fun q : ℂ × ℂ => (‖q.1‖⁻¹ • q.1, √(1 - ‖q.2‖ ^ 2), q.2)) ?_
  refine (((contDiffAt_fst.norm ℝ hp.1).inv (norm_ne_zero_iff.2 hp.1)).smul contDiffAt_fst).prodMk
    (ContDiffAt.prodMk ?_ contDiffAt_snd)
  exact (contDiffAt_const.sub (contDiff_snd.norm_sq ℝ).contDiffAt).sqrt
    (by nlinarith [norm_nonneg p.2, hp.2])

variable (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A map of the sphere in the graph coordinates of the upper half. -/
def upperMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (‖p.1‖ • (ringCoord (g (radial v (upperDir p)))).1,
    (ringCoord (g (radial v (upperDir p)))).2.2)

variable {g} (hg : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    1 / 2 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ →
      1 / 2 < ‖zPart (g y : EuclideanSpace ℝ (Fin 4))‖)

/-- The direction of a point over the solid torus is the point. -/
theorem coe_radial_upperDir {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    (radial v (upperDir p) : EuclideanSpace ℝ (Fin 4)) = upperDir p := by
  obtain ⟨h1, -⟩ := upperDir_mem hp
  have h := radial_coe v ⟨upperDir p, mem_sphere_zero_iff_norm.2 h1⟩
  exact congrArg Subtype.val h

include hg in
/-- The image lies where the radius is above `1/2`. -/
theorem half_lt_norm_zPart_image {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    1 / 2 < ‖zPart (g (radial v (upperDir p)) : EuclideanSpace ℝ (Fin 4))‖ :=
  hg _ (by rw [coe_radial_upperDir v hp]; exact (upperDir_mem hp).2)

include hg in
/-- The open solid torus is kept. -/
theorem mapsTo_upperMap : MapsTo (upperMap g v) openSolidTorus openSolidTorus := fun p hp => by
  obtain ⟨hm, hb, -⟩ := ringCoord_upper (norm_eq_of_mem_sphere _)
    (half_lt_norm_zPart_image v hg hp)
  exact ⟨smul_ne_zero (norm_ne_zero_iff.2 hp.1)
    (norm_ne_zero_iff.1 (by rw [norm_ringCoord_fst (zPart_ne_zero hm)]; norm_num)), hb⟩

include hg in
/-- The norm of the first coordinate is kept. -/
theorem norm_upperMap_fst {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    ‖(upperMap g v p).1‖ = ‖p.1‖ := by
  obtain ⟨hm, -, -⟩ := ringCoord_upper (norm_eq_of_mem_sphere _)
    (half_lt_norm_zPart_image v hg hp)
  rw [upperMap, norm_smul, norm_norm, norm_ringCoord_fst (zPart_ne_zero hm), mul_one]

include hg in
/-- The point over the image is the image of the point. -/
theorem upperDir_upperMap {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    upperDir (upperMap g v p) = g (radial v (upperDir p)) := by
  set x : EuclideanSpace ℝ (Fin 4) := Subtype.val (g (radial v (upperDir p))) with hx
  have h1 : ‖x‖ = 1 := norm_eq_of_mem_sphere _
  have hr := half_lt_norm_zPart_image v hg hp
  have hu := norm_ringCoord_fst (zPart_ne_zero (ringCoord_upper h1 hr).1)
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp.1
  show upperPoint (‖‖p.1‖ • (ringCoord x).1‖⁻¹ • ‖p.1‖ • (ringCoord x).1, (ringCoord x).2.2) = x
  rw [norm_smul, norm_norm, hu, mul_one, smul_smul, inv_mul_cancel₀ hn, one_smul]
  exact upperPoint_ringCoord h1 hr

include hg in
/-- Inverse maps of the sphere give inverse maps. -/
theorem upperMap_upperMap
    {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hgg : ∀ y, g' (g y) = y) {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    upperMap g' v (upperMap g v p) = p := by
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp.1
  have hy : (g' (radial v (upperDir (upperMap g v p))) : EuclideanSpace ℝ (Fin 4)) = upperDir p := by
    rw [upperDir_upperMap v hg hp, radial_coe, hgg, coe_radial_upperDir v hp]
  have hu : ‖‖p.1‖⁻¹ • p.1‖ = 1 := norm_inv_norm_smul hp.1
  rw [upperMap, hy, norm_upperMap_fst v hg hp, upperDir, upperPoint,
    ringCoord_ringPoint hu (upperHeight_mem p.2), smul_smul, mul_inv_cancel₀ hn, one_smul]

variable (hgs : ContMDiff (𝓡 3) (𝓡 3) ∞ g)

include hg hgs in
/-- A smooth map of the sphere is smooth in these coordinates. -/
theorem contDiffAt_upperMap {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) :
    ContDiffAt ℝ ∞ (upperMap g v) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hx : upperDir p ≠ 0 := norm_ne_zero_iff.1 ((upperDir_mem hp).1 ▸ one_ne_zero)
  have h : ContDiffAt ℝ ∞
      (fun x => (g (radial v x) : EuclideanSpace ℝ (Fin 4))) (upperDir p) := by
    have := ((contMDiff_coe_sphere (m := ∞)).comp hgs).comp_contMDiffOn (contMDiffOn_radial v)
    exact (contMDiffOn_iff_contDiffOn.1 this).contDiffAt (isOpen_ne.mem_nhds hx)
  have hz := zPart_ne_zero (ringCoord_upper (norm_eq_of_mem_sphere _)
    (half_lt_norm_zPart_image v hg hp)).1
  have hc : ContDiffAt ℝ ∞
      (fun q => ringCoord (g (radial v (upperDir q)) : EuclideanSpace ℝ (Fin 4))) p :=
    (contDiffAt_ringCoord hz).comp p
      (f := fun q => (g (radial v (upperDir q)) : EuclideanSpace ℝ (Fin 4)))
      (h.comp p (contDiffAt_upperDir hp))
  exact ((contDiffAt_fst.norm ℝ hp.1).smul hc.fst).prodMk hc.snd.snd

/-- Closed curves of the sphere where `1/2 < r` stay where `r₀ ≤ r` for some `r₀ > 1/2`. -/
theorem exists_lt_forall_le_of_periodic {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (hL : ∀ (i : Fin n) t,
      1 / 2 < ‖zPart (Manifold.swapPairs (L i.succ t : EuclideanSpace ℝ (Fin 4)))‖) :
    ∃ r, 1 / 2 < r ∧ r < 1 ∧ ∀ (i : Fin n) t,
      r ≤ ‖zPart (Manifold.swapPairs (L i.succ t : EuclideanSpace ℝ (Fin 4)))‖ := by
  set f : Fin n → ℝ → ℝ := fun i t =>
    ‖zPart (Manifold.swapPairs (L i.succ t : EuclideanSpace ℝ (Fin 4)))‖
  have hc : ∀ i, Continuous (f i) := fun i =>
    (contDiff_zPart.continuous.comp (Manifold.swapPairs.continuous.comp
      (continuous_subtype_val.comp (L.contMDiff i.succ).continuous))).norm
  have hp : ∀ i, Periodic (f i) (2 * Real.pi) := fun i t => by
    simp only [f, L.periodic i.succ t]
  have hev : ∀ᶠ r in nhdsWithin (1 / 2 : ℝ) (Ioi (1 / 2)), ∀ i t, r ≤ f i t := by
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) (hc i).continuousOn
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hL i t₀))] with r hr t
    obtain ⟨s, hs, hst⟩ := (hp i).exists_mem_Ico₀ (by positivity) t
    exact le_of_lt (lt_of_lt_of_le hr (hst ▸ hmin (Ico_subset_Icc_self hs)))
  obtain ⟨r, hr, hr0, hr1⟩ := (hev.and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Iio_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))))).exists
  exact ⟨r, hr0, hr1, hr⟩

namespace RingMap

/-- **A diffeomorphism of the sphere that fixes a solid torus around the circle gives a self-map
of the ring.** -/
theorem exists_of_diffeomorph
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {a : ℝ} (ha : 1 / 2 < a)
    (hfix : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ ≤ a → g y = y) :
    ∃ Φ : RingMap, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      1 / 2 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ → Φ y = g y := by
  have hkeep : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ ≤ a → f y = y) →
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        1 / 2 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ →
          1 / 2 < ‖zPart (f y : EuclideanSpace ℝ (Fin 4))‖ := fun f hf y hy => by
    by_contra h
    have h2 : f y = y := f.injective (hf _ ((not_lt.1 h).trans ha.le))
    rw [h2] at h
    exact h hy
  have hfix' : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ ≤ a → g.symm y = y := fun y hy => by
    conv_lhs => rw [← hfix y hy]
    exact g.symm_apply_apply y
  set v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set c := min a (3 / 4)
  have hc : 1 / 2 < c := lt_min ha (by norm_num)
  have hc1 : c ≤ 3 / 4 := min_le_right _ _
  set α := height c
  have hα : 0 < α ∧ α < 1 := by
    constructor
    · exact div_pos (by linarith) (by linarith)
    · exact (div_lt_one (by linarith)).2 (by linarith)
  let Ψ : SolidTorusFamily :=
    { toFun := fun _ => upperMap g v
      invFun := fun _ => upperMap g.symm v
      radius := √(1 - α ^ 2)
      radius_lt_one := by
        rw [Real.sqrt_lt' one_pos]
        nlinarith [pow_pos hα.1 2]
      contDiffOn_toFun := fun x hx => ((contDiffAt_upperMap v (hkeep g hfix) g.contMDiff hx.2).comp
        x contDiffAt_snd).contDiffWithinAt
      contDiffOn_invFun := fun x hx => ((contDiffAt_upperMap v (hkeep g.symm hfix')
        g.symm.contMDiff hx.2).comp x contDiffAt_snd).contDiffWithinAt
      mapsTo_toFun := fun _ => mapsTo_upperMap v (hkeep g hfix)
      mapsTo_invFun := fun _ => mapsTo_upperMap v (hkeep g.symm hfix')
      left_inv := fun _ _ hp => upperMap_upperMap v (hkeep g hfix) g.symm_apply_apply hp
      right_inv := fun _ _ hp => upperMap_upperMap v (hkeep g.symm hfix') g.apply_symm_apply hp
      norm_fst := fun _ _ hp => norm_upperMap_fst v (hkeep g hfix) hp
      toFun_eq_self := fun _ p hp hb => by
        have hu : ‖‖p.1‖⁻¹ • p.1‖ = 1 := norm_inv_norm_smul hp.1
        have hs : √(1 - ‖p.2‖ ^ 2) ≤ α := by
          refine (Real.sqrt_le_left hα.1.le).2 ?_
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - α ^ 2 by nlinarith)
          nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2]
        have hle : ‖zPart (upperDir p)‖ ≤ a := by
          rw [upperDir, norm_zPart_upperPoint hu]
          calc rad √(1 - ‖p.2‖ ^ 2) ≤ rad α := rad_le_rad hs (by linarith [hα.2])
            _ = c := rad_height (by linarith)
            _ ≤ a := min_le_left _ _
        rw [upperMap, hfix _ (by rwa [coe_radial_upperDir v hp]), coe_radial_upperDir v hp,
          upperDir, upperPoint, ringCoord_ringPoint hu (upperHeight_mem p.2), smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hp.1), one_smul] }
  obtain ⟨Φ, hΦ, -⟩ := Ψ.exists_ringMap
  refine ⟨Φ, fun y hy => ?_⟩
  obtain ⟨hm, hb, hh⟩ := ringCoord_upper (norm_eq_of_mem_sphere y) hy
  have hu := norm_ringCoord_fst (zPart_ne_zero hm)
  set cy := ringCoord (y : EuclideanSpace ℝ (Fin 4))
  have hd : radial v (upperDir (cy.1, cy.2.2)) = y := by
    rw [upperDir, hu, inv_one, one_smul, upperPoint_ringCoord (norm_eq_of_mem_sphere y) hy]
    exact radial_coe v y
  rw [hΦ]
  show ringPoint (solidTorusMap Ψ cy) = _
  rw [show cy = (cy.1, 1 * √(1 - ‖cy.2.2‖ ^ 2), cy.2.2) by rw [one_mul, ← hh],
    solidTorusMap_graph Ψ hb, one_mul]
  show ringPoint ((upperMap g v (cy.1, cy.2.2)).1, _, _) = _
  simp only [Ψ, upperMap, hd, hu, one_smul]
  exact upperPoint_ringCoord (norm_eq_of_mem_sphere (g y)) (hkeep g hfix y hy)

/-- **An isotopy step.**  Isotopic links with the great circle as component `0` and the other
components where `1/2 < r` are carried into each other by a self-map of the ring, read in the
coordinates of the ring by the exchange of the two complex coordinates. -/
theorem exists_of_isotopicB {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)} (h : L.IsotopicB L')
    (h0 : ∀ t, L 0 t = Knot.SphereTube.greatCircle 0 t)
    (h0' : ∀ t, L' 0 t = Knot.SphereTube.greatCircle 0 t)
    (hL : ∀ (i : Fin n) t,
      1 / 2 < ‖zPart (Manifold.swapPairs (L i.succ t : EuclideanSpace ℝ (Fin 4)))‖)
    (hL' : ∀ (i : Fin n) t,
      1 / 2 < ‖zPart (Manifold.swapPairs (L' i.succ t : EuclideanSpace ℝ (Fin 4)))‖) :
    ∃ Φ : RingMap, ∀ (i : Fin n) t,
      Φ (Manifold.swapPairs (L i.succ t : EuclideanSpace ℝ (Fin 4))) =
        Manifold.swapPairs (L' i.succ t : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨r₁, hr₁, hr₁', hL⟩ := exists_lt_forall_le_of_periodic hL
  obtain ⟨r₂, hr₂, hr₂', hL'⟩ := exists_lt_forall_le_of_periodic hL'
  set r := min r₁ r₂
  have hr : 1 / 2 < r := lt_min hr₁ hr₂
  have hr1 : r < 1 := (min_le_left _ _).trans_lt hr₁'
  replace hL := fun i t => (min_le_left r₁ r₂).trans (hL i t)
  replace hL' := fun i t => (min_le_right r₁ r₂).trans (hL' i t)
  have hlast : ∀ x : EuclideanSpace ℝ (Fin 4),
      zPart (Manifold.swapPairs x) = Knot.SphereTube.lastCoords x := fun x => by
    rw [zPart, toR4_symm_apply, Manifold.swapPairs_apply, Knot.SphereTube.lastCoords_apply]
    rfl
  simp only [hlast] at hL hL'
  obtain ⟨g, hg, hfix⟩ := h.exists_diffeomorph_fix_greatCircle h0 h0'
    (a := (1 / 2 + r) / 2) (by linarith) (by linarith) hr1 hL hL'
  let D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv Manifold.swapPairs
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv Manifold.swapPairs).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv Manifold.swapPairs.symm).of_le le_top }
  have hD : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D y : EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs (y : EuclideanSpace ℝ (Fin 4)) :=
    fun y => rfl
  obtain ⟨Φ, hΦ⟩ := exists_of_diffeomorph (D.symm.trans (g.trans D)) (a := (1 / 2 + r) / 2)
    (by linarith) fun y hy => by
      show D (g (D.symm y)) = y
      rw [hfix _ (by rwa [← hlast, ← hD, D.apply_symm_apply]), D.apply_symm_apply]
  refine ⟨Φ, fun i t => ?_⟩
  rw [← hD, hΦ _ (by rw [hD, hlast]; linarith [hL i t]), ← hD, ← hg i t]
  show ((D (g (D.symm (D (L i.succ t))))) : EuclideanSpace ℝ (Fin 4)) = _
  rw [D.symm_apply_apply]

end RingMap

end Kirby.DualHandles

end
