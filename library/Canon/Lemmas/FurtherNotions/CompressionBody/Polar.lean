/-
The corner between the top of a product and a two-handle in polar coordinates.
-/
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.FurtherNotions.CompressionBody.Attachment

/-!
# Polar coordinates about a circle in the top of a product

The handle `ℂ × [0, 1]` off its axis is mapped diffeomorphically onto the product of the cylinder
`Circle × ℝ` and the half-open interval `(0, 1]` without the middle circle of the top: the point
`(r u, s)` goes to the point of angle `u` at the signed distance `r (2 s - 1)` from the middle
circle, at the level `1 / (1 + r² s (1 - s))`.

## Main definitions

* `FurtherNotions.polarCorner`: the map; `FurtherNotions.polarCornerInv`: its inverse.

## Main results

* `FurtherNotions.isLocalDiffeomorphAt_polarCorner`, `FurtherNotions.injOn_polarCorner`,
  `FurtherNotions.polarCorner_polarCornerInv`: the map is a diffeomorphism onto its image.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map into the interval is smooth where its real values are. -/
theorem contMDiffAt_unitInterval {f : M → I} {x : M}
    (hs : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y => (f y : ℝ)) x) : ContMDiffAt J (𝓡∂ 1) ∞ f x := by
  rw [← contMDiffWithinAt_univ] at hs ⊢
  refine (ContMDiffWithinAt.comp x (contMDiffOn_projIcc (f x) (f x).2) hs
    fun y _ => (f y).2).congr (fun y _ => ?_) ?_ <;>
  exact (projIcc_val zero_le_one _).symm

/-- Smooth maps of open sets that are inverse to each other are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_of_invOn {f : M → N} {g : N → M} {U : Set M} {V : Set N}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContMDiffOn J J' ∞ f U) (hg : ContMDiffOn J' J ∞ g V)
    (hfm : MapsTo f U V) (hgm : MapsTo g V U) (h : InvOn g f U V) {x : M} (hx : x ∈ U) :
    IsLocalDiffeomorphAt J J' ∞ f x :=
  ⟨{ toFun := f
     invFun := g
     source := U
     target := V
     map_source' := hfm
     map_target' := hgm
     left_inv' := h.1
     right_inv' := h.2
     open_source := hU
     open_target := hV
     contMDiffOn_toFun := hf
     contMDiffOn_invFun := hg }, hx, fun _ _ => rfl⟩

end General

/-- The level of the point of a handle in polar coordinates. -/
def cornerLevel (p : ℂ × I) : I :=
  ⟨(1 + ‖p.1‖ ^ 2 * (p.2 * (1 - p.2)))⁻¹, by
    have h : 0 ≤ ‖p.1‖ ^ 2 * ((p.2 : ℝ) * (1 - p.2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg p.2.2.1 (sub_nonneg.2 p.2.2.2))
    exact ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩⟩

/-- The level is continuous. -/
theorem continuous_cornerLevel : Continuous cornerLevel := by
  refine Continuous.subtype_mk (Continuous.inv₀ (by fun_prop) fun p => ne_of_gt ?_) _
  have := mul_nonneg (sq_nonneg ‖p.1‖) (mul_nonneg p.2.2.1 (sub_nonneg.2 p.2.2.2))
  linarith

/-- The axis is at the top. -/
theorem cornerLevel_zero (s : I) : cornerLevel (0, s) = 1 :=
  Subtype.ext (by simp [cornerLevel])

/-- The handle off its axis as the product of the cylinder and the half-open interval without the
middle circle of the top. -/
def polarCorner (p : ℂ × I) : (Circle × ℝ) × I :=
  ((PlanarDomain.dir p.1, ‖p.1‖ * (2 * p.2 - 1)), cornerLevel p)

/-- The distance from the middle circle of the top in the coordinates of the handle. -/
def cornerRadius (q : (Circle × ℝ) × I) : ℝ :=
  √(q.1.2 ^ 2 + 4 * ((q.2 : ℝ)⁻¹ - 1))

/-- The inverse of the polar coordinates. -/
def polarCornerInv (q : (Circle × ℝ) × I) : ℂ × I :=
  (cornerRadius q * q.1.1, projIcc 0 1 zero_le_one ((1 + q.1.2 / cornerRadius q) / 2))

/-- The product of the cylinder and the half-open interval without the middle circle of the top. -/
def cornerSet : Set ((Circle × ℝ) × I) :=
  {q | q.2 ≠ 0 ∧ (q.1.2 = 0 → q.2 ≠ 1)}

/-- This set is open. -/
theorem isOpen_cornerSet : IsOpen cornerSet := by
  have h : cornerSet = {q : (Circle × ℝ) × I | q.2 ≠ 0} ∩
      ({q : (Circle × ℝ) × I | q.1.2 = 0} ∩ {q | q.2 = 1})ᶜ := by
    ext q
    simp [cornerSet]
  rw [h]
  exact (isOpen_ne_fun continuous_snd continuous_const).inter
    ((isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)).isOpen_compl

/-- The product of the interval coordinate with its complement is not negative. -/
private theorem mul_one_sub_nonneg (s : I) : 0 ≤ (s : ℝ) * (1 - s) :=
  mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)

/-- The inverse of the level. -/
theorem coe_cornerLevel_inv (p : ℂ × I) :
    ((cornerLevel p : ℝ))⁻¹ = 1 + ‖p.1‖ ^ 2 * (p.2 * (1 - p.2)) :=
  inv_inv _

/-- The coordinates of a point of the handle determine its distance from the axis. -/
theorem cornerRadius_polarCorner (p : ℂ × I) : cornerRadius (polarCorner p) = ‖p.1‖ := by
  rw [cornerRadius, show ((polarCorner p).2 : ℝ)⁻¹ = 1 + ‖p.1‖ ^ 2 * (p.2 * (1 - p.2)) from
    coe_cornerLevel_inv p, show (polarCorner p).1.2 = ‖p.1‖ * (2 * p.2 - 1) from rfl,
    show (‖p.1‖ * (2 * (p.2 : ℝ) - 1)) ^ 2 + 4 * (1 + ‖p.1‖ ^ 2 * (p.2 * (1 - p.2)) - 1) =
      ‖p.1‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]

/-- The square of the distance from the middle circle is positive away from it. -/
theorem cornerRadius_pos {q : (Circle × ℝ) × I} (hq : q ∈ cornerSet) :
    0 < q.1.2 ^ 2 + 4 * ((q.2 : ℝ)⁻¹ - 1) := by
  have h0 : 0 < (q.2 : ℝ) := q.2.2.1.lt_of_ne fun h => hq.1 (Subtype.ext h.symm)
  have h1 : 1 ≤ (q.2 : ℝ)⁻¹ := (one_le_inv₀ h0).2 q.2.2.2
  rcases eq_or_ne q.1.2 0 with h | h
  · have h2 : (q.2 : ℝ) < 1 := q.2.2.2.lt_of_ne fun h' => hq.2 h (Subtype.ext h')
    have h3 : 1 < (q.2 : ℝ)⁻¹ := (one_lt_inv₀ h0).2 h2
    nlinarith [sq_nonneg q.1.2]
  · have := sq_pos_of_ne_zero h
    linarith

/-- The coordinates of a point off the axis are not those of the middle circle. -/
theorem mapsTo_polarCorner : MapsTo polarCorner {p | p.1 ≠ 0} cornerSet := fun p hp => by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have h1 : (cornerLevel p : ℝ) = 0 := congrArg Subtype.val h
    have h2 := coe_cornerLevel_inv p
    rw [h1, inv_zero] at h2
    nlinarith [mul_nonneg (sq_nonneg ‖p.1‖) (mul_one_sub_nonneg p.2)]
  · have h1 := cornerRadius_polarCorner p
    rw [cornerRadius, h, h'] at h1
    simp at h1
    exact hp (norm_eq_zero.1 h1.symm)

/-- A point off the axis is recovered from its coordinates. -/
theorem polarCornerInv_polarCorner {p : ℂ × I} (hp : p.1 ≠ 0) :
    polarCornerInv (polarCorner p) = p := by
  have h0 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  refine Prod.ext ?_ ?_
  · show (cornerRadius (polarCorner p) : ℂ) * PlanarDomain.dir p.1 = p.1
    rw [cornerRadius_polarCorner, PlanarDomain.norm_mul_dir hp]
  · show projIcc 0 1 zero_le_one ((1 + ‖p.1‖ * (2 * p.2 - 1) / cornerRadius (polarCorner p)) / 2)
      = p.2
    rw [cornerRadius_polarCorner, mul_div_cancel_left₀ _ h0,
      show (1 + (2 * (p.2 : ℝ) - 1)) / 2 = p.2 by ring, projIcc_val]

/-- The height in the handle. -/
theorem coe_polarCornerInv_snd {q : (Circle × ℝ) × I} (hq : q ∈ cornerSet) :
    ((polarCornerInv q).2 : ℝ) = (1 + q.1.2 / cornerRadius q) / 2 := by
  have h0 : 0 < (q.2 : ℝ) := q.2.2.1.lt_of_ne fun h => hq.1 (Subtype.ext h.symm)
  have h1 : 1 ≤ (q.2 : ℝ)⁻¹ := (one_le_inv₀ h0).2 q.2.2.2
  have hR : 0 < cornerRadius q := Real.sqrt_pos.2 (cornerRadius_pos hq)
  have hx : |q.1.2 / cornerRadius q| ≤ 1 := by
    rw [abs_div, abs_of_pos hR]
    exact (div_le_one hR).2 (Real.abs_le_sqrt (by linarith))
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (x := (1 + q.1.2 / cornerRadius q) / 2)
    ⟨by linarith, by linarith⟩)

/-- All points away from the middle circle are coordinates. -/
theorem polarCorner_polarCornerInv {q : (Circle × ℝ) × I} (hq : q ∈ cornerSet) :
    (polarCornerInv q).1 ≠ 0 ∧ polarCorner (polarCornerInv q) = q := by
  have hpos := cornerRadius_pos hq
  have hR : 0 < cornerRadius q := Real.sqrt_pos.2 hpos
  have hR2 : cornerRadius q ^ 2 = q.1.2 ^ 2 + 4 * ((q.2 : ℝ)⁻¹ - 1) := Real.sq_sqrt hpos.le
  have hs := coe_polarCornerInv_snd hq
  have hn : ‖(polarCornerInv q).1‖ = cornerRadius q := by
    rw [show (polarCornerInv q).1 = cornerRadius q * q.1.1 from rfl, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_of_nonneg hR.le]
  refine ⟨norm_ne_zero_iff.1 (hn ▸ hR.ne'), Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)⟩
  · exact PlanarDomain.dir_mul_coe hR _
  · show ‖(polarCornerInv q).1‖ * (2 * (polarCornerInv q).2 - 1) = q.1.2
    rw [hn, hs]
    field_simp
    ring
  · show (1 + ‖(polarCornerInv q).1‖ ^ 2 * ((polarCornerInv q).2 * (1 - (polarCornerInv q).2)))⁻¹ =
      (q.2 : ℝ)
    have h2 : cornerRadius q ^ 2 * ((1 + q.1.2 / cornerRadius q) / 2 *
        (1 - (1 + q.1.2 / cornerRadius q) / 2)) = (q.2 : ℝ)⁻¹ - 1 := by
      have : cornerRadius q ^ 2 * ((1 + q.1.2 / cornerRadius q) / 2 *
          (1 - (1 + q.1.2 / cornerRadius q) / 2)) = (cornerRadius q ^ 2 - q.1.2 ^ 2) / 4 := by
        field_simp
        ring
      rw [this, hR2]
      ring
    rw [hn, hs, h2, add_sub_cancel, inv_inv]

private theorem contMDiffAt_polarCorner {p : ℂ × I} (hp : p.1 ≠ 0) :
    ContMDiffAt productModel (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ∞ polarCorner p := by
  have hn : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × I => ‖p.1‖) p :=
    ((contDiffAt_norm ℝ hp).contMDiffAt (n := ∞)).comp p contMDiffAt_fst
  have hs : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × I => (p.2 : ℝ)) p :=
    (contMDiff_subtypeVal_Icc _).comp p contMDiffAt_snd
  refine (((PlanarDomain.contMDiffAt_dir hp).comp p contMDiffAt_fst).prodMk ?_).prodMk
    (contMDiffAt_unitInterval ?_)
  · have h : ContDiff ℝ ∞ fun y : ℝ × ℝ => y.1 * (2 * y.2 - 1) := by fun_prop
    exact (h.contMDiff _).comp p (hn.prodMk_space hs)
  · have h : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (1 + y.1 ^ 2 * (y.2 * (1 - y.2)))⁻¹)
        (‖p.1‖, (p.2 : ℝ)) := by
      refine ContDiffAt.inv (by fun_prop) (ne_of_gt ?_)
      have := mul_nonneg (sq_nonneg ‖p.1‖) (mul_one_sub_nonneg p.2)
      simp only
      linarith
    exact ContMDiffAt.comp (g := fun y : ℝ × ℝ => (1 + y.1 ^ 2 * (y.2 * (1 - y.2)))⁻¹) p
      h.contMDiffAt (hn.prodMk_space hs)

private theorem contMDiffAt_polarCornerInv {q : (Circle × ℝ) × I} (hq : q ∈ cornerSet) :
    ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) productModel ∞ polarCornerInv q := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hpos := cornerRadius_pos hq
  have h0 : (q.2 : ℝ) ≠ 0 := fun h => hq.1 (Subtype.ext h)
  have hx : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × ℝ) × I => q.1.2) q := contMDiffAt_snd.comp q contMDiffAt_fst
  have hs : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × ℝ) × I => (q.2 : ℝ)) q :=
    (contMDiff_subtypeVal_Icc _).comp q contMDiffAt_snd
  have hu : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × ℝ) × I => (q.1.1 : ℂ)) q :=
    (contMDiff_coe_sphere _).comp q (contMDiffAt_fst.comp q contMDiffAt_fst)
  have hr : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => √(y.1 ^ 2 + 4 * (y.2⁻¹ - 1))) (q.1.2, (q.2 : ℝ)) := by
    refine ContDiffAt.sqrt ?_ hpos.ne'
    exact (contDiffAt_fst.pow 2).add (contDiffAt_const.mul ((contDiffAt_snd.inv h0).sub
      contDiffAt_const))
  have hR : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ cornerRadius q :=
    ContMDiffAt.comp (g := fun y : ℝ × ℝ => √(y.1 ^ 2 + 4 * (y.2⁻¹ - 1))) q hr.contMDiffAt
      (hx.prodMk_space hs)
  have hR0 : cornerRadius q ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  refine ContMDiffAt.prodMk ?_ ?_
  · exact ContMDiffAt.comp (g := fun y : ℝ × ℂ => (y.1 : ℂ) * y.2) q
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).contMDiff _)
      (hR.prodMk_space hu)
  · have h : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : (Circle × ℝ) × I => (1 + q.1.2 / cornerRadius q) / 2) q :=
      ContMDiffAt.comp (g := fun y : ℝ × ℝ => (1 + y.1 / y.2) / 2) q
        ((contDiffAt_const.add (contDiffAt_fst.div contDiffAt_snd hR0)).div_const 2).contMDiffAt
        (hx.prodMk_space hR)
    refine contMDiffAt_unitInterval (h.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_cornerSet.mem_nhds hq] with y hy
    exact coe_polarCornerInv_snd hy

/-- The polar coordinates are a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_polarCorner {p : ℂ × I} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt productModel (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ∞ polarCorner p :=
  isLocalDiffeomorphAt_of_invOn (g := polarCornerInv) (U := {p | p.1 ≠ 0}) (V := cornerSet)
    (isOpen_ne_fun continuous_fst continuous_const) isOpen_cornerSet
    (fun _ h => (contMDiffAt_polarCorner h).contMDiffWithinAt)
    (fun _ h => (contMDiffAt_polarCornerInv h).contMDiffWithinAt) mapsTo_polarCorner
    (fun _ h => (polarCorner_polarCornerInv h).1)
    ⟨fun _ h => polarCornerInv_polarCorner h, fun _ h => (polarCorner_polarCornerInv h).2⟩ hp

/-- The polar coordinates are injective off the axis. -/
theorem injOn_polarCorner : InjOn polarCorner {p | p.1 ≠ 0} := fun p hp q hq h => by
  rw [← polarCornerInv_polarCorner hp, h, polarCornerInv_polarCorner hq]

end FurtherNotions

end
