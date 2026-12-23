/-
The exterior of a slice disc and its covers, as the proof of the theorem of Casson and Gordon has
them.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.CassonGordon.SliceExterior.ConicalPlane
import Canon.Published3.Covering.RootCover
import Canon.Published3.TopManifold.SliceDiscExterior
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The exterior of a slice disc by a cut function

The proof takes the disc as the part in the unit ball of the plane of a conical tube, and its
exterior as the set where one smooth function, made from the depth below the sphere and a function
that cuts out the plane, is at least one half.  This set lies inside the unit ball.  A stretching
of the rays carries it to the complement of an open tubular neighbourhood of the disc.  The covers
of the ball and of the exterior are the sets of roots of the cut function.

## Main results

* `Published3.Links.SliceExterior.exists_isSliceDiscExterior`: the exterior.
* `Published3.Links.SliceExterior.image_rootCover_closedBall`,
  `Published3.Links.SliceExterior.image_rootCover_exterior`: the covers.
* `Published3.Links.SliceExterior.apply_eq_zero_iff`: they branch along the disc.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

namespace Published3.Links.SliceExterior

open Knot Knot.ConicalTube

section Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a c : ℝ}

/-- The map that stretches the part of every ray beyond the radius `a` by the factor `c`. -/
def stretch (a c : ℝ) (y : V) : V := (1 + (c - 1) * (max (‖y‖ - a) 0 / max ‖y‖ a)) • y

theorem stretch_of_le {y : V} (h : ‖y‖ ≤ a) : stretch a c y = y := by
  rw [stretch, max_eq_right (sub_nonpos.2 h), zero_div, mul_zero, add_zero, one_smul]

theorem stretch_of_ge (ha : 0 < a) {y : V} (h : a ≤ ‖y‖) :
    stretch a c y = ((a + c * (‖y‖ - a)) / ‖y‖) • y := by
  have h0 : ‖y‖ ≠ 0 := (ha.trans_le h).ne'
  rw [stretch, max_eq_left (sub_nonneg.2 h), max_eq_left h]
  congr 1
  field_simp
  ring

theorem norm_stretch (ha : 0 < a) (hc : 0 < c) {y : V} (h : a ≤ ‖y‖) :
    ‖stretch a c y‖ = a + c * (‖y‖ - a) := by
  have h0 : ‖y‖ ≠ 0 := (ha.trans_le h).ne'
  have h1 : 0 ≤ a + c * (‖y‖ - a) := add_nonneg ha.le (mul_nonneg hc.le (sub_nonneg.2 h))
  rw [stretch_of_ge ha h, norm_smul, Real.norm_of_nonneg (div_nonneg h1 (norm_nonneg y)),
    div_mul_cancel₀ _ h0]

theorem stretch_stretch (ha : 0 < a) (hc : 0 < c) (y : V) :
    stretch a c⁻¹ (stretch a c y) = y := by
  rcases le_total ‖y‖ a with h | h
  · rw [stretch_of_le (c := c) h, stretch_of_le h]
  · have h0 : ‖y‖ ≠ 0 := (ha.trans_le h).ne'
    have h1 : 0 < a + c * (‖y‖ - a) := add_pos_of_pos_of_nonneg ha
      (mul_nonneg hc.le (sub_nonneg.2 h))
    have h2 := norm_stretch ha hc h
    rw [stretch_of_ge ha (h2 ▸ le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.2 h))), h2,
      stretch_of_ge ha h, smul_smul, add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne',
      add_sub_cancel, div_mul_div_cancel₀ h1.ne', div_self h0, one_smul]

theorem continuous_stretch (ha : 0 < a) (c : ℝ) : Continuous (stretch a c : V → V) := by
  refine Continuous.smul (continuous_const.add (continuous_const.mul ?_)) continuous_id
  exact ((continuous_norm.sub continuous_const).max continuous_const).div
    (continuous_norm.max continuous_const) fun y => (lt_max_of_lt_right ha).ne'

/-- A homeomorphism of concentric balls that keeps the rays and fixes a smaller ball. -/
theorem exists_radial_homeomorph {r : ℝ} (ha : 0 < a) (har : a < r) (ha1 : a < 1) :
    ∃ e : closedBall (0 : V) r ≃ₜ closedBall (0 : V) 1, ∀ y, ∃ t : ℝ, 0 < t ∧
      (e y : V) = t • (y : V) ∧ (min ‖(y : V)‖ ‖(e y : V)‖ ≤ a → t = 1) := by
  have hr : 0 < r - a := sub_pos.2 har
  obtain ⟨c, hc, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c * (r - a) = 1 - a :=
    ⟨(1 - a) / (r - a), div_pos (sub_pos.2 ha1) hr, div_mul_cancel₀ _ hr.ne'⟩
  let e₀ : V ≃ₜ V :=
    { toFun := stretch a c
      invFun := stretch a c⁻¹
      left_inv := stretch_stretch ha hc
      right_inv y := by simpa using stretch_stretch ha (inv_pos.2 hc) y
      continuous_toFun := continuous_stretch ha c
      continuous_invFun := continuous_stretch ha c⁻¹ }
  have h (y : V) : y ∈ closedBall (0 : V) r ↔ e₀ y ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, show e₀ y = stretch a c y from rfl]
    rcases le_total ‖y‖ a with h | h
    · rw [stretch_of_le h]
      exact iff_of_true (h.trans har.le) (h.trans ha1.le)
    · rw [norm_stretch ha hc h, ← le_sub_iff_add_le', ← hcr, mul_le_mul_iff_right₀ hc,
        sub_le_sub_iff_right]
  refine ⟨e₀.subtype h, fun y => ?_⟩
  rcases le_or_gt ‖(y : V)‖ a with h | h
  · exact ⟨1, one_pos, (stretch_of_le h).trans (one_smul ℝ _).symm, fun _ => rfl⟩
  · have h1 : 0 < c * (‖(y : V)‖ - a) := mul_pos hc (sub_pos.2 h)
    refine ⟨_, div_pos (add_pos ha h1) (ha.trans h), stretch_of_ge ha h.le, fun h2 => ?_⟩
    refine absurd h2 (not_le.2 (lt_min h ?_))
    exact (lt_add_of_pos_right a h1).trans_eq (norm_stretch ha hc h.le).symm

end Radial

/-- The smooth transition is a homeomorphism of the unit interval. -/
theorem exists_transition_inverse : ∃ τ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, Continuous τ ∧
    ∀ q, Real.smoothTransition (τ q) = q := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition x, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf : StrictMono f := fun x y h => Real.smoothTransition_lt_of_lt x.2.1 y.2.2 h
  have hs : Function.Surjective f := fun q => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one
      Real.smoothTransition.continuous.continuousOn (show (q : ℝ) ∈ Icc _ _ by
        rw [Real.smoothTransition.zero, Real.smoothTransition.one]
        exact q.2)
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact ⟨(hf.orderIsoOfSurjective f hs).symm, (hf.orderIsoOfSurjective f hs).symm.continuous,
    fun q => congrArg Subtype.val ((hf.orderIsoOfSurjective f hs).apply_symm_apply q)⟩

/-- The part of the fibre over a point of the disc that does not belong to the exterior is a disc,
whose radius depends continuously on the depth. -/
theorem exists_width {d : ℝ → ℝ} (hd : Continuous d) (hd1 : ∀ s, d s ≤ 1) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ s, 0 < h s) ∧ (∀ s, h s ≤ 1 / 8) ∧
      ∀ s t, 1 / 2 ≤ d s → 0 ≤ t →
        (d s * Real.smoothTransition (64 * t ^ 2) < 1 / 2 ↔ t < h s) := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_transition_inverse
  have hm (s : ℝ) : 0 < max (d s) (1 / 2) := lt_max_of_lt_right one_half_pos
  have hq (s : ℝ) : (2 * max (d s) (1 / 2))⁻¹ ∈ Icc (1 / 2 : ℝ) 1 := by
    constructor
    · exact (one_div (2 : ℝ)).le.trans (inv_anti₀ (mul_pos two_pos (hm s))
        (by linarith [max_le (hd1 s) (by norm_num : (1 : ℝ) / 2 ≤ 1)]))
    · refine inv_le_one_of_one_le₀ ?_
      linarith [le_max_right (d s) (1 / 2)]
  let q : ℝ → Icc (0 : ℝ) 1 := fun s => ⟨_, one_half_pos.le.trans (hq s).1, (hq s).2⟩
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ((continuous_const.mul (hd.max continuous_const)).inv₀ fun s =>
      (mul_pos two_pos (hm s)).ne') _
  have hpos (s : ℝ) : 0 < (τ (q s) : ℝ) := by
    refine (τ (q s)).2.1.lt_of_ne fun h => ?_
    have h1 := hτ' (q s)
    rw [← h, Real.smoothTransition.zero] at h1
    have := (hq s).1
    rw [show (2 * max (d s) (1 / 2))⁻¹ = (q s : ℝ) from rfl, ← h1] at this
    norm_num at this
  refine ⟨fun s => √(τ (q s)) / 8, ?_, fun s => ?_, fun s => ?_, fun s t hs ht => ?_⟩
  · exact (Real.continuous_sqrt.comp (continuous_subtype_val.comp (hτ.comp hqc))).div_const _
  · exact div_pos (Real.sqrt_pos.2 (hpos s)) (by norm_num)
  · exact div_le_div_of_nonneg_right (Real.sqrt_le_one.2 (τ (q s)).2.2) (by norm_num)
  · have e : (q s : ℝ) = (2 * d s)⁻¹ := by simp only [q, max_eq_left hs]
    have hd0 : 0 < d s := one_half_pos.trans_le hs
    have h1 : d s * Real.smoothTransition (64 * t ^ 2) < 1 / 2 ↔
        Real.smoothTransition (64 * t ^ 2) < q s := by
      rw [e, mul_inv, ← div_eq_mul_inv, lt_div_iff₀' hd0, one_div]
    have h2 : t < √(τ (q s)) / 8 ↔ 64 * t ^ 2 < τ (q s) := by
      rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by positivity), mul_pow, mul_comm]
      norm_num
    rw [h1, h2]
    refine ⟨fun h => lt_of_not_ge fun h' => ?_, fun h => ?_⟩
    · exact absurd (Real.smoothTransition.monotone h') (by rw [hτ']; exact not_le.2 h)
    · rw [← hτ' (q s)]
      exact Real.smoothTransition_lt_of_lt (by positivity) (τ (q s)).2.2 h

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}

/-- Half of the depth is reached at a radius between those of the shell. -/
theorem exists_half_depth (E : ConicalTube K) : ∃ r : ℝ, 1 - E.δ < r ∧ r < 1 ∧
    ∀ s, 0 ≤ s → (1 / 2 ≤ E.depthProfile s ↔ s ≤ r) := by
  have h1 := E.δ_pos
  have h2 := E.δ_lt_one
  have h3 : 0 < 1 - (1 - E.δ / 2) ^ 2 := by nlinarith
  have h4 : 0 ≤ (1 + (1 - E.δ / 2) ^ 2) / 2 := by positivity
  refine ⟨√((1 + (1 - E.δ / 2) ^ 2) / 2), Real.lt_sqrt_of_sq_lt (by nlinarith), ?_, fun s hs => ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    linarith
  · have h5 (x : ℝ) : 1 / 2 ≤ Real.smoothTransition x ↔ 1 / 2 ≤ x :=
      ⟨fun h => not_lt.1 fun h' => h.not_gt (Real.smoothTransition_lt_half h'), fun h =>
        Real.smoothTransition_half.symm.le.trans (Real.smoothTransition.monotone h)⟩
    rw [depthProfile, h5, le_div_iff₀ h3, Real.le_sqrt hs h4]
    constructor <;> intro h <;> linarith

/-- A tube of a disc in the ball of radius `r`. -/
theorem exists_chart {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s) {r : ℝ} (hr : 0 < r) :
    ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → ℂ × ℂ,
      IsEmbedding g ∧ range g = {q | ‖q.1‖ ≤ r ∧ ‖q.2‖ < √2 * h ‖q.1‖} ∧
        ∀ p, ((g p).2 = 0 ↔ p.2 = 0) ∧ (‖(g p).2‖ < h ‖(g p).1‖ ↔ ‖p.2‖ < 1) := by
  let c : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hk' (s : ℝ) : 0 < √2 * h s := mul_pos (by positivity) (hpos s)
  have hk (s : ℝ) : √2 * h s ≠ 0 := (hk' s).ne'
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ × ℂ :=
    { toFun p := (r • c p.1, (√2 * h ‖r • c p.1‖) • c p.2)
      invFun q := (r⁻¹ • c.symm q.1, (√2 * h ‖q.1‖)⁻¹ • c.symm q.2)
      left_inv p := by
        refine Prod.ext ?_ ?_
        · show r⁻¹ • c.symm (r • c p.1) = p.1
          rw [map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, c.symm_apply_apply]
        · show (√2 * h ‖r • c p.1‖)⁻¹ • c.symm ((√2 * h ‖r • c p.1‖) • c p.2) = p.2
          rw [map_smul, smul_smul, inv_mul_cancel₀ (hk _), one_smul, c.symm_apply_apply]
      right_inv q := by
        have e : r • c (r⁻¹ • c.symm q.1) = q.1 := by
          rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, c.apply_symm_apply]
        refine Prod.ext e ?_
        show (√2 * h ‖r • c (r⁻¹ • c.symm q.1)‖) • c ((√2 * h ‖q.1‖)⁻¹ • c.symm q.2) = q.2
        rw [e, map_smul, smul_smul, mul_inv_cancel₀ (hk _), one_smul, c.apply_symm_apply]
      continuous_toFun := by
        have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            r • c p.1 := by fun_prop
        exact h1.prodMk ((continuous_const.mul (hh.comp h1.norm)).smul (by fun_prop))
      continuous_invFun := by
        have h1 : Continuous fun q : ℂ × ℂ => √2 * h ‖q.1‖ :=
          continuous_const.mul (hh.comp continuous_fst.norm)
        exact Continuous.prodMk (by fun_prop) ((h1.inv₀ fun q => hk _).smul (by fun_prop)) }
  let b : EuclideanSpace ℝ (Fin 2) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := Homeomorph.unitBall
  have hbn (v : EuclideanSpace ℝ (Fin 2)) :
      ‖(b v : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖ / √(1 + ‖v‖ ^ 2) := by
    rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
      norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hb0 (v : EuclideanSpace ℝ (Fin 2)) : (b v : EuclideanSpace ℝ (Fin 2)) = 0 ↔ v = 0 := by
    have h1 : √(1 + ‖v‖ ^ 2) ≠ 0 := by positivity
    rw [← norm_eq_zero, hbn, div_eq_zero_iff, or_iff_left h1, norm_eq_zero]
  have hb1 (v : EuclideanSpace ℝ (Fin 2)) :
      √2 * ‖(b v : EuclideanSpace ℝ (Fin 2))‖ < 1 ↔ ‖v‖ < 1 := by
    rw [hbn, ← mul_div_assoc, div_lt_one (by positivity), Real.lt_sqrt (by positivity), mul_pow,
      Real.sq_sqrt zero_le_two, ← sq_lt_one_iff₀ (norm_nonneg v)]
    constructor <;> intro h <;> linarith
  have hF (q : ℂ × ℂ) : ‖(F.symm q).1‖ ≤ 1 ∧ ‖(F.symm q).2‖ < 1 ↔
      ‖q.1‖ ≤ r ∧ ‖q.2‖ < √2 * h ‖q.1‖ := by
    have h1 : ‖(F.symm q).1‖ = ‖q.1‖ / r := by
      show ‖r⁻¹ • c.symm q.1‖ = _
      rw [norm_smul, c.symm.norm_map, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
    have h2 : ‖(F.symm q).2‖ = ‖q.2‖ / (√2 * h ‖q.1‖) := by
      show ‖(√2 * h ‖q.1‖)⁻¹ • c.symm q.2‖ = _
      rw [norm_smul, c.symm.norm_map, norm_inv, Real.norm_of_nonneg (hk' _).le, inv_mul_eq_div]
    rw [h1, h2, div_le_one hr, div_lt_one (hk' _)]
  refine ⟨F ∘ Prod.map Subtype.val (Subtype.val ∘ b), F.isEmbedding.comp
    (IsEmbedding.subtypeVal.prodMap (IsEmbedding.subtypeVal.comp b.isEmbedding)), ?_, fun p => ?_⟩
  · ext q
    refine Iff.trans ⟨?_, fun hq => ?_⟩ (hF q)
    · rintro ⟨p, rfl⟩
      rw [Function.comp_apply, F.symm_apply_apply]
      exact ⟨mem_closedBall_zero_iff.1 p.1.2, mem_ball_zero_iff.1 (b p.2).2⟩
    · refine ⟨(⟨(F.symm q).1, mem_closedBall_zero_iff.2 hq.1⟩,
        b.symm ⟨(F.symm q).2, mem_ball_zero_iff.2 hq.2⟩), ?_⟩
      simp only [Function.comp_apply, Prod.map_apply, Homeomorph.apply_symm_apply]
      exact F.apply_symm_apply q
  · have e : (F (Prod.map Subtype.val (Subtype.val ∘ b) p)).2 =
        (√2 * h ‖(F (Prod.map Subtype.val (Subtype.val ∘ b) p)).1‖) • c (b p.2) := rfl
    rw [Function.comp_apply]
    constructor
    · rw [e, smul_eq_zero_iff_right (hk _), c.map_eq_zero_iff, hb0]
    · rw [e, norm_smul, c.norm_map, Real.norm_of_nonneg (hk' _).le, mul_right_comm, ← hb1,
        mul_lt_iff_lt_one_left (hpos _)]

/-- A rescaling that fixes the smaller ball keeps the plane. -/
theorem smul_mem_range_plane {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ range E.plane) {t : ℝ}
    (ht : 0 < t) (h : min ‖y‖ ‖t • y‖ ≤ 1 - E.δ → t = 1) : t • y ∈ range E.plane := by
  by_cases h1 : min ‖y‖ ‖t • y‖ ≤ 1 - E.δ
  · rwa [h h1, one_smul]
  obtain ⟨z, rfl⟩ := E.mem_range_plane_iff.1 hy
  rw [not_le, lt_min_iff] at h1
  have hz : 1 - E.δ ≤ ‖z‖ := le_of_not_gt fun hz =>
    h1.1.not_ge (E.norm_le z 0 hz.le (by simp))
  rw [norm_smul, Real.norm_of_nonneg ht.le, E.norm_apply hz (by simp)] at h1
  have htz : ‖t • z‖ = t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  refine E.mem_range_plane_iff.2 ⟨t • z, ?_⟩
  rw [E.radial _ 0 (htz ▸ h1.2.le) (by simp), E.radial z 0 hz (by simp), htz, smul_smul, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]

theorem norm_apply_le_iff {r : ℝ} (hr : 1 - E.δ < r) {z w : ℂ} (hw : ‖w‖ < 1) :
    ‖E.toFun (z, w)‖ ≤ r ↔ ‖z‖ ≤ r := by
  rcases le_total (1 - E.δ) ‖z‖ with h | h
  · rw [E.norm_apply h hw]
  · exact iff_of_true ((E.norm_le z w h hw).trans hr.le) (h.trans hr.le)

/-- The exterior of the disc that a cut function defines is an exterior of the disc in a slightly
smaller ball. -/
theorem exists_isSliceDiscExterior_closedBall (G : CutFunction E) : ∃ r : ℝ, 1 - E.δ < r ∧ r < 1 ∧
    G.exterior ⊆ closedBall 0 r ∧
    IsSliceDiscExterior {y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r | ↑y ∈ range E.plane}
      {y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r | ↑y ∈ G.exterior} := by
  obtain ⟨r, hr, hr1, hr2⟩ := exists_half_depth E
  have hd : Continuous E.depthProfile := Real.smoothTransition.continuous.comp (by fun_prop)
  obtain ⟨h, hh, hpos, h8, hiff⟩ := exists_width hd fun s => Real.smoothTransition.le_one _
  obtain ⟨g, hg, hgr, hg2⟩ := exists_chart hh hpos (r := r) (by linarith [E.δ_lt_one])
  have hs2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hs1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt (s : ℝ) : √2 * h s < 1 / 4 := by nlinarith [hpos s, h8 s]
  have hgs (p) : ‖(g p).1‖ ≤ r ∧ ‖(g p).2‖ < √2 * h ‖(g p).1‖ := hgr.subset (mem_range_self p)
  have hg1 (p) : ‖(g p).2‖ < 1 / 4 := (hgs p).2.trans (hlt _)
  have hg1' (p) : ‖(g p).2‖ < 1 := (hg1 p).trans (by norm_num)
  have hsrc (p) : g p ∈ E.openPartialHomeomorph.source := ⟨mem_univ _, mem_ball_zero_iff.2 (hg1' p)⟩
  have hpt (q : ℂ × ℂ) (hq : ‖q.2‖ < √2 * h ‖q.1‖)
      (y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) (hy : E.toFun q = y) : ∃ p, g p = q := by
    refine hgr.symm.subset ⟨(norm_apply_le_iff (z := q.1) hr (hq.trans ((hlt _).trans
      (by norm_num)))).1 ?_, hq⟩
    exact (congrArg norm hy).trans_le (mem_closedBall_zero_iff.1 y.2)
  refine ⟨r, hr, hr1, fun y hy => ?_, fun p => ⟨E.toFun (g p), mem_closedBall_zero_iff.2
    ((norm_apply_le_iff hr (hg1' p)).2 (hgs p).1)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine mem_closedBall_zero_iff.2 ((hr2 _ (norm_nonneg y)).1 ?_)
    exact (show 1 / 2 ≤ G.level y from hy).trans (mul_le_of_le_one_right
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
  · exact (E.openPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp
      (hg.codRestrict _ hsrc)).codRestrict _ _
  · have e : range (fun p => (⟨E.toFun (g p), mem_closedBall_zero_iff.2
        ((norm_apply_le_iff hr (hg1' p)).2 (hgs p).1)⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) r)) =
        Subtype.val ⁻¹' (E.toFun '' {q | ‖q.2‖ < √2 * h ‖q.1‖}) := by
      ext y
      refine ⟨?_, fun ⟨q, hq, hy⟩ => ?_⟩
      · rintro ⟨p, rfl⟩
        exact ⟨_, (hgs p).2, rfl⟩
      · obtain ⟨p, rfl⟩ := hpt q hq y hy
        exact ⟨p, Subtype.ext hy⟩
    rw [e]
    refine (E.openPartialHomeomorph.isOpen_image_of_subset_source (isOpen_lt
      continuous_snd.norm (continuous_const.mul (hh.comp continuous_fst.norm))) ?_).preimage
        continuous_subtype_val
    exact fun q hq => ⟨mem_univ _, mem_ball_zero_iff.2 (hq.trans ((hlt _).trans (by norm_num)))⟩
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (E.apply_mem_range_plane_iff (hg1' p)).2 ((hg2 p).1.2 hp)
    · intro hy
      obtain ⟨z, hz⟩ := E.mem_range_plane_iff.1 hy
      obtain ⟨p, hp⟩ := hpt (z, 0) (by simpa using hpos ‖z‖) y hz
      exact ⟨p, (hg2 p).1.1 (by rw [hp]), Subtype.ext ((congrArg E.toFun hp).trans hz)⟩
  · ext y
    have hy1 := (hr2 _ (norm_nonneg (y : EuclideanSpace ℝ (Fin 4)))).2
      (mem_closedBall_zero_iff.1 y.2)
    refine (not_lt (a := G.level y) (b := 1 / 2)).symm.trans (not_congr ⟨fun hy => ?_, ?_⟩)
    · have h1 : Real.smoothTransition (64 * ‖G.toFun y‖ ^ 2) < 1 := by
        refine lt_of_not_ge fun h1 => hy.not_ge (hy1.trans (le_mul_of_one_le_right ?_ h1))
        exact Real.smoothTransition.nonneg _
      have h2 : 64 * ‖G.toFun y‖ ^ 2 < 1 := lt_of_not_ge fun h2 =>
        h1.ne (Real.smoothTransition.one_of_one_le h2)
      obtain ⟨z, w, hw, hzw⟩ := G.mem_tube y (by nlinarith [norm_nonneg (G.toFun y)])
      have hz : ‖z‖ ≤ r := (norm_apply_le_iff hr (hw.trans (by norm_num))).1
        (hzw ▸ mem_closedBall_zero_iff.1 y.2)
      rw [← hzw, G.level_apply_tube (hw.trans (by norm_num)),
        hiff _ _ ((hr2 _ (norm_nonneg z)).2 hz) (norm_nonneg w)] at hy
      obtain ⟨p, hp⟩ := hpt (z, w) (hy.trans (lt_mul_of_one_lt_left (hpos _) hs1)) y hzw
      exact ⟨p, (hg2 p).2.1 (by rwa [hp]), Subtype.ext ((congrArg E.toFun hp).trans hzw)⟩
    · rintro ⟨p, hp, rfl⟩
      rw [G.level_apply_tube (w := (g p).2) ((hg1 p).trans (by norm_num)),
        hiff _ _ ((hr2 _ (norm_nonneg _)).2 (hgs p).1) (norm_nonneg _)]
      exact (hg2 p).2.2 hp

/-- A homeomorphism carries exteriors of slice discs to exteriors of slice discs. -/
theorem isSliceDiscExterior_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {D W : Set X} (h : IsSliceDiscExterior D W) :
    IsSliceDiscExterior (e '' D) (e '' W) := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  exact ⟨e ∘ ν, e.isOpenEmbedding.comp hν, image_comp _ _ _,
    by rw [image_comp, image_compl_eq e.bijective]⟩

/-- **The exterior of the disc that a cut function defines is an exterior of the disc.**  The disc
is the part of the plane in the unit ball, and the exterior lies in a smaller ball, which a
homeomorphism that keeps the rays carries to the unit ball. -/
theorem exists_isSliceDiscExterior (G : CutFunction E) :
    ∃ (r : ℝ) (e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ y, SameRay ℝ y.1 (e y).1) ∧ G.exterior ⊆ closedBall 0 r ∧
      IsSliceDiscExterior {y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | ↑y ∈ range E.plane}
        (e '' {y | ↑y ∈ G.exterior}) := by
  obtain ⟨r, hr, -, hG, h⟩ := exists_isSliceDiscExterior_closedBall G
  obtain ⟨e, he⟩ := exists_radial_homeomorph (V := EuclideanSpace ℝ (Fin 4))
    (sub_pos.2 E.δ_lt_one) hr (sub_lt_self 1 E.δ_pos)
  refine ⟨r, e, fun y => ?_, hG, ?_⟩
  · obtain ⟨t, ht, h1, -⟩ := he y
    rw [h1]
    exact SameRay.sameRay_pos_smul_right _ ht
  · convert isSliceDiscExterior_image e h
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    obtain ⟨t, ht, h1, h2⟩ := he x
    refine ⟨fun hy => ?_, fun hx => ?_⟩
    · have h3 : (x : EuclideanSpace ℝ (Fin 4)) = t⁻¹ • (e x : EuclideanSpace ℝ (Fin 4)) := by
        rw [h1, inv_smul_smul₀ ht.ne']
      show (x : EuclideanSpace ℝ (Fin 4)) ∈ range E.plane
      rw [h3]
      refine smul_mem_range_plane hy (inv_pos.2 ht) fun h4 => ?_
      rw [← h3, min_comm] at h4
      rw [h2 h4, inv_one]
    · show (e x : EuclideanSpace ℝ (Fin 4)) ∈ range E.plane
      rw [h1]
      exact smul_mem_range_plane hx ht fun h4 => h2 (by rwa [h1])

/-- A cut function vanishes exactly on the plane. -/
theorem apply_eq_zero_iff (G : CutFunction E) (y : EuclideanSpace ℝ (Fin 4)) :
    G.toFun y = 0 ↔ y ∈ range E.plane := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, w, hw, rfl⟩ := G.mem_tube y (by rw [h]; norm_num)
    rw [G.apply_tube z w (hw.trans (by norm_num))] at h
    exact (E.apply_mem_range_plane_iff (hw.trans (by norm_num))).2 h
  · obtain ⟨z, rfl⟩ := E.mem_range_plane_iff.1 h
    exact G.apply_tube z 0 (by simp)

/-- **The branched cover of the ball is the root cover of the cut function on the ball**, with the
points of the ball taken in `ℝ⁴`. -/
theorem image_rootCover_closedBall (G : CutFunction E) (n : ℕ) :
    Prod.map Subtype.val id '' rootCover
      (fun y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => G.toFun y) n = G.rootBall n := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_closedBall_zero_iff.1 p.1.2, hp⟩
  · exact fun h => ⟨(⟨q.1, mem_closedBall_zero_iff.2 h.1⟩, q.2), h.2, rfl⟩

/-- **The cover of the exterior is the root cover of the cut function on the exterior**, with the
points of the exterior taken in `ℝ⁴`. -/
theorem image_rootCover_exterior (G : CutFunction E) (n : ℕ) :
    Prod.map Subtype.val id '' rootCover (fun y : G.exterior => G.toFun y) n =
      G.rootExterior n := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1.2, hp⟩
  · exact fun h => ⟨(⟨q.1, h.1⟩, q.2), h.2, rfl⟩

end Published3.Links.SliceExterior
