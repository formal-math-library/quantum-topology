/-
A circle map on the zero surgery whose levels are the capped copies of a surface.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The levels of a band in the zero surgery

Let a band `β` of a surface `F` in the exterior of a tube `T` of the boundary knot run over the
knot through the half `exp (i arctan s)` of the boundary torus and meet it only there.  The map
to the circle which is `exp (2 i arctan s)` on the band, the square of the second coordinate on
that half of the new solid torus, and `-1` elsewhere, is continuous on the zero surgery: its
levels other than `-1` are copies of `F` capped by a disc of the new solid torus.

## Main results

* `Knot.HalfSolvable.IsExteriorBand.exists_levelMap`: the map.
* `Knot.HalfSolvable.IsExteriorBand.toSurgery_mem_levelBand_iff`,
  `Knot.HalfSolvable.IsExteriorBand.newTorus_mem_levelBand_iff`: the bands between two levels.
-/

open Set Filter Metric Topology
open scoped Manifold

noncomputable section

namespace Knot.HalfSolvable

/-- The value at the height `s` of the band. -/
def levelValue (s : ℝ) : Circle := Circle.exp (2 * Real.arctan s)

/-- The value on the new solid torus: the square on the side of the band, `-1` on the other. -/
def sideSquare (v : Circle) : Circle := if 0 < (v : ℂ).re then v * v else Circle.exp Real.pi

/-- The heights stay strictly between `-π` and `π`. -/
theorem two_mul_arctan_mem (s : ℝ) : 2 * Real.arctan s ∈ Ioo (-Real.pi) Real.pi :=
  ⟨by linarith [(Real.arctan_mem_Ioo s).1], by linarith [(Real.arctan_mem_Ioo s).2]⟩

/-- On the half of the band the square is the value of the height. -/
theorem sideSquare_exp {θ : ℝ} (h : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sideSquare (Circle.exp θ) = Circle.exp (2 * θ) := by
  rw [sideSquare, if_pos, two_mul, Circle.exp_add]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo h

/-- A point of the side of the band is the exponential of an angle less than a right angle. -/
theorem exists_angle_of_re_pos {v : Circle} (h : 0 < (v : ℂ).re) :
    ∃ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Circle.exp θ = v :=
  ⟨Complex.arg v, abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)), Circle.exp_arg v⟩

/-- The square on the side of the band is continuous. -/
theorem continuous_sideSquare : Continuous sideSquare := by
  have hre : Continuous fun v : Circle => (v : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  refine continuous_if (fun v hv => ?_) (continuous_id.mul continuous_id).continuousOn
    continuousOn_const
  have h0 : (v : ℂ).re = 0 := (frontier_lt_subset_eq continuous_const hre hv).symm
  refine Circle.ext ?_
  have h1 : (v : ℂ).im * (v : ℂ).im = 1 := by
    have := v.normSq_coe
    rw [Complex.normSq_apply, h0] at this
    linarith
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
  exact Complex.ext (by simp [h0, h1]) (by simp [h0])

/-- The value on the new solid torus is the point itself times a factor with a logarithm. -/
theorem sideSquare_eq (v : Circle) :
    sideSquare v = v * Circle.exp (Real.arcsin (v : ℂ).im) := by
  have h1 : (v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, v.normSq_coe]
  have him : |(v : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans v.norm_coe.le
  have hexp : (Circle.exp (Real.arcsin (v : ℂ).im) : ℂ) = ⟨|(v : ℂ).re|, (v : ℂ).im⟩ := by
    rw [Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith [sq (v : ℂ).im, sq (v : ℂ).re]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin (abs_le.1 him).1 (abs_le.1 him).2]
  refine Circle.ext ?_
  rw [Circle.coe_mul, hexp, sideSquare]
  split_ifs with h
  · rw [abs_of_pos h, Circle.coe_mul]
  · rw [abs_of_nonpos (not_lt.1 h), Circle.coe_exp, Complex.exp_pi_mul_I]
    refine Complex.ext ?_ ?_
    · simp only [Complex.neg_re, Complex.one_re, Complex.mul_re]
      linarith
    · simp only [Complex.neg_im, Complex.one_im, Complex.mul_im]
      ring

/-- A band of a surface in the exterior of a tube of its boundary, on the side `Re > 0` of the
boundary torus and meeting the torus only over the knot. -/
structure IsExteriorBand {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (T : Tube k.toSphere)
    (β : C(F × ℝ, T.exterior)) : Prop where
  /-- The band is an open embedding in the exterior. -/
  isOpenEmbedding : IsOpenEmbedding β
  /-- The surface contains its boundary knot. -/
  knot_mem : ∀ t, k 0 t ∈ F
  /-- Over the knot the band is the half of the boundary torus with `Re > 0`. -/
  rim : ∀ (p : F) (t s : ℝ), (p : EuclideanSpace ℝ (Fin 3)) = k 0 t →
    (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (t, Complex.exp (Real.arctan s * Complex.I))
  /-- The band meets the boundary torus only over the knot. -/
  torus : ∀ (p : F) (s : ℝ),
    (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 →
      (p : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier

namespace IsExteriorBand

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {T : Tube k.toSphere} {β : C(F × ℝ, T.exterior)}
  (h : IsExteriorBand T β)

include h

/-- Over the knot the band is the arc of the framing torus. -/
theorem eq_framingTorus (t s : ℝ) :
    β (⟨k 0 t, h.knot_mem t⟩, s) = T.framingTorus (Circle.exp t, Circle.exp (Real.arctan s)) := by
  refine Subtype.ext ?_
  rw [T.framingTorus_exp, Circle.coe_exp]
  exact h.rim _ t s rfl

/-- A point of the band on the framing torus lies over the knot, on the arc of its height. -/
theorem exists_of_eq_framingTorus {q : F × ℝ} {z v : Circle}
    (hq : β q = T.framingTorus (z, v)) :
    ∃ t, Circle.exp t = z ∧ (q.1 : EuclideanSpace ℝ (Fin 3)) = k 0 t ∧ v = Circle.exp
        (Real.arctan q.2) := by
  obtain ⟨p, s⟩ := q
  have hmem : (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 := by
    rw [← mem_preimage, ← T.range_framingTorus]
    exact ⟨_, hq.symm⟩
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 (h.torus p s hmem)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : p = ⟨k 0 t, h.knot_mem t⟩ := Subtype.ext ht.symm
  rw [h.eq_framingTorus] at hq
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.isClosedEmbedding_framingTorus.injective hq)
  exact ⟨t, h1, rfl, h2.symm⟩

/-- **The map to the circle.** -/
theorem exists_levelMap [CompactSpace F] :
    ∃ p : C(T.ZeroSurgerySpace, Circle),
      (∀ q, p (T.toSurgery (β q)) = levelValue q.2) ∧
      (∀ x ∉ range β, p (T.toSurgery x) = Circle.exp Real.pi) ∧
      ∀ q, p (T.newTorus q) = sideSquare q.2 := by
  classical
  let f : T.exterior → Circle :=
    Function.extend β (fun q => levelValue q.2) fun _ => Circle.exp Real.pi
  have hinj := h.isOpenEmbedding.injective
  have hfβ : ∀ q, f (β q) = levelValue q.2 := fun q => hinj.extend_apply _ _ q
  have hfo : ∀ x ∉ range β, f x = Circle.exp Real.pi := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hlc : Continuous levelValue := Circle.exp.continuous.comp (by fun_prop)
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range β
    · obtain ⟨q, rfl⟩ := hx
      refine (h.isOpenEmbedding.continuousAt_iff).1 ?_
      rw [show f ∘ β = fun q => levelValue q.2 from funext hfβ]
      exact (hlc.comp continuous_snd).continuousAt
    · rw [ContinuousAt, hfo x hx]
      refine tendsto_nhds.2 fun W hW hπ => ?_
      have htop : Tendsto levelValue (cocompact ℝ) (𝓝 (Circle.exp Real.pi)) := by
        rw [cocompact_eq_atBot_atTop, tendsto_sup]
        constructor
        · have h1 : Tendsto (fun s => 2 * Real.arctan s) atBot (𝓝 (2 * -(Real.pi / 2))) :=
            (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).const_mul 2
          have h2 : Circle.exp (2 * -(Real.pi / 2)) = Circle.exp Real.pi := by
            rw [show Real.pi = 2 * -(Real.pi / 2) + 2 * Real.pi by ring, Circle.exp_add,
              Circle.exp_two_pi, mul_one]
            ring_nf
          exact h2 ▸ (Circle.exp.continuous.tendsto _).comp h1
        · have h1 : Tendsto (fun s => 2 * Real.arctan s) atTop (𝓝 (2 * (Real.pi / 2))) :=
            (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul 2
          rw [show 2 * (Real.pi / 2) = Real.pi by ring] at h1
          exact (Circle.exp.continuous.tendsto _).comp h1
      obtain ⟨K, hK, hKW⟩ := mem_cocompact.1 (htop (hW.mem_nhds hπ))
      have hC : IsClosed (β '' (univ ×ˢ K)) :=
        ((isCompact_univ.prod hK).image β.continuous).isClosed
      refine mem_of_superset (hC.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩) fun y hy => ?_
      by_cases hyr : y ∈ range β
      · obtain ⟨q, rfl⟩ := hyr
        rw [mem_preimage, hfβ]
        exact hKW fun hq => hy ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
      · rw [mem_preimage, hfo y hyr]
        exact hπ
  have hseam : ∀ y, f (T.framingTorus y) = sideSquare (Manifold3.torusToSolidTorus y).2 := by
    rintro ⟨z, v⟩
    show f (T.framingTorus (z, v)) = sideSquare v
    by_cases hv : 0 < (v : ℂ).re
    · obtain ⟨θ, hθ, rfl⟩ := exists_angle_of_re_pos hv
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      have hs : Real.arctan (Real.tan θ) = θ := Real.arctan_tan hθ.1 hθ.2
      rw [show T.framingTorus (Circle.exp t, Circle.exp θ) =
        β (⟨k 0 t, h.knot_mem t⟩, Real.tan θ) by rw [h.eq_framingTorus, hs], hfβ,
        sideSquare_exp hθ, levelValue, hs]
    · rw [sideSquare, if_neg hv]
      refine hfo _ ?_
      rintro ⟨q, hq⟩
      obtain ⟨t, -, -, rfl⟩ := h.exists_of_eq_framingTorus hq
      refine hv ?_
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo _)
  refine ⟨⟨GluedSpace.desc f (fun q => sideSquare q.2) hseam, ?_⟩, fun q => ?_, fun x hx => ?_, fun
      q => ?_⟩
  · refine GluedSpace.continuous_desc (g := fun q : closedBall (0 : ℂ) 1 × Circle => sideSquare q.2)
      hseam hfc ?_
    exact continuous_sideSquare.comp continuous_snd
  · exact (GluedSpace.desc_inl (h := hseam) ..).trans (hfβ q)
  · exact (GluedSpace.desc_inl (h := hseam) ..).trans (hfo x hx)
  · exact GluedSpace.desc_inr (h := hseam) ..

variable {p : C(T.ZeroSurgerySpace, Circle)}
  (hpβ : ∀ q, p (T.toSurgery (β q)) = levelValue q.2)
  (hpo : ∀ x ∉ range β, p (T.toSurgery x) = Circle.exp Real.pi)
  (hpn : ∀ q, p (T.newTorus q) = sideSquare q.2)
  {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)

include hpβ hpo ha hb in
omit h in
/-- The exterior part of the band between two levels. -/
theorem toSurgery_mem_levelBand_iff (x : T.exterior) :
    T.toSurgery x ∈ AlgebraicTopology.levelBand p a b ↔
      ∃ q, β q = x ∧ 2 * Real.arctan q.2 ∈ Ioo a b := by
  simp only [AlgebraicTopology.levelBand, mem_preimage]
  have hinj : InjOn Circle.exp (Ioc (-Real.pi) Real.pi) := by
    intro s hs t ht he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have : m = 0 := by
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
        nlinarith [hs.1, ht.2, Real.pi_pos]
      · exact hm0
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith [hs.2, ht.1, Real.pi_pos]
    simpa [this] using hm
  constructor
  · rintro ⟨s, hs, he⟩
    have hsI : s ∈ Ioc (-Real.pi) Real.pi := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
    by_cases hx : x ∈ range β
    · obtain ⟨q, rfl⟩ := hx
      rw [hpβ] at he
      exact ⟨q, rfl, by rwa [← hinj hsI (Ioo_subset_Ioc_self (two_mul_arctan_mem _)) he]⟩
    · rw [hpo x hx] at he
      have := hinj hsI ⟨by linarith [Real.pi_pos], le_rfl⟩ he
      linarith [hs.2]
  · rintro ⟨q, rfl, hq⟩
    exact ⟨_, hq, (hpβ q).symm⟩

include hpn ha hb in
omit h in
/-- The part of the new solid torus in the band between two levels. -/
theorem newTorus_mem_levelBand_iff (q : closedBall (0 : ℂ) 1 × Circle) :
    T.newTorus q ∈ AlgebraicTopology.levelBand p a b ↔
      ∃ θ, Circle.exp θ = q.2 ∧ 2 * θ ∈ Ioo a b := by
  simp only [AlgebraicTopology.levelBand, mem_preimage, hpn]
  constructor
  · rintro ⟨s, hs, he⟩
    by_cases hv : 0 < (q.2 : ℂ).re
    · obtain ⟨θ, hθ, hθv⟩ := exists_angle_of_re_pos hv
      rw [← hθv, sideSquare_exp hθ] at he
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      refine ⟨θ, hθv, ?_⟩
      have : m = 0 := by
        rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
          nlinarith [hθ.2, hs.1, Real.pi_pos]
        · exact hm0
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
          nlinarith [hθ.1, hs.2, Real.pi_pos]
      subst this
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      rw [← hm]
      exact hs
    · rw [sideSquare, if_neg hv] at he
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      rcases le_or_gt 0 m with hm0 | hm0
      · have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith [hs.2, Real.pi_pos]
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
        nlinarith [hs.1, Real.pi_pos]
  · rintro ⟨θ, hθv, hθ⟩
    refine ⟨_, hθ, ?_⟩
    rw [← hθv, sideSquare_exp ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]

end IsExteriorBand

end Knot.HalfSolvable
