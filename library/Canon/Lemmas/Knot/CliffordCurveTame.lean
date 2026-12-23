/-
Simple closed curves of the Clifford torus are tame knots of the 3-sphere.
-/
import Canon.Knot.Ambient
import Canon.Knot.Tame
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.TameOfTube

/-!
# Curves of the Clifford torus are tame

A simple closed curve of the torus `S¹ × S¹` has a band around it, by the Schoenflies theorem, and
a band of the Clifford torus thickens to a solid torus of the 3-sphere.

* `Knot.exists_band_torus`: the band.
* `Knot.isTame_of_ambientIsotopic_cliffordCurve`: a set ambient isotopic to a simple closed
  curve of the Clifford torus is tame.
-/

open Set Metric Topology

namespace Knot

/-- A simple closed curve of the torus is the middle of a band: the image of `ζ ↦ (ζ, 0)` under a
continuous injective map of the annulus `S¹ × [-1, 1]`. -/
theorem exists_band_torus {δ : Circle → Circle × Circle} (hδ : Continuous δ)
    (hinj : Function.Injective δ) :
    ∃ a : Circle × Icc (-1 : ℝ) 1 → Circle × Circle, Continuous a ∧ Function.Injective a ∧
      range (fun ζ => a (ζ, ⟨0, by norm_num⟩)) = range δ := by
  by_cases hnull : (⟨δ, hδ⟩ : C(Circle, Circle × Circle)).Nullhomotopic
  · obtain ⟨γ, hγc, hγi, hpγ, hcell⟩ := Jordan.exists_lift_injOn_cell_torus hδ hinj hnull
    set p : ℂ → Circle × Circle := fun w => (Circle.exp w.re, Circle.exp w.im) with hp
    have hpc : Continuous p :=
      (Circle.exp.continuous.comp Complex.continuous_re).prodMk
        (Circle.exp.continuous.comp Complex.continuous_im)
    have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγc, hγi, rfl⟩
    obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
    obtain ⟨U, hU, hUinj⟩ : ∃ U ∈ 𝓝ˢ (range γ), InjOn p U := by
      refine (hcell.mono (Jordan.subset_cell _)).exists_mem_nhdsSet (isCompact_range hγc)
        (fun x _ => hpc.continuousAt) fun x _ => ?_
      obtain ⟨e₁, hx₁, he₁⟩ := isLocalHomeomorph_circleExp x.re
      obtain ⟨e₂, hx₂, he₂⟩ := isLocalHomeomorph_circleExp x.im
      refine ⟨Complex.re ⁻¹' e₁.source ∩ Complex.im ⁻¹' e₂.source,
        ((e₁.open_source.preimage Complex.continuous_re).inter
          (e₂.open_source.preimage Complex.continuous_im)).mem_nhds ⟨hx₁, hx₂⟩,
        fun w hw w' hw' h => ?_⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only [hp] at h₁ h₂
      rw [he₁] at h₁
      rw [he₂] at h₂
      exact Complex.ext (e₁.injOn hw.1 hw'.1 h₁) (e₂.injOn hw.2 hw'.2 h₂)
    have hsub : sphere (0 : ℂ) 1 ⊆ Ψ '' interior U := by
      rw [← hΨ]
      exact image_mono (subset_interior_iff_mem_nhdsSet.2 hU)
    obtain ⟨ε, hε, hthick⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
      (Ψ.isOpenMap _ isOpen_interior) hsub
    set r : ℝ := min ε 1 / 2 with hr
    have hr0 : 0 < r := by positivity
    have hrε : r < ε := by rw [hr]; linarith [min_le_left ε 1]
    have hr1 : r < 1 := by rw [hr]; linarith [min_le_right ε 1]
    have hmem : ∀ q : Circle × Icc (-1 : ℝ) 1,
        Ψ.symm ((1 + r * (q.2 : ℝ) : ℝ) * (q.1 : ℂ)) ∈ U := by
      intro q
      have hz : ((1 + r * (q.2 : ℝ) : ℝ) * (q.1 : ℂ)) ∈ thickening ε (sphere (0 : ℂ) 1) := by
        refine mem_thickening_iff.2 ⟨q.1, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
        rw [dist_eq_norm, show ((1 + r * (q.2 : ℝ) : ℝ) * (q.1 : ℂ) - q.1) =
          ((r * (q.2 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ) by push_cast; ring, norm_mul, Circle.norm_coe,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hr0.le (abs_le.2 q.2.2)) hrε
      obtain ⟨y, hy, hyz⟩ := hthick hz
      rw [← hyz, Ψ.symm_apply_apply]
      exact interior_subset hy
    refine ⟨fun q => p (Ψ.symm ((1 + r * (q.2 : ℝ) : ℝ) * (q.1 : ℂ))), by fun_prop,
      fun q q' h => ?_, ?_⟩
    · have h' := Ψ.symm.injective (hUinj (hmem q) (hmem q') h)
      have hn := congrArg norm h'
      have hpos : ∀ t : Icc (-1 : ℝ) 1, 0 < 1 + r * (t : ℝ) := by
        intro t
        nlinarith [t.2.1]
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos _)] at hn
      have ht : q.2 = q'.2 := Subtype.ext (mul_left_cancel₀ hr0.ne' (by linarith))
      rw [ht] at h'
      exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos _).ne') h')) ht
    · ext x
      constructor
      · rintro ⟨ζ, rfl⟩
        obtain ⟨_, ⟨η, rfl⟩, hη⟩ : (ζ : ℂ) ∈ Ψ '' range γ := by
          rw [hΨ]
          exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ)
        refine ⟨η, ?_⟩
        simp [← hη, ← hpγ, p]
      · rintro ⟨η, rfl⟩
        have h1 : ‖Ψ (γ η)‖ = 1 := by
          rw [← mem_sphere_zero_iff_norm, ← hΨ]
          exact mem_image_of_mem _ (mem_range_self η)
        refine ⟨⟨Ψ (γ η), mem_sphere_zero_iff_norm.2 h1⟩, ?_⟩
        simp [← hpγ, p]
  · obtain ⟨e, he⟩ := Jordan.exists_homeomorph_torus_image_meridian hδ hinj hnull
    refine ⟨fun q => e (q.1, Circle.exp (q.2 : ℝ)), by fun_prop, fun q q' h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (e.injective h)
      refine Prod.ext h1 (Subtype.ext ?_)
      have hI : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ∈ Ioc (-Real.pi) Real.pi := fun t =>
        ⟨by linarith [t.2.1, Real.pi_gt_three], by linarith [t.2.2, Real.pi_gt_three]⟩
      rw [← Circle.arg_exp (hI q.2).1 (hI q.2).2, ← Circle.arg_exp (hI q'.2).1 (hI q'.2).2]
      exact congrArg (fun u : Circle => Complex.arg u) h2
    · rw [← he]
      ext x
      constructor
      · rintro ⟨ζ, rfl⟩
        exact ⟨(ζ, 1), by simp, by simp⟩
      · rintro ⟨⟨ζ, v⟩, hv, rfl⟩
        obtain rfl : v = 1 := by simpa using hv
        exact ⟨ζ, by simp⟩

/-- The image of a simple closed curve of the torus on the Clifford torus is tame. -/
theorem isTame_image_cliffordMap {δ : Circle → Circle × Circle} (hδ : Continuous δ)
    (hinj : Function.Injective δ) :
    IsTame ((fun x : Circle × Circle => cliffordMap x.1 x.2) '' range δ) := by
  obtain ⟨a, hac, hai, har⟩ := exists_band_torus hδ hinj
  let t : Circle × closedBall (0 : ℂ) 1 → Icc (-1 : ℝ) 1 := fun p =>
    ⟨(p.2 : ℂ).re, abs_le.1
      ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 p.2.2))⟩
  have htc : Continuous t := by fun_prop
  have him : ∀ p : Circle × closedBall (0 : ℂ) 1, |(p.2 : ℂ).im| ≤ 1 := fun p =>
    (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 p.2.2)
  -- the squared moduli of the two coordinates
  let A : Circle × closedBall (0 : ℂ) 1 → ℝ := fun p => 1 / 2 + (p.2 : ℂ).im / 4
  have hA : ∀ p, 0 < A p ∧ A p < 1 := fun p => by
    have := abs_le.1 (him p)
    constructor <;> simp only [A] <;> linarith
  let u : Circle × closedBall (0 : ℂ) 1 → Circle × Circle := fun p => a (p.1, t p)
  have huc : Continuous u := hac.comp (continuous_fst.prodMk htc)
  have hsum : ∀ p, (√(A p) * ((u p).1 : ℂ).re) ^ 2 + (√(A p) * ((u p).1 : ℂ).im) ^ 2 +
      (√(1 - A p) * ((u p).2 : ℂ).re) ^ 2 + (√(1 - A p) * ((u p).2 : ℂ).im) ^ 2 = 1 := by
    intro p
    simp only [mul_pow, Real.sq_sqrt (hA p).1.le, Real.sq_sqrt (sub_pos.2 (hA p).2).le]
    linear_combination A p * circle_re_sq_add_im_sq (u p).1 +
      (1 - A p) * circle_re_sq_add_im_sq (u p).2
  let ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    sphereMk _ _ _ _ (hsum p)
  have hνc : Continuous ν := by
    refine continuous_sphereMk ?_ ?_ ?_ ?_ hsum <;> fun_prop
  have hνi : Function.Injective ν := by
    intro p q h
    have h0 : √(A p) * ((u p).1 : ℂ).re = √(A q) * ((u q).1 : ℂ).re := congrArg (fun x => x.1 0) h
    have h1 : √(A p) * ((u p).1 : ℂ).im = √(A q) * ((u q).1 : ℂ).im := congrArg (fun x => x.1 1) h
    have h2 : √(1 - A p) * ((u p).2 : ℂ).re = √(1 - A q) * ((u q).2 : ℂ).re :=
      congrArg (fun x => x.1 2) h
    have h3 : √(1 - A p) * ((u p).2 : ℂ).im = √(1 - A q) * ((u q).2 : ℂ).im :=
      congrArg (fun x => x.1 3) h
    have hApq : A p = A q := by
      have e : ∀ q, (√(A q) * ((u q).1 : ℂ).re) ^ 2 + (√(A q) * ((u q).1 : ℂ).im) ^ 2 = A q := by
        intro q
        simp only [mul_pow, Real.sq_sqrt (hA q).1.le]
        linear_combination A q * circle_re_sq_add_im_sq (u q).1
      rw [← e p, ← e q, h0, h1]
    rw [hApq] at h0 h1 h2 h3
    have hs : √(A q) ≠ 0 := (Real.sqrt_pos.2 (hA q).1).ne'
    have hs' : √(1 - A q) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 (hA q).2)).ne'
    have hu : u p = u q := Prod.ext
      (Circle.ext (Complex.ext (mul_left_cancel₀ hs h0) (mul_left_cancel₀ hs h1)))
      (Circle.ext (Complex.ext (mul_left_cancel₀ hs' h2) (mul_left_cancel₀ hs' h3)))
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hai hu)
    exact Prod.ext h4 (Subtype.ext (Complex.ext (congrArg Subtype.val h5)
      (by simp only [A] at hApq; linarith)))
  refine IsTame.of_isEmbedding (ν := ν) (hνc.isClosedEmbedding hνi).isEmbedding ?_
  have h0 : ∀ ζ : Circle, ν (ζ, ⟨0, by simp⟩) =
      cliffordMap (a (ζ, ⟨0, by norm_num⟩)).1 (a (ζ, ⟨0, by norm_num⟩)).2 := by
    intro ζ
    have ht : t (ζ, ⟨0, by simp⟩) = ⟨0, by norm_num⟩ := Subtype.ext (by simp [t])
    apply sphere_ext_apply <;>
      norm_num [ν, u, A, ht, cliffordMap, cliffordRadius, Real.sqrt_inv]
  rw [← har, ← range_comp]
  ext x
  constructor
  · rintro ⟨⟨ζ, w⟩, hw, rfl⟩
    have hw' : w = ⟨0, by simp⟩ := Subtype.ext hw
    exact ⟨ζ, by rw [hw', h0]; rfl⟩
  · rintro ⟨ζ, rfl⟩
    exact ⟨(ζ, ⟨0, by simp⟩), rfl, h0 ζ⟩

/-- A set that is ambient isotopic to a simple closed curve lying on the Clifford torus is tame. -/
theorem isTame_of_ambientIsotopic_cliffordCurve
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : IsEmbedding γ)
    (hsub : ∀ z, (γ z).1 0 ^ 2 + (γ z).1 1 ^ 2 = (γ z).1 2 ^ 2 + (γ z).1 3 ^ 2)
    (hK : AmbientIsotopic K (range γ)) : IsTame K := by
  choose a b hab using fun z => exists_cliffordMap_eq (γ z) (hsub z)
  have hcomp : (fun x : Circle × Circle => cliffordMap x.1 x.2) ∘ (fun z => (a z, b z)) = γ :=
    funext hab
  have hδ : Continuous fun z => (a z, b z) := by
    rw [isEmbedding_cliffordMap.continuous_iff, hcomp]
    exact hγ.continuous
  have hinj : Function.Injective fun z => (a z, b z) :=
    Function.Injective.of_comp (f := fun x : Circle × Circle => cliffordMap x.1 x.2)
      (hcomp ▸ hγ.injective)
  have h := isTame_image_cliffordMap hδ hinj
  rw [← range_comp, hcomp] at h
  obtain ⟨ν, hν⟩ := h
  obtain ⟨e, -, -, he⟩ := hK
  have hKe : K = (e 1).symm '' range γ := by
    rw [← he, ← image_comp, (e 1).symm_comp_self, image_id]
  refine IsTame.of_isEmbedding (ν := (e 1).symm ∘ ν)
    ((e 1).symm.isEmbedding.comp hν.1) ?_
  rw [image_comp, hν.2.1, hKe]

end Knot
