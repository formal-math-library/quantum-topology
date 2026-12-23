/-
The first homology of the two sides of the surgery along a capped tube.
-/
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.Solvable.MeridianClass
import Mathlib.Topology.CompactOpen

/-!
# The homology of the two sides of the surgery along a capped tube

For a zero-framed capped tube the longitude `φ ↦ (φ, 1)` of the solid torus of the cap is a
meridian of the knot, so it gives the first homology of the surgery.  It also gives that of the
complement of the solid torus: the half of the glued solid torus deforms onto the other side of
the exterior, and that side is a retract of the exterior.

## Main results

* `Knot.CappedTube.IsCapped.bijective_map_solidTorus`: the solid torus of the cap gives the first
  homology of the zero surgery.
* `Knot.CappedTube.IsCapped.exists_longitude`: its longitude gives the first homology of its
  complement.
-/

open CategoryTheory AlgebraicTopology Set Metric Real Topology Function Manifold3 SingularHomology
open scoped Manifold

noncomputable section

namespace Knot.CappedTube.IsCapped

open SphereTube

variable {σ ε c : ℝ} {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} (hT : IsCapped σ ε c T)
include hT

/-- The dividing circle `z = 0` lies in the exterior, on the great sphere. -/
theorem linkPoint_mem_exterior (φ : Circle) {ζ : ℂ} (h0 : ζ.re = 0) (h : ‖ζ‖ ≤ radius ε) :
    linkPoint φ ζ ∈ T.exterior := by
  refine (hT.mem_exterior_iff_of_gap hT.isGap_gap ?_).2 ?_
  · rw [linkPoint_apply_zero, h0, mul_zero, mul_zero]
    exact neg_lt_zero.2 hT.isGap_gap.pos
  · rw [zCoord_linkPoint, wCoord_linkPoint, norm_smul, norm_smul, Circle.norm_coe, mul_one,
      mul_comm (radius ε)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- The longitude of the solid torus of the cap is the dividing circle `z = 0`. -/
theorem solidTorus_one (φ : Circle) : hT.solidTorus (φ, 1) = T.toSurgery
    ⟨linkPoint φ 0, hT.linkPoint_mem_exterior φ rfl
      (norm_zero.trans_le (radius_pos hT.eps_pos).le)⟩ := by
  obtain ⟨x, hx, he⟩ := hT.solidTorus_of_re_nonneg φ (y := 1) norm_one zero_le_one
  rw [he]
  exact congrArg _ (Subtype.ext (by simp [hx, cayley]))

/-- **The dividing circle generates the first homology of the exterior**: it is homotopic there
to a meridian. -/
theorem exists_equator : ∃ μ e : C(Circle, T.exterior),
    (∀ u, (μ u : Sphere₃) = T 0 (0, (u : ℂ))) ∧ (∀ u, (e u : Sphere₃) = linkPoint u 0) ∧
      μ.Homotopic e := by
  have hR := radius_pos hT.eps_pos
  let μ : C(Circle, T.exterior) := ⟨fun u => ⟨T 0 (0, (u : ℂ)),
    T.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge⟩,
    Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _⟩
  let a : C(Circle, T.exterior) := ⟨fun u => ⟨T 0 (π / 2, (u : ℂ)),
    T.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge⟩,
    Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _⟩
  let e : C(Circle, T.exterior) := ⟨fun u => ⟨linkPoint u 0,
    hT.linkPoint_mem_exterior u rfl (norm_zero.trans_le hR.le)⟩,
    Continuous.subtype_mk (continuous_linkPoint.comp (continuous_id.prodMk continuous_const)) _⟩
  refine ⟨μ, e, fun _ => rfl, fun _ => rfl, ContinuousMap.Homotopic.trans (g := a) ?_ ?_⟩
  · exact ⟨{ toFun := fun q => ⟨T 0 ((q.1 : ℝ) * (π / 2), (q.2 : ℂ)),
               T.apply_mem_exterior_iff.2 (Circle.norm_coe q.2).ge⟩
             continuous_toFun := Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
             map_zero_left := fun u => Subtype.ext (by simp [μ])
             map_one_left := fun u => Subtype.ext (by simp [a]) }⟩
  · have hm : ∀ q : unitInterval × Circle,
        linkPoint q.2 (((1 - (q.1 : ℝ)) * radius ε : ℝ) * Complex.I) ∈ T.exterior := fun q =>
      hT.linkPoint_mem_exterior q.2 (by simp) (by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) hR.le)]
        exact mul_le_of_le_one_left hR.le (by linarith [q.1.2.1]))
    refine ⟨{ toFun := fun q => ⟨_, hm q⟩
              continuous_toFun := Continuous.subtype_mk
                (continuous_linkPoint.comp (continuous_snd.prodMk (by fun_prop))) _
              map_zero_left := fun u => Subtype.ext ?_
              map_one_left := fun u => Subtype.ext (by simp [e]) }⟩
    show linkPoint u _ = T 0 (π / 2, (u : ℂ))
    rw [hT.apply_circle (by rw [cos_pi_div_two, mul_zero]; linarith [hT.gap_pos]) u]
    congr 1
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_two,
      sin_pi_div_two]
    simp

/-- The longitude of the solid torus gives the first homology of the zero surgery. -/
theorem bijective_map_solidTorus_one (hz : T.IsZeroFramed) : Bijective (integralH1.map
    (hT.solidTorus.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ 1)))) := by
  obtain ⟨μ, e, hμ, he, hμe⟩ := hT.exists_equator
  have hvia : IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) T.toSurgery (fun _ => T.newTorus) := by
    refine ⟨fun _ u => T.framingTorus (u, 1), fun i u => ?_, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
      rw [T.framingTorus_exp, tubeCurve_exp]
      simp
    · have h := isDehnFillingGluing_gluedSpace_of_unique (ι := Fin 1)
        T.isClosedEmbedding_framingTorus
      rwa [show (fun _ : Fin 1 => range T.framingTorus) =
        fun i => Subtype.val ⁻¹' T.boundaryTorus i from funext fun i => by
          rw [Subsingleton.elim i 0, T.range_framingTorus]] at h
  have h := hvia.bijective_map_meridian T.isDehnSurgery_zeroSurgerySpace hz μ hμ
    (T.toSurgery.comp μ) fun _ => rfl
  rwa [integralH1.map_eq_of_homotopic (ContinuousMap.Homotopic.comp (.refl T.toSurgery) hμe),
    show T.toSurgery.comp e = hT.solidTorus.comp ((ContinuousMap.id Circle).prodMk
      (ContinuousMap.const _ 1)) from ContinuousMap.ext fun u =>
        (congrArg T.toSurgery (Subtype.ext (he u))).trans (hT.solidTorus_one u).symm] at h

/-- **The solid torus of the cap gives the first homology of the zero surgery.** -/
theorem bijective_map_solidTorus (hz : T.IsZeroFramed) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom hT.solidTorus)) :=
  integralH1.bijective_map_of_circle_prod hT.solidTorus (hT.bijective_map_solidTorus_one hz)

/-- **The other side is a retract of the exterior.** -/
theorem exists_retraction : ∃ r : C(T.exterior, {x : T.exterior // σ * x.1.1 0 ≤ 0}),
    ∀ x : T.exterior, ∀ hx : σ * x.1.1 0 ≤ 0, r x = ⟨x, hx⟩ := by
  classical
  let v : T.exterior → EuclideanSpace ℝ (Fin 4) := fun x =>
    x.1.1 + (σ * min (σ * x.1.1 0) 0 - x.1.1 0) • EuclideanSpace.single 0 1
  have hvc : Continuous v := by fun_prop
  have hv0 : ∀ x, v x 0 = σ * min (σ * x.1.1 0) 0 := fun x => by simp [v]
  have hvi : ∀ x (i : Fin 4), i ≠ 0 → v x i = x.1.1 i := fun x i hi => by simp [v, hi]
  have hw : ∀ x, wCoord (v x) = wCoord x.1.1 := fun x =>
    Complex.ext (hvi x 2 (by decide)) (hvi x 3 (by decide))
  have hid : ∀ x, σ * x.1.1 0 ≤ 0 → v x = x.1.1 := fun x hx => by
    simp [v, min_eq_left hx, ← mul_assoc, hT.sigma]
  have hne : ∀ x, v x ≠ 0 := fun x h => by
    rcases le_or_gt (σ * x.1.1 0) 0 with hx | hx
    · rw [hid x hx] at h
      exact ne_zero_of_mem_unit_sphere x.1 h
    · refine hT.wCoord_ne_zero hT.isGap_gap
        ((neg_lt_zero.2 hT.isGap_gap.pos).trans hx) x.2 ?_
      rw [← hw x, h]
      exact Complex.ext (by simp [wCoord]) (by simp [wCoord])
  let f : T.exterior → Sphere₃ := fun x => ⟨‖v x‖⁻¹ • v x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))])⟩
  have hf0 : ∀ x, σ * (f x).1 0 ≤ 0 := fun x => by
    show σ * (‖v x‖⁻¹ * v x 0) ≤ 0
    rw [hv0, show σ * (‖v x‖⁻¹ * (σ * min (σ * x.1.1 0) 0)) =
      ‖v x‖⁻¹ * min (σ * x.1.1 0) 0 by
        linear_combination (‖v x‖⁻¹ * min (σ * x.1.1 0) 0) * hT.sigma]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_right _ _)
  have hfid : ∀ x : T.exterior, σ * x.1.1 0 ≤ 0 → f x = x.1 := fun x hx => Subtype.ext (by
    show ‖v x‖⁻¹ • v x = x.1.1
    rw [hid x hx, mem_sphere_zero_iff_norm.1 x.1.2, inv_one, one_smul])
  have hmem : ∀ x, f x ∈ T.exterior := fun x => by
    rcases le_or_gt (σ * x.1.1 0) 0 with hx | hx
    · rw [hfid x hx]
      exact x.2
    have hgap : -hT.gap < σ * x.1.1 0 := (neg_lt_zero.2 hT.isGap_gap.pos).trans hx
    have h1 := (hT.mem_exterior_iff_of_gap hT.isGap_gap hgap).1 x.2
    have hv : v x 0 = 0 := by rw [hv0, min_eq_right hx.le, mul_zero]
    refine (hT.mem_exterior_iff_of_gap hT.isGap_gap ?_).2 ?_
    · show -hT.gap < σ * (‖v x‖⁻¹ * v x 0)
      rw [hv, mul_zero, mul_zero]
      exact neg_lt_zero.2 hT.isGap_gap.pos
    · show ‖zCoord (‖v x‖⁻¹ • v x)‖ ≤ radius ε * ‖wCoord (‖v x‖⁻¹ • v x)‖
      have hs : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)),
          zCoord (a • y) = a • zCoord y ∧ wCoord (a • y) = a • wCoord y := fun a y =>
        ⟨Complex.ext (by simp [zCoord]) (by simp [zCoord]),
          Complex.ext (by simp [wCoord]) (by simp [wCoord])⟩
      rw [(hs _ _).1, (hs _ _).2, norm_smul, norm_smul, hw, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (norm_nonneg _)
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm (zCoord x.1.1))
      rw [show zCoord (v x) = ((zCoord x.1.1).im : ℂ) * Complex.I from
        Complex.ext (by simp [zCoord, hv]) (by simp [zCoord, hvi x 1 (by decide)]),
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hfc : Continuous fun x => (⟨f x, hmem x⟩ : T.exterior) :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((hvc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hvc) _) _
  exact ⟨⟨fun x => ⟨⟨f x, hmem x⟩, hf0 x⟩, hfc.subtype_mk _⟩,
    fun x hx => Subtype.ext (Subtype.ext (hfid x hx))⟩

/-- **The glued half solid torus deforms into the exterior**, inside the complement of the solid
torus of the cap. -/
theorem exists_push : ∃ H : C(unitInterval × T.ZeroSurgerySpace, T.ZeroSurgerySpace),
    (∀ m, H (0, m) = m) ∧ (∀ s x, H (s, T.toSurgery x) = T.toSurgery x) ∧
      ∀ m ∈ (hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ,
        (∀ s, H (s, m) ∈ (hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ) ∧
          H (1, m) ∈ range T.toSurgery := by
  classical
  let g : ℂ → ℝ := fun z => √(1 - z.im ^ 2) - |z.re|
  have hg0 : ∀ z : ℂ, ‖z‖ ≤ 1 → |z.re| ≤ √(1 - z.im ^ 2) := fun z hz => by
    refine Real.abs_le_sqrt ?_
    have := pow_le_one₀ (n := 2) (norm_nonneg z) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  let push : ℝ → ℂ → ℂ := fun s z => ((z.re - σ * s * g z : ℝ) : ℂ) + z.im * Complex.I
  have hpush : ∀ (s : unitInterval) (z : ℂ), ‖z‖ ≤ 1 → σ * (push s z).re = σ * z.re - s * g z ∧
      (push s z).im = z.im ∧ ‖push s z‖ ≤ 1 := by
    intro s z hz
    have hre : σ * (push s z).re = σ * z.re - s * g z := by
      simp [push]
      linear_combination -((s : ℝ) * g z) * hT.sigma
    refine ⟨hre, by simp [push], ?_⟩
    have habs : |σ * z.re| = |z.re| := by
      rcases mul_self_eq_one_iff.1 hT.sigma with h | h <;> simp [h]
    have hg : |σ * z.re - s * g z| ≤ √(1 - z.im ^ 2) := by
      have h1 := hg0 z hz
      have h2 := abs_le.1 habs.le
      rw [abs_le]
      constructor <;> nlinarith [s.2.1, s.2.2, show g z = √(1 - z.im ^ 2) - |z.re| from rfl]
    have h1 : 0 ≤ 1 - z.im ^ 2 := by
      nlinarith [Complex.abs_im_le_norm z, sq_abs z.im, abs_nonneg z.im]
    have h2 : (push s z).re ^ 2 ≤ 1 - z.im ^ 2 := by
      rw [← Real.sq_sqrt h1, show (push s z).re ^ 2 = (σ * z.re - s * g z) ^ 2 by
        rw [← hre]; linear_combination -((push s z).re ^ 2) * hT.sigma, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    have him : (push s z).im = z.im := by simp [push]
    rw [him]
    linarith
  let F : C(T.exterior, C(unitInterval, T.ZeroSurgerySpace)) :=
    (T.toSurgery.comp ContinuousMap.fst).curry
  let G : C(closedBall (0 : ℂ) 1 × Circle, C(unitInterval, T.ZeroSurgerySpace)) :=
    ContinuousMap.curry ⟨fun q => T.newTorus (⟨push q.2 q.1.1,
      mem_closedBall_zero_iff.2 (hpush q.2 _ (mem_closedBall_zero_iff.1 q.1.1.2)).2.2⟩, q.1.2),
      T.newTorus.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))⟩
  have hseam : ∀ y, F (T.framingTorus y) = G (torusToSolidTorus y) := fun y => by
    ext s
    show T.toSurgery (T.framingTorus y) = T.newTorus _
    have hy : ‖((torusToSolidTorus y).1 : ℂ)‖ = 1 := Circle.norm_coe y.1
    have hg : g ((torusToSolidTorus y).1 : ℂ) = 0 := by
      have h := hy
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h
      show √(1 - _ ^ 2) - |_| = 0
      rw [show 1 - ((torusToSolidTorus y).1 : ℂ).im ^ 2 =
        ((torusToSolidTorus y).1 : ℂ).re ^ 2 by linarith, Real.sqrt_sq_eq_abs, sub_self]
    refine (GluedSpace.inl_seam y).trans (congrArg T.newTorus (Prod.ext (Subtype.ext ?_) rfl))
    show _ = push s _
    simp [push, hg]
  let D : C(T.ZeroSurgerySpace, C(unitInterval, T.ZeroSurgerySpace)) :=
    ⟨GluedSpace.desc F G hseam, GluedSpace.continuous_desc _ F.continuous G.continuous⟩
  refine ⟨D.uncurry.comp ⟨Prod.swap, continuous_swap⟩, fun m => ?_, fun s x => rfl, ?_⟩
  · rcases T.surgery_cases m with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · rfl
    · show T.newTorus _ = T.newTorus p
      refine congrArg _ (Prod.ext (Subtype.ext ?_) rfl)
      simp [push]
  intro m hm
  rcases T.surgery_cases m with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨fun _ => hm, mem_range_self x⟩
  have hp := mem_closedBall_zero_iff.1 p.1.2
  have hp0 := (hT.newTorus_notMem_image_iff p).1 hm
  have habs : |(p.1 : ℂ).re| = -(σ * (p.1 : ℂ).re) := by
    rw [← abs_of_nonpos hp0]
    rcases mul_self_eq_one_iff.1 hT.sigma with h | h <;> simp [h]
  refine ⟨fun s => ?_, ?_⟩
  · show T.newTorus (⟨push s p.1, _⟩, p.2) ∈ _
    rw [hT.newTorus_notMem_image_iff]
    show σ * (push s (p.1 : ℂ)).re ≤ 0
    rw [(hpush s _ hp).1]
    nlinarith [s.2.1, hg0 _ hp, show g (p.1 : ℂ) = √(1 - (p.1 : ℂ).im ^ 2) - |(p.1 : ℂ).re|
      from rfl]
  · obtain ⟨h1, h2, -⟩ := hpush 1 _ hp
    rw [Set.Icc.coe_one] at h1 h2
    have hn : ‖push 1 (p.1 : ℂ)‖ = 1 := by
      have hs : σ * (push 1 (p.1 : ℂ)).re = -√(1 - (p.1 : ℂ).im ^ 2) := by
        rw [h1]
        show _ - 1 * (√(1 - (p.1 : ℂ).im ^ 2) - |(p.1 : ℂ).re|) = _
        linarith
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, h2]
      have hnn : 0 ≤ 1 - (p.1 : ℂ).im ^ 2 := by
        nlinarith [Complex.abs_im_le_norm (p.1 : ℂ), sq_abs (p.1 : ℂ).im, abs_nonneg (p.1 : ℂ).im]
      linear_combination (σ * (push 1 (p.1 : ℂ)).re - √(1 - (p.1 : ℂ).im ^ 2)) * hs +
        Real.sq_sqrt hnn - ((push 1 (p.1 : ℂ)).re ^ 2) * hT.sigma
    refine ⟨T.framingTorus (⟨_, mem_sphere_zero_iff_norm.2 hn⟩, p.2), ?_⟩
    exact (GluedSpace.inl_seam _).trans (congrArg T.newTorus (Prod.ext (Subtype.ext rfl) rfl))

/-- **The longitude of the solid torus gives the first homology of its complement.** -/
theorem exists_longitude (hz : T.IsZeroFramed) :
    ∃ c' : C(Circle, ↥(hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ),
      (∀ u, (c' u : T.ZeroSurgerySpace) = hT.solidTorus (u, 1)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c')) := by
  obtain ⟨μ, e, hμ, he, hμe⟩ := hT.exists_equator
  obtain ⟨r, hr⟩ := hT.exists_retraction
  obtain ⟨H, hH0, hH1, hH⟩ := hT.exists_push
  set C := (hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ
  let E := {x : T.exterior // σ * x.1.1 0 ≤ 0}
  let i : C(E, C) := ⟨fun x => ⟨T.toSurgery x.1, (hT.toSurgery_notMem_image_iff x.1).2 x.2⟩,
    (T.toSurgery.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have he0 : ∀ u, σ * (e u).1.1 0 ≤ 0 := fun u => by simp [he, linkPoint_apply_zero]
  refine ⟨i.comp (r.comp e), fun u => ?_, ?_⟩
  · show T.toSurgery (r (e u)).1 = _
    rw [hr _ (he0 u), hT.solidTorus_one]
    exact congrArg _ (Subtype.ext (he u))
  refine integralH1.bijective_map_of_surjective_of_comp (c := i.comp (r.comp e))
    ⟨Subtype.val, continuous_subtype_val⟩ ?_ ?_
  · rw [integralH1.map_comp, integralH1.map_comp, LinearMap.coe_comp, LinearMap.coe_comp]
    refine Surjective.comp ?_ (Surjective.comp ?_ ?_)
    · let ψ := T.isClosedEmbedding_toSurgery.isEmbedding.toHomeomorph
      have hψ : ∀ m : C, T.toSurgery (ψ.symm ⟨_, (hH _ m.2).2⟩) = H (1, m.1) := fun m =>
        congrArg Subtype.val (ψ.apply_symm_apply ⟨_, (hH _ m.2).2⟩)
      let k : C(C, E) := ⟨fun m => ⟨ψ.symm ⟨_, (hH _ m.2).2⟩,
        (hT.toSurgery_notMem_image_iff _).1 ((hψ m).symm ▸ (hH _ m.2).1 1)⟩,
        Continuous.subtype_mk (ψ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)) _⟩
      refine integralH1.surjective_map_of_comp_homotopic_id (g := k)
        (ContinuousMap.Homotopic.symm ?_)
      exact ⟨{ toFun := fun q => ⟨H (q.1, q.2.1), (hH _ q.2.2).1 q.1⟩
               continuous_toFun := Continuous.subtype_mk (by fun_prop) _
               map_zero_left := fun m => Subtype.ext (hH0 m)
               map_one_left := fun m => Subtype.ext (hψ m).symm }⟩
    · refine integralH1.surjective_map_of_comp_homotopic_id
        (g := ⟨Subtype.val, continuous_subtype_val⟩) ?_
      rw [show r.comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id E from
        ContinuousMap.ext fun x => hr x.1 x.2]
    · rw [← integralH1.map_eq_of_homotopic hμe]
      exact T.surjective_map_meridian_exterior μ hμ
  · rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(C, T.ZeroSurgerySpace)).comp
        (i.comp (r.comp e)) =
      hT.solidTorus.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ 1)) from
      ContinuousMap.ext fun u => by
        show T.toSurgery (r (e u)).1 = hT.solidTorus (u, 1)
        rw [hr _ (he0 u), hT.solidTorus_one]
        exact congrArg _ (Subtype.ext (he u))]
    exact hT.bijective_map_solidTorus_one hz

end Knot.CappedTube.IsCapped
