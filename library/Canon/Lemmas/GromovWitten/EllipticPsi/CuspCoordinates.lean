/-
Coordinates at the nodes of a limit of tori.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.ExtendCoordinates
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Coordinates

/-!
# Coordinates at the nodes of a limit of tori

The limit of tori with three marks, two of which collide, is a sphere with the points `0` and `∞`
glued and a second sphere glued at a point `a` of the unit circle.  We give coordinates at these
four points.

## Main definitions

* `GromovWitten.cuspNode`, `GromovWitten.cuspCoord`.

## Main results

* `GromovWitten.isCoordinateSystem_cuspCoord`, `GromovWitten.mem_core_cuspCoord`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The coordinate `c (w - a)` of the sphere at `a`. -/
def pointCoord (a : ℂ) {c : ℂ} (hc : c ≠ 0) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  chartZero.transHomeomorph (affineHomeomorph (-(c * a)) hc)

variable {a c : ℂ} (hc : c ≠ 0)

theorem pointCoord_symm_apply (v : ℂ) :
    (pointCoord a hc).symm v = ((a + v / c : ℂ) : OnePoint ℂ) := by
  show chartZero.symm (c⁻¹ * (-(-(c * a)) + v)) = _
  rw [chartZero_symm_apply]
  exact congrArg _ (by field_simp)

theorem coe_mem_pointCoord_image {S : Set ℂ} {w : ℂ} :
    (w : OnePoint ℂ) ∈ (pointCoord a hc).symm '' S ↔ c * (w - a) ∈ S := by
  constructor
  · rintro ⟨v, hv, he⟩
    rw [pointCoord_symm_apply, OnePoint.coe_eq_coe] at he
    subst he
    rwa [add_sub_cancel_left, mul_div_cancel₀ _ hc]
  · exact fun h => ⟨_, h, by rw [pointCoord_symm_apply, OnePoint.coe_eq_coe]; field_simp; ring⟩

theorem pointCoord_mem : pointCoord a hc ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) ∧
    (a : OnePoint ℂ) ∈ (pointCoord a hc).source ∧ pointCoord a hc a = 0 ∧
      (pointCoord a hc).target = univ := by
  refine ⟨transHomeomorph_affine_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas chartZero_mem_atlas) _ _, ?_, ?_, ?_⟩
  · show (a : OnePoint ℂ) ∈ chartZero.source
    simp [chartZero_source]
  · show -(c * a) + c * chartZero a = 0
    rw [chartZero_coe, neg_add_cancel]
  · simp [pointCoord, chartZero_target]

/-- The two pairs of points: `0` and `∞` on the first sphere, and `a` on it with `∞` on the
second. -/
def cuspNode (a : ℂ) : Bool → (OnePoint ℂ ⊕ OnePoint ℂ) × (OnePoint ℂ ⊕ OnePoint ℂ)
  | false => (Sum.inl ((0 : ℂ) : OnePoint ℂ), Sum.inl OnePoint.infty)
  | true => (Sum.inl (a : OnePoint ℂ), Sum.inr OnePoint.infty)

variable (a) in
/-- The coordinates at the pairs. -/
def cuspCoord : Bool × Bool → OpenPartialHomeomorph (OnePoint ℂ ⊕ OnePoint ℂ) ℂ
  | (false, false) => (nearCoord 0).lift_openEmbedding IsOpenEmbedding.inl
  | (false, true) => farCoord.lift_openEmbedding IsOpenEmbedding.inl
  | (true, false) => (pointCoord a hc).lift_openEmbedding IsOpenEmbedding.inl
  | (true, true) => farCoord.lift_openEmbedding IsOpenEmbedding.inr

/-- **The coordinates form a system.** -/
theorem isCoordinateSystem_cuspCoord (ha : ‖a‖ = 1) (hc4 : 4 ≤ ‖c‖) :
    IsCoordinateSystem (fun p : Bool × Bool => cond p.2 (cuspNode a p.1).2 (cuspNode a p.1).1)
      (cuspCoord a hc) := by
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  have key : ∀ {j : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j)
      (he : IsOpenEmbedding j) {φ : OpenPartialHomeomorph (OnePoint ℂ) ℂ} {y : OnePoint ℂ},
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) ∧ y ∈ φ.source ∧ φ y = 0 ∧
        φ.target = univ →
      φ.lift_openEmbedding he ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ ⊕ OnePoint ℂ) ∧
        j y ∈ (φ.lift_openEmbedding he).source ∧ φ.lift_openEmbedding he (j y) = 0 ∧
          closedBall 0 1 ⊆ (φ.lift_openEmbedding he).target := by
    rintro j hj he φ y ⟨h1, h2, h3, h4⟩
    exact ⟨lift_openEmbedding_mem_maximalAtlas hj _ h1, mem_image_of_mem _ h2,
      (φ.lift_openEmbedding_apply _).trans h3, (subset_univ _).trans h4.ge⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩
    · exact key hl IsOpenEmbedding.inl (sphereCoord_mem.2 0)
    · exact key hl IsOpenEmbedding.inl sphereCoord_mem.1
    · exact key hl IsOpenEmbedding.inl (pointCoord_mem hc)
    · exact key hr IsOpenEmbedding.inr sphereCoord_mem.1
  -- the discs
  have hP : ∀ s, (cuspCoord a hc s).symm '' closedBall 0 1 =
      match s with
      | (false, false) => Sum.inl '' ((nearCoord 0).symm '' closedBall 0 1)
      | (false, true) => Sum.inl '' (farCoord.symm '' closedBall 0 1)
      | (true, false) => Sum.inl '' ((pointCoord a hc).symm '' closedBall 0 1)
      | (true, true) => Sum.inr '' (farCoord.symm '' closedBall 0 1) := by
    rintro ⟨_ | _, _ | _⟩
    exacts [image_comp Sum.inl _ _, image_comp Sum.inl _ _, image_comp Sum.inl _ _,
      image_comp Sum.inr _ _]
  have hlr : ∀ A B : Set (OnePoint ℂ), Disjoint (Sum.inl '' A) (Sum.inr '' B) := fun A B =>
    Set.disjoint_left.2 fun _ ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
  have hll : ∀ {A B : Set (OnePoint ℂ)}, Disjoint A B →
      Disjoint (Sum.inl '' A : Set (OnePoint ℂ ⊕ OnePoint ℂ)) (Sum.inl '' B) := fun h =>
    (disjoint_image_iff Sum.inl_injective).2 h
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hv : ∀ v ∈ closedBall (0 : ℂ) 1, ‖v / c‖ ≤ 1 / 4 := fun v hv => by
    rw [norm_div, div_le_iff₀ hc0]
    linarith [mem_closedBall_zero_iff.1 hv]
  have h01 : Disjoint ((nearCoord 0).symm '' closedBall (0 : ℂ) 1)
      (farCoord.symm '' closedBall 0 1) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ h
    rw [nearCoord_symm_apply, coe_mem_farCoord_image, mem_closedBall_zero_iff, norm_div,
      div_le_one (norm_pos_iff.2 h.1), Complex.norm_ofNat, zero_add, norm_div,
      Complex.norm_ofNat] at h
    linarith [mem_closedBall_zero_iff.1 hv, h.2]
  have h02 : Disjoint ((nearCoord 0).symm '' closedBall (0 : ℂ) 1)
      ((pointCoord a hc).symm '' closedBall 0 1) := by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨v, hv', rfl⟩ h
    rw [pointCoord_symm_apply, coe_mem_nearCoord_image, sub_zero, mem_closedBall_zero_iff,
      norm_mul, Complex.norm_ofNat] at h
    have := norm_sub_norm_le a (-(v / c))
    rw [norm_neg, sub_neg_eq_add, ha] at this
    linarith [hv v hv']
  have h12 : Disjoint (farCoord.symm '' closedBall (0 : ℂ) 1)
      ((pointCoord a hc).symm '' closedBall 0 1) := by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨v, hv', rfl⟩ h
    rw [pointCoord_symm_apply, coe_mem_farCoord_image, mem_closedBall_zero_iff, norm_div,
      div_le_one (norm_pos_iff.2 h.1), Complex.norm_ofNat] at h
    linarith [hv v hv', norm_add_le a (v / c), h.2]
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hst <;> first | exact absurd rfl hst | skip
  all_goals rw [Function.onFun, hP, hP]
  exacts [hll h01, hll h02, hlr _ _, hll h01.symm, hll h12, hlr _ _, hll h02.symm, hll h12.symm,
    hlr _ _, (hlr _ _).symm, (hlr _ _).symm, (hlr _ _).symm]

/-- The finite points of the spheres outside the discs at the pairs. -/
theorem mem_core_cuspCoord {y : OnePoint ℂ ⊕ OnePoint ℂ} {r : ℝ} (hr : 0 < r) :
    y ∈ core (cuspCoord a hc) r ↔
      (∃ w : ℂ, y = Sum.inl (w : OnePoint ℂ) ∧ r ≤ 4 * ‖w‖ ∧ ‖w‖ * r ≤ 4 ∧ r ≤ ‖c‖ * ‖w - a‖) ∨
        ∃ w : ℂ, y = Sum.inr (w : OnePoint ℂ) ∧ ‖w‖ * r ≤ 4 := by
  have hfar : ∀ {w : ℂ}, (w : OnePoint ℂ) ∈ farCoord.symm '' ball 0 r ↔ 4 < ‖w‖ * r := by
    intro w
    rw [coe_mem_farCoord_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨hw, h⟩
      rwa [norm_div, Complex.norm_ofNat, div_lt_iff₀ (norm_pos_iff.2 hw), mul_comm] at h
    · intro h
      have hw : w ≠ 0 := fun e => by
        rw [e, norm_zero, zero_mul] at h
        linarith
      exact ⟨hw, by rwa [norm_div, Complex.norm_ofNat, div_lt_iff₀ (norm_pos_iff.2 hw), mul_comm]⟩
  have hinf : OnePoint.infty ∈ farCoord.symm '' ball (0 : ℂ) r :=
    ⟨0, mem_ball_self hr, by simp [farCoord_symm_apply]⟩
  have hmem : ∀ {j : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ} (he : IsOpenEmbedding j)
      (φ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (x : OnePoint ℂ),
      j x ∈ (φ.lift_openEmbedding he).symm '' ball 0 r ↔ x ∈ φ.symm '' ball 0 r := by
    intro j he φ x
    rw [show (φ.lift_openEmbedding he).symm '' ball 0 r = j '' (φ.symm '' ball 0 r) from
      image_comp j _ _]
    exact he.injective.mem_set_image
  have hne : ∀ {j j' : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ} (he : IsOpenEmbedding j)
      (_ : ∀ x y, j x ≠ j' y) (φ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (x : OnePoint ℂ),
      j' x ∉ (φ.lift_openEmbedding he).symm '' ball 0 r := by
    rintro j j' he h φ x ⟨v, -, hv⟩
    exact h _ _ hv
  have hcore : y ∈ core (cuspCoord a hc) r ↔
      y ∉ (cuspCoord a hc (false, false)).symm '' ball 0 r ∧
      y ∉ (cuspCoord a hc (false, true)).symm '' ball 0 r ∧
      y ∉ (cuspCoord a hc (true, false)).symm '' ball 0 r ∧
      y ∉ (cuspCoord a hc (true, true)).symm '' ball 0 r := by
    refine ⟨fun h => ⟨h _, h _, h _, h _⟩, ?_⟩
    rintro ⟨h1, h2, h3, h4⟩ ⟨_ | _, _ | _⟩
    exacts [h1, h2, h3, h4]
  rw [hcore]
  rcases y with x | x
  · have h4 : Sum.inl x ∉ (cuspCoord a hc (true, true)).symm '' ball 0 r :=
      hne IsOpenEmbedding.inr (fun _ _ => Sum.inr_ne_inl) _ x
    simp only [h4, not_false_eq_true, and_true]
    simp only [cuspCoord, hmem, Sum.inl.injEq, reduceCtorEq, false_and, exists_false, or_false]
    induction x using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h.2.1 hinf) ?_
      rintro ⟨w, hw, -⟩
      exact OnePoint.infty_ne_coe w hw
    | coe w =>
      rw [hfar, coe_mem_nearCoord_image, coe_mem_pointCoord_image, mem_ball_zero_iff,
        mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_ofNat, sub_zero, not_lt, not_lt,
        not_lt]
      exact ⟨fun h => ⟨w, rfl, h⟩, fun ⟨w', h, h'⟩ => OnePoint.coe_eq_coe.1 h ▸ h'⟩
  · have h' : ∀ s, s ≠ (true, true) → Sum.inr x ∉ (cuspCoord a hc s).symm '' ball 0 r := by
      rintro ⟨_ | _, _ | _⟩ hs
      all_goals first
        | exact hne IsOpenEmbedding.inl (fun _ _ => Sum.inl_ne_inr) _ x
        | exact absurd rfl hs
    simp only [h' (false, false) (by simp), h' (false, true) (by simp), h' (true, false) (by simp),
      not_false_eq_true, true_and]
    simp only [cuspCoord, hmem, Sum.inr.injEq, reduceCtorEq, false_and, exists_false, false_or]
    induction x using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h hinf) ?_
      rintro ⟨w, hw, -⟩
      exact OnePoint.infty_ne_coe w hw
    | coe w =>
      rw [hfar, not_lt]
      exact ⟨fun h => ⟨w, rfl, h⟩, fun ⟨w', h, h'⟩ => OnePoint.coe_eq_coe.1 h ▸ h'⟩

/-- Points of the circles of radius `r` round the four points. -/
theorem mem_rim_cuspCoord {w : ℂ} {r : ℝ} :
    (4 * ‖w‖ = r → Sum.inl (w : OnePoint ℂ) ∈ rim (cuspCoord a hc (false, false)) r) ∧
    (‖w‖ * r = 4 → Sum.inl (w : OnePoint ℂ) ∈ rim (cuspCoord a hc (false, true)) r) ∧
    (‖c‖ * ‖w - a‖ = r → Sum.inl (w : OnePoint ℂ) ∈ rim (cuspCoord a hc (true, false)) r) ∧
    (‖w‖ * r = 4 → Sum.inr (w : OnePoint ℂ) ∈ rim (cuspCoord a hc (true, true)) r) := by
  have hfar : ‖w‖ * r = 4 → (w : OnePoint ℂ) ∈ farCoord.symm '' sphere 0 r := fun h => by
    have hw : w ≠ 0 := fun e => by simp [e] at h
    refine coe_mem_farCoord_image.2 ⟨hw, mem_sphere_zero_iff_norm.2 ?_⟩
    rw [norm_div, Complex.norm_ofNat, div_eq_iff (norm_ne_zero_iff.2 hw), mul_comm, h]
  have hrim : ∀ {j : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ} (he : IsOpenEmbedding j)
      {φ : OpenPartialHomeomorph (OnePoint ℂ) ℂ} {x : OnePoint ℂ}, x ∈ φ.symm '' sphere 0 r →
      j x ∈ rim (φ.lift_openEmbedding he) r := by
    rintro j he φ _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  refine ⟨fun h => hrim IsOpenEmbedding.inl (coe_mem_nearCoord_image.2 ?_),
    fun h => hrim IsOpenEmbedding.inl (hfar h),
    fun h => hrim IsOpenEmbedding.inl ((coe_mem_pointCoord_image hc).2 ?_),
    fun h => hrim IsOpenEmbedding.inr (hfar h)⟩
  · rw [sub_zero, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat, h]
  · rw [mem_sphere_zero_iff_norm, norm_mul, h]

end GromovWitten
