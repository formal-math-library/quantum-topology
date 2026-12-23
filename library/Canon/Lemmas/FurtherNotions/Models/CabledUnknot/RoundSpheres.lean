/-
Round spheres about the origin in the hyperplane `x₃ = 0` of four-space.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Barrel
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Models.StatementNotions.Torus.AddClosed

/-!
# Round spheres

The sphere of radius `r` about the origin in the hyperplane `x₃ = 0` of `ℝ⁴`, with either
orientation and framed by a constant field across the hyperplane, is a surface.

## Main definitions and results

* `FurtherNotions.roundSphere r`: the sphere.
* `FurtherNotions.exists_roundSurface`: the surface.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set
open Lasagna Lasagna.TubeNeck

noncomputable section

namespace FurtherNotions

/-- The sphere of radius `r` about the origin in the hyperplane `x₃ = 0`. -/
def roundSphere (r : ℝ) : Set Space := {x | ‖x‖ = r ∧ x 3 = 0}

/-- The positive bases of the sphere with the orientation `ε`: outward vector first for `ε = 1`. -/
def roundFrames (r ε : ℝ) : Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) :=
  {q | ∃ x ∈ roundSphere r, ∃ u u' : Space, u 3 = 0 ∧ u' 3 = 0 ∧ ⟪x, u⟫ = 0 ∧ ⟪x, u'⟫ = 0 ∧
    0 < ε * triple x u u' ∧ q = (⟨x, u⟩, ⟨x, u'⟩)}

/-- The constant field across the hyperplane, along a set. -/
def acrossField (κ : ℝ) (X : Set Space) : Set (TangentBundle (𝓡 4) Space) :=
  (fun x => (⟨x, κ • EuclideanSpace.single 3 1⟩ : TangentBundle (𝓡 4) Space)) '' X

/-- The similarity onto the hyperplane, composed with a reflection for `ε = -1`. -/
def roundMap (r ε : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[r * (ε * y 0), r * y 1, r * y 2, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring }

theorem roundMap_apply (r ε : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    roundMap r ε y = !₂[r * (ε * y 0), r * y 1, r * y 2, 0] := rfl

theorem inner_roundMap (r : ℝ) {ε : ℝ} (hε : ε * ε = 1) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪roundMap r ε x, roundMap r ε y⟫ = r ^ 2 * ⟪x, y⟫ := by
  simp only [roundMap_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val]
  linear_combination (r ^ 2 * x 0 * y 0) * hε

theorem triple_roundMap (r ε : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
    triple (roundMap r ε x) (roundMap r ε y) (roundMap r ε z) =
      r ^ 3 * (ε * triple (flat x) (flat y) (flat z)) := by
  simp only [triple, roundMap_apply, (flat_apply _).1, (flat_apply _).2.1, (flat_apply _).2.2.1,
    Matrix.cons_val]
  ring

/-- **Round spheres are surfaces**, with either orientation. -/
theorem exists_roundSurface {r : ℝ} (hr : 0 < r) {κ : ℝ} (hκ : κ ≠ 0) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ S : Surface (𝓡 4) Space, S.carrier = roundSphere r ∧ S.boundary = ∅ ∧
      S.normal = acrossField κ (roundSphere r) ∧ S.frames = roundFrames r ε := by
  have hnorm : ∀ y, ‖roundMap r ε y‖ = r * ‖y‖ := fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq,
      inner_roundMap r hε, real_inner_self_eq_norm_sq, mul_pow]
  have h3 : ∀ y, roundMap r ε y 3 = 0 := fun y => rfl
  have hinv : ∀ x : Space, x 3 = 0 → ∃ y, roundMap r ε y = x := fun x hx => by
    refine ⟨!₂[ε * (x 0 / r), x 1 / r, x 2 / r], ?_⟩
    rw [roundMap_apply]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val]
      rw [← mul_assoc ε, hε, one_mul, mul_div_cancel₀ _ hr.ne']
    · simp [mul_div_cancel₀ _ hr.ne']
    · simp [mul_div_cancel₀ _ hr.ne']
    · simp [hx]
  have hinj : ∀ y, roundMap r ε y = 0 → y = 0 := fun y hy => by
    have h := hnorm y
    rw [hy, norm_zero, eq_comm, mul_eq_zero, or_iff_right hr.ne', norm_eq_zero] at h
    exact h
  have hcar : roundMap r ε '' sphere 0 1 = roundSphere r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rw [hnorm, mem_sphere_zero_iff_norm.1 hy, mul_one], h3 y⟩
    · rintro ⟨hx, hx3⟩
      obtain ⟨y, rfl⟩ := hinv x hx3
      rw [hnorm, mul_eq_left₀ hr.ne'] at hx
      exact ⟨y, mem_sphere_zero_iff_norm.2 hx, rfl⟩
  obtain ⟨S, hSc, hSb, hSn, hSf⟩ := exists_sphereSurface (f := roundMap r ε)
    (roundMap r ε).contDiff.contDiffOn
    (fun p _ q _ h => sub_eq_zero.1 (hinj _ (by rw [map_sub, h, sub_self])))
    (fun p w _ _ h => hinj w (by rwa [ContinuousLinearMap.fderiv] at h))
    (κ • EuclideanSpace.single 3 1) fun p w _ h => hκ (by
      have := congrArg (fun x : Space => x 3) h
      simpa [ContinuousLinearMap.fderiv, h3] using this.symm)
  refine ⟨S, hSc.trans hcar, hSb, by rw [hSn, hSc, hcar]; rfl, hSf.trans ?_⟩
  ext q
  constructor
  · rintro ⟨p, w, w', hp, hw, hw', ht, rfl⟩
    refine ⟨_, hcar ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hp), roundMap r ε w,
      roundMap r ε w', h3 w, h3 w', by rw [inner_roundMap r hε, hw, mul_zero],
      by rw [inner_roundMap r hε, hw', mul_zero], ?_, by simp only [ContinuousLinearMap.fderiv]⟩
    rw [triple_roundMap, show ε * (r ^ 3 * (ε * triple (flat p) (flat w) (flat w'))) =
      (ε * ε) * (r ^ 3 * triple (flat p) (flat w) (flat w')) by ring, hε, one_mul]
    exact mul_pos (pow_pos hr 3) ht
  · rintro ⟨x, hx, u, u', hu, hu', hxu, hxu', ht, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hcar.superset hx
    obtain ⟨w, rfl⟩ := hinv u hu
    obtain ⟨w', rfl⟩ := hinv u' hu'
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    rw [inner_roundMap r hε, mul_eq_zero, or_iff_right hr2] at hxu hxu'
    refine ⟨p, w, w', mem_sphere_zero_iff_norm.1 hp, hxu, hxu', ?_,
      by simp only [ContinuousLinearMap.fderiv]⟩
    rw [triple_roundMap, show ε * (r ^ 3 * (ε * triple (flat p) (flat w) (flat w'))) =
      (ε * ε) * (r ^ 3 * triple (flat p) (flat w) (flat w')) by ring, hε, one_mul] at ht
    exact (mul_pos_iff_of_pos_left (pow_pos hr 3)).1 ht

theorem disjoint_roundSphere {r r' : ℝ} (h : r ≠ r') : Disjoint (roundSphere r) (roundSphere r') :=
  disjoint_left.2 fun _ hx hx' => h (hx.1.symm.trans hx'.1)

/-- **Nested spheres** make a closed diagram without balls. -/
theorem exists_nest {ι : Type*} {r : ι → ℝ} (hr : ∀ a, r a ∈ Ioo (0 : ℝ) 1)
    (hinj : Function.Injective r) {κ : ℝ} (hκ : κ ≠ 0) {ε : ι → ℝ} (hε : ∀ a, ε a * ε a = 1)
    (s : Finset ι) :
    ∃ D : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      D.surface.carrier = (⋃ a ∈ s, roundSphere (r a)) ∧
      D.surface.normal = acrossField κ D.surface.carrier ∧
      D.surface.frames = ⋃ a ∈ s, roundFrames (r a) (ε a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨hf, hn⟩ := Surface.frames_normal_eq_empty Diagram.noBalls_carrier
    exact ⟨Diagram.noBalls, by simp [Diagram.noBalls_carrier],
      by rw [hn, Diagram.noBalls_carrier, acrossField, image_empty], by simp [hf]⟩
  | insert a s ha ih =>
    obtain ⟨D, hc, hn, hf⟩ := ih
    obtain ⟨Z, hZc, hZb, hZn, hZf⟩ := exists_roundSurface (hr a).1 hκ (hε a)
    obtain ⟨D', -, hc', -, hf', hn'⟩ := StatementNotions.exists_addClosed D Z hZb
      (fun x hx => mem_ball_zero_iff.2 ((hZc.subset hx).1.trans_lt (hr a).2)) (fun e => e.elim) (by
        rw [hc, hZc, disjoint_iUnion₂_left]
        exact fun b hb => disjoint_roundSphere fun e => ha (hinj e ▸ hb))
    refine ⟨D', ?_, ?_, ?_⟩
    · rw [hc', hc, hZc, Finset.set_biUnion_insert, union_comm]
    · rw [hn', hn, hZn, hc', hZc, acrossField, acrossField, acrossField, image_union]
    · rw [hf', hf, hZf, Finset.set_biUnion_insert, union_comm]

end FurtherNotions

end
