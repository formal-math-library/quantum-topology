/-
A mutation of links that are transverse to the sphere, moved to one of radial links.
-/
import Canon.Lemmas.Knot.TransverseMutation.FourArcs

/-!
# A turned pair with four arcs near the sphere

The sliding motion keeps the ball and commutes with the half turns.  So it carries a link and the
link turned in the ball to a pair of links with the same property, which are radial near the sphere.

* `Knot.TransverseMutation.HasFourArcs.isMutationAlong`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Knot.TransverseMutation

/-- The half turn about an axis, as a continuous linear map. -/
def halfTurnCLM (a : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := halfTurn a
      map_add' := fun x y => by
        ext i
        simp only [halfTurn, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i
        simp only [halfTurn, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- A half turn made twice is the identity. -/
theorem halfTurn_halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurn a (halfTurn a x) = x := by
  ext i
  simp only [halfTurn]
  split_ifs <;> simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {η : ℝ} {a : Fin 3}

/-- The differential of the motion commutes with the half turns. -/
theorem fderiv_slide_halfTurn {x : EuclideanSpace ℝ (Fin 3)} (hη : 0 < η) (hη' : 2 * η < 1)
    (h : |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (slide η u) (halfTurn a x) (halfTurn a w) =
      halfTurn a (fderiv ℝ (slide η u) x w) := by
  have h' : |‖halfTurn a x‖ - 1| < 2 * η → halfTurn a x 0 ≠ 0 ∧ halfTurn a x 1 ≠ 0 := fun hx => by
    rw [norm_halfTurn] at hx
    have := h hx
    constructor <;> simp only [halfTurn] <;> split_ifs <;> simp [this]
  have h1 := ((contDiffAt_slide_right hη hη' h' u).differentiableAt (by simp)).hasFDerivAt.comp x
    (halfTurnCLM a).hasFDerivAt
  rw [show slide η u ∘ halfTurn a = halfTurnCLM a ∘ slide η u from
    funext (slide_halfTurn η u a)] at h1
  exact congrArg (fun A => A w) (h1.unique ((halfTurnCLM a).hasFDerivAt.comp x
    ((contDiffAt_slide_right hη hη' h u).differentiableAt (by simp)).hasFDerivAt))

namespace HasFourArcs

variable {L L' : Link (𝓡 3) M n} (W : HasFourArcs L φ (2 * η)) (W' : HasFourArcs L' φ (2 * η))
  (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
  (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) (hη : 0 < η) (hη' : 2 * η < 1)

include W hinj hη in
/-- The motion keeps the ball, on the link. -/
theorem slideMap_mem_ball {q : M} (hq : q ∈ L.carrier) (u : ℝ) :
    slideMap φ η u q ∈ φ '' ball 0 1 ↔ q ∈ φ '' ball 0 1 := by
  by_cases h : ∃ x, φ x = q
  · obtain ⟨x, rfl⟩ := h
    rw [slideMap_apply hinj, hinj.mem_set_image, hinj.mem_set_image, mem_ball_zero_iff,
      mem_ball_zero_iff, norm_slide hη fun hx => W.ne_zero x hx hq]
  · rw [slideMap, extend_apply' _ _ _ h, id]

include W hinj hη in
/-- A point with coordinates comes from a point with coordinates of the same norm. -/
theorem exists_slide_eq {q : M} (hq : q ∈ L.carrier) {u : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : slideMap φ η u q = φ x) : ∃ y, φ y = q ∧ slide η u y = x ∧ ‖y‖ = ‖x‖ := by
  by_cases h1 : ∃ y, φ y = q
  · obtain ⟨y, rfl⟩ := h1
    rw [slideMap_apply hinj] at h
    have hy := hinj h
    exact ⟨y, rfl, hy, by rw [← hy, norm_slide hη fun h' => W.ne_zero y h' hq]⟩
  · rw [slideMap, extend_apply' _ _ _ h1] at h
    exact absurd ⟨x, h.symm⟩ h1

/-- **The moved pair is a mutation.** -/
theorem isMutationAlong
    (carrier_outside : ∀ q ∉ φ '' ball 0 1, (q ∈ L'.carrier ↔ q ∈ L.carrier))
    (carrier_inside : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (φ (halfTurn a x) ∈ L'.carrier ↔ φ x ∈ L.carrier))
    (direction_outside : ∀ i t j s, L' j s = L i t → L i t ∉ φ '' ball 0 1 →
      ∃ c : ℝ, 0 < c ∧ L'.velocity j s = c • L.velocity i t)
    (direction_inside : ∃ ε : ℤˣ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ i t j s, ∀ w : EuclideanSpace ℝ (Fin 3), L i t = φ x → L' j s = φ (halfTurn a x) →
        mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t →
          ∃ c : ℝ, 0 < c ∧ L'.velocity j s =
            (((ε : ℤ) : ℝ) * c) • mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x) (halfTurn a w)) :
    (W.slideLink hφ hinj hd hη hη' 1).IsMutationAlong (W'.slideLink hφ hinj hd hη hη' 1) φ a where
  contMDiff := hφ
  injective := hinj
  mfderiv_injective := hd
  radial := ⟨η, hη, fun x hx => W.radial_slideLink hφ hinj hd hη hη' hx⟩
  carrier_outside q hq := by
    rw [carrier_slideLink, carrier_slideLink]
    constructor
    · rintro ⟨q, hqL, rfl⟩
      rw [W'.slideMap_mem_ball hinj hη hqL] at hq
      exact ⟨q, (carrier_outside q hq).1 hqL, rfl⟩
    · rintro ⟨q, hqL, rfl⟩
      rw [W.slideMap_mem_ball hinj hη hqL] at hq
      exact ⟨q, (carrier_outside q hq).2 hqL, rfl⟩
  carrier_inside x hx := by
    rw [mem_closedBall_zero_iff] at hx
    rw [carrier_slideLink, carrier_slideLink]
    constructor
    · rintro ⟨q, hqL, h⟩
      obtain ⟨y, rfl, hy, hn⟩ := W'.exists_slide_eq hinj hη hqL h
      rw [norm_halfTurn] at hn
      refine ⟨φ (halfTurn a y), ?_, ?_⟩
      · refine (carrier_inside _ ?_).1 (by rwa [halfTurn_halfTurn])
        rwa [mem_closedBall_zero_iff, norm_halfTurn, hn]
      · rw [slideMap_apply hinj, slide_halfTurn, hy, halfTurn_halfTurn]
    · rintro ⟨q, hqL, h⟩
      obtain ⟨y, rfl, hy, hn⟩ := W.exists_slide_eq hinj hη hqL h
      exact ⟨φ (halfTurn a y), (carrier_inside y (by rwa [mem_closedBall_zero_iff, hn])).2 hqL,
        by rw [slideMap_apply hinj, slide_halfTurn, hy]⟩
  direction_outside i t j s h ho := by
    have h1 : L i t ∉ φ '' ball 0 1 := fun hb =>
      ho ((W.slideMap_mem_ball hinj hη (L.apply_mem_carrier i t) 1).2 hb)
    have h2 : L' j s ∉ φ '' ball 0 1 := fun hb =>
      ho (h ▸ (W'.slideMap_mem_ball hinj hη (L'.apply_mem_carrier j s) 1).2 hb)
    have h3 : L' j s = L i t := W.injOn_slideMap hinj hη 1
      ((carrier_outside _ h2).1 (L'.apply_mem_carrier j s)) (L.apply_mem_carrier i t) h
    obtain ⟨c, hc, hv⟩ := direction_outside i t j s h3 h1
    refine ⟨c, hc, (W'.mfderiv_slideMap_comp hφ hinj hd hη hη' 1 j s).trans ?_⟩
    rw [hv, h3]
    refine (map_smul _ c _).trans (congrArg (c • ·) ?_)
    exact (W.mfderiv_slideMap_comp hφ hinj hd hη hη' 1 i t).symm
  direction_inside := by
    have := L.isManifold
    have := L.t2Space
    obtain ⟨ε, hε⟩ := direction_inside
    refine ⟨ε, fun x hx i t j s w hi hj hw => ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨y, hy, hyx, hn⟩ := W.exists_slide_eq hinj hη (L.apply_mem_carrier i t) hi
    have hyb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rwa [mem_closedBall_zero_iff, hn]
    have hyL : φ (halfTurn a y) ∈ L'.carrier :=
      (carrier_inside y hyb).2 (hy ▸ L.apply_mem_carrier i t)
    have hy' : L' j s = φ (halfTurn a y) := W'.injOn_slideMap hinj hη 1
      (L'.apply_mem_carrier j s) hyL (by rw [slideMap_apply hinj, slide_halfTurn, hyx]; exact hj)
    obtain ⟨v, hv⟩ := surjective_mfderiv hd y (L.velocity i t)
    obtain ⟨c, hc, hv'⟩ := hε y hyb i t j s v hy.symm hy' hv
    have hg := W.ne_zero_apply i t y hy
    have hg' := W'.ne_zero_apply j s _ hy'.symm
    have hwv : w = fderiv ℝ (slide η 1) y v := by
      refine hd x (hw.trans ((W.mfderiv_slideMap_comp hφ hinj hd hη hη' 1 i t).trans ?_))
      rw [← hv, ← hy, mfderiv_slideMap hφ hinj hd hη hη' hg, hyx]
    refine ⟨c, hc, (W'.mfderiv_slideMap_comp hφ hinj hd hη hη' 1 j s).trans ?_⟩
    rw [hv', hy']
    refine (map_smul _ _ _).trans (congrArg ((((ε : ℤ) : ℝ) * c) • ·) ?_)
    rw [mfderiv_slideMap hφ hinj hd hη hη' hg', slide_halfTurn, hyx,
      fderiv_slide_halfTurn hη hη' hg, hwv]

end HasFourArcs

end Knot.TransverseMutation
