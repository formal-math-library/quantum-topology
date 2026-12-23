/-
Links that meet a neighbourhood of a sphere in four arcs, made radial by an isotopy.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TransverseMutation.Slide

/-!
# Four arcs near a sphere

A link that crosses every sphere near the unit sphere, in given coordinates, in four points, one in
each of the four parts, is carried by the sliding motion to a link that is radial near the sphere.

* `Knot.TransverseMutation.HasFourArcs L φ δ`: the four arcs.
* `Knot.TransverseMutation.HasFourArcs.slideLink`: the link at the time `u` of the motion.
* `Knot.TransverseMutation.HasFourArcs.isotopic_slideLink`: it is isotopic to the link.
* `Knot.TransverseMutation.HasFourArcs.radial_slideLink`: at the time `1` it is radial.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Knot.TransverseMutation

/-- The sliding motion keeps the signs of the first two coordinates. -/
theorem slide_mul_pos (η u : ℝ) {x : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (hi : i ≠ 2)
    (hx : x i ≠ 0) : 0 < slide η u x i * x i :=
  squeeze_mul_pos (slide_rate_sq_le _ _) hi hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {η u : ℝ}

/-- The motion of `ℝ³` at a fixed time is smooth. -/
theorem contDiffAt_slide_right {x : EuclideanSpace ℝ (Fin 3)} (hη : 0 < η) (hη' : 2 * η < 1)
    (h : |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ) : ContDiffAt ℝ ∞ (slide η u) x :=
  ContDiffAt.comp x (g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => slide η z.1 z.2)
    (contDiffAt_slide hη hη' h u) (contDiffAt_const.prodMk contDiffAt_id)

/-- An injective differential between spaces of dimension three is onto. -/
theorem surjective_mfderiv (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x))
    (x : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) φ x w = v :=
  (LinearMap.injective_iff_surjective
    (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) φ x).toLinearMap)).1 (hd x) v

/-- The motion at a fixed time is smooth. -/
theorem contMDiffAt_slideMap_right [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) (hη : 0 < η) (hη' : 2 * η < 1) {q : M}
    (h : ∀ x, φ x = q → |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slideMap φ η u) q :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) q (g := fun z : ℝ × M => slideMap φ η z.1 z.2)
    (f := fun q => (u, q)) (contMDiffAt_slideMap hφ hinj hd hη hη' h u)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The differential of the motion in the coordinates. -/
theorem mfderiv_slideMap [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) (hη : 0 < η) (hη' : 2 * η < 1)
    {x : EuclideanSpace ℝ (Fin 3)} (h : |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (slideMap φ η u) (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x w) =
      mfderiv (𝓡 3) (𝓡 3) φ (slide η u x) (fderiv ℝ (slide η u) x w) := by
  have hq : ∀ y, φ y = φ x → |‖y‖ - 1| < 2 * η → y 0 ≠ 0 ∧ y 1 ≠ 0 := fun y hy => by
    rwa [hinj hy]
  have h1 := mfderiv_comp x ((contMDiffAt_slideMap_right hφ hinj hd hη hη' hq u).mdifferentiableAt
    (by simp)) (hφ.mdifferentiable (by simp) x)
  have h2 := mfderiv_comp x (hφ.mdifferentiable (by simp) (slide η u x))
    ((contDiffAt_slide_right hη hη' h u).contMDiffAt.mdifferentiableAt (by simp))
  rw [show slideMap φ η u ∘ φ = φ ∘ slide η u from funext fun y => slideMap_apply hinj η u y, h2,
    mfderiv_eq_fderiv] at h1
  exact (congrArg (fun A => A w) h1).symm

/-- The motion keeps the radial part of a vector. -/
theorem inner_fderiv_slide {x : EuclideanSpace ℝ (Fin 3)} (hη : 0 < η) (hη' : 2 * η < 1)
    (h : |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (slide η u x) (fderiv ℝ (slide η u) x w) = inner ℝ x w := by
  have h1 : ∀ᶠ y in 𝓝 x, ‖slide η u y‖ ^ 2 = ‖y‖ ^ 2 := by
    rcases lt_or_ge |‖x‖ - 1| (2 * η) with hx | hx
    · have c0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => y 0) x := by fun_prop
      have c1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => y 1) x := by fun_prop
      filter_upwards [c0.eventually_ne (h hx).1, c1.eventually_ne (h hx).2] with y h0 h1
      rw [norm_slide hη fun _ => ⟨h0, h1⟩]
    · have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => |‖y‖ - 1|) x := by fun_prop
      filter_upwards [hc.eventually (lt_mem_nhds (show 3 / 2 * η < |‖x‖ - 1| by linarith))]
        with y hy
      rw [slide_of_far hη hy.le]
  have hs := ((contDiffAt_slide_right hη hη' h u).differentiableAt (by simp)).hasFDerivAt
  have h2 := (hs.norm_sq.congr_of_eventuallyEq (h1.mono fun y hy => hy.symm)).unique
    (hasFDerivAt_id x).norm_sq
  have h3 := congrArg (fun A => A w) h2
  simpa using h3

/-- Near the unit sphere the link consists, in the coordinates `φ`, of four arcs that cross the
spheres about the origin: each sphere whose radius differs from `1` by less than `δ` has exactly
one point of the link in each of its four parts, and the link is transverse to it there. -/
structure HasFourArcs (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (δ : ℝ) : Prop where
  /-- The link does not meet the two planes that bound the four parts. -/
  ne_zero : ∀ x, |‖x‖ - 1| < δ → φ x ∈ L.carrier → x 0 ≠ 0 ∧ x 1 ≠ 0
  /-- There is at most one point in each part of a sphere. -/
  eq_of_norm_eq : ∀ x y, |‖x‖ - 1| < δ → ‖x‖ = ‖y‖ → φ x ∈ L.carrier → φ y ∈ L.carrier →
    0 < x 0 * y 0 → 0 < x 1 * y 1 → x = y
  /-- There is a point in each part of a sphere. -/
  exists_mem : ∀ r, |r - 1| < δ → ∀ p ∈ mutationPoints,
    ∃ x, ‖x‖ = r ∧ φ x ∈ L.carrier ∧ 0 < x 0 * p 0 ∧ 0 < x 1 * p 1
  /-- The link is transverse to the spheres. -/
  transverse : ∀ x, |‖x‖ - 1| < δ → ∀ i t w, L i t = φ x →
    mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t → inner ℝ x w ≠ 0

namespace HasFourArcs

variable {L : Link (𝓡 3) M n}

/-- The four arcs are also there near the sphere. -/
theorem mono {δ δ' : ℝ} (W : HasFourArcs L φ δ) (h : δ' ≤ δ) : HasFourArcs L φ δ' where
  ne_zero x hx := W.ne_zero x (hx.trans_le h)
  eq_of_norm_eq x y hx := W.eq_of_norm_eq x y (hx.trans_le h)
  exists_mem r hr := W.exists_mem r (hr.trans_le h)
  transverse x hx := W.transverse x (hx.trans_le h)

/-- The motion is injective on the link. -/
theorem injOn_slideMap (W : HasFourArcs L φ (2 * η)) (hinj : Injective φ) (hη : 0 < η) (u : ℝ) :
    InjOn (slideMap φ η u) L.carrier := by
  intro q hq q' hq' h
  by_cases h1 : ∃ x, φ x = q <;> by_cases h2 : ∃ x, φ x = q'
  · obtain ⟨x, rfl⟩ := h1
    obtain ⟨y, rfl⟩ := h2
    rw [slideMap_apply hinj, slideMap_apply hinj] at h
    have hs := hinj h
    have hn : ‖x‖ = ‖y‖ := by
      rw [← norm_slide (u := u) hη fun hx => W.ne_zero x hx hq,
        ← norm_slide (u := u) hη fun hy => W.ne_zero y hy hq', hs]
    rcases lt_or_ge |‖x‖ - 1| (2 * η) with hx | hx
    · have hy := hx
      rw [hn] at hy
      have key : ∀ i : Fin 3, i ≠ 2 → x i ≠ 0 → y i ≠ 0 → 0 < x i * y i := fun i hi hxi hyi => by
        have e1 := slide_mul_pos η u hi hxi
        have e2 := slide_mul_pos η u hi hyi
        rw [hs] at e1
        have e3 := mul_pos e1 e2
        have e4 : 0 < slide η u y i * slide η u y i :=
          mul_self_pos.2 fun h0 => by simp [h0] at e2
        nlinarith
      rw [W.eq_of_norm_eq x y hx hn hq hq'
        (key 0 (by decide) (W.ne_zero x hx hq).1 (W.ne_zero y hy hq').1)
        (key 1 (by decide) (W.ne_zero x hx hq).2 (W.ne_zero y hy hq').2)]
    · rw [slide_of_far hη (by linarith), slide_of_far hη (by rw [← hn]; linarith)] at hs
      rw [hs]
  · obtain ⟨x, rfl⟩ := h1
    rw [slideMap_apply hinj, slideMap, extend_apply' _ _ _ h2] at h
    exact absurd ⟨_, h⟩ h2
  · obtain ⟨x, rfl⟩ := h2
    rw [slideMap_apply hinj, slideMap, extend_apply' _ _ _ h1] at h
    exact absurd ⟨_, h.symm⟩ h1
  · rwa [slideMap, extend_apply' _ _ _ h1, extend_apply' _ _ _ h2] at h

variable (W : HasFourArcs L φ (2 * η)) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
  (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) (hη : 0 < η) (hη' : 2 * η < 1)

include W in
/-- A point of the link with coordinates in the moving part lies off the two planes. -/
theorem ne_zero_apply (i : Fin n) (t : ℝ) :
    ∀ x, φ x = L i t → |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0 := fun x hx h =>
  W.ne_zero x h (hx ▸ L.apply_mem_carrier i t)

include W hφ hinj hd hη hη' in
/-- The moving link is smooth in the time and the parameter. -/
theorem contMDiff_slideMap (i : Fin n) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    fun z : ℝ × ℝ => slideMap φ η z.1 (L i z.2) := fun z => by
  have := L.isManifold
  have := L.t2Space
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) z
    (g := fun z : ℝ × M => slideMap φ η z.1 z.2) (f := fun z : ℝ × ℝ => (z.1, L i z.2))
    (contMDiffAt_slideMap hφ hinj hd hη hη' (W.ne_zero_apply i z.2) z.1)
    (contMDiffAt_fst.prodMk ((L.contMDiff i _).comp z contMDiffAt_snd))

include W hφ hinj hd hη hη' in
/-- The moving link is smooth at each time. -/
theorem contMDiff_slideMap_right (u : ℝ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => slideMap φ η u (L i t) :=
  ContMDiff.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (g := fun z : ℝ × ℝ => slideMap φ η z.1 (L i z.2))
    (f := fun t => (u, t)) (W.contMDiff_slideMap hφ hinj hd hη hη' i)
    (contMDiff_const.prodMk contMDiff_id)

include W hφ hinj hd hη hη' in
/-- The velocity of the moved link. -/
theorem mfderiv_slideMap_comp (u : ℝ) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => slideMap φ η u (L i t)) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) (slideMap φ η u) (L i t) (L.velocity i t) := by
  have := L.isManifold
  have := L.t2Space
  exact congrArg (fun A => A (1 : ℝ)) (mfderiv_comp t
    ((contMDiffAt_slideMap_right hφ hinj hd hη hη' (W.ne_zero_apply i t) u).mdifferentiableAt
      (by simp)) ((L.contMDiff i).mdifferentiable (by simp) t))

include W hφ hinj hd hη hη' in
/-- The moved link has no singular point. -/
theorem mfderiv_slideMap_comp_ne_zero (u : ℝ) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => slideMap φ η u (L i t)) t ≠ 0 := by
  have := L.isManifold
  have := L.t2Space
  intro h0
  have hv : L.velocity i t ≠ 0 := fun h =>
    L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h)
  have h1 := W.mfderiv_slideMap_comp hφ hinj hd hη hη' u i t
  rw [h0] at h1
  by_cases hq : ∃ x, φ x = L i t ∧ |‖x‖ - 1| < 2 * η
  · obtain ⟨x, hx, hx'⟩ := hq
    obtain ⟨w, hw⟩ := surjective_mfderiv hd x (L.velocity i t)
    have hg := W.ne_zero_apply i t x hx
    rw [← hx, ← hw, mfderiv_slideMap hφ hinj hd hη hη' hg] at h1
    have h2 : fderiv ℝ (slide η u) x w = 0 :=
      hd _ (h1.symm.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) φ (slide η u x))).symm)
    apply W.transverse x hx' i t w hx.symm hw
    rw [← inner_fderiv_slide hη hη' hg u, h2, inner_zero_right]
  · have h2 : slideMap φ η u =ᶠ[𝓝 (L i t)] id :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        (eventually_slideMap_eq hφ.continuous hinj hη
          (fun x hx => not_lt.1 fun hx' => hq ⟨x, hx, hx'⟩) u)
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact hv h1.symm

/-- The link at the time `u` of the motion. -/
def slideLink (u : ℝ) : Link (𝓡 3) M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun i t := slideMap φ η u (L i t)
  contMDiff' := W.contMDiff_slideMap_right hφ hinj hd hη hη' u
  periodic' i t := congrArg _ (L.periodic i t)
  mfderiv_ne_zero' := W.mfderiv_slideMap_comp_ne_zero hφ hinj hd hη hη' u
  injective' i j s t h := L.injective
    (W.injOn_slideMap hinj hη u (L.apply_mem_carrier i s) (L.apply_mem_carrier j t) h)

/-- The moved link is isotopic to the link. -/
theorem isotopic_slideLink : L.IsotopicB (W.slideLink hφ hinj hd hη hη' 1) :=
  ⟨W.slideLink hφ hinj hd hη hη', W.contMDiff_slideMap hφ hinj hd hη hη',
    Link.ext fun i t => slideMap_zero hinj η (L i t), rfl⟩

/-- The points of the moved link. -/
theorem carrier_slideLink (u : ℝ) :
    (W.slideLink hφ hinj hd hη hη' u).carrier = slideMap φ η u '' L.carrier := by
  ext q
  simp only [Link.mem_carrier, mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩

/-- At the time `1` the link is radial near the unit sphere. -/
theorem radial_slideLink {x : EuclideanSpace ℝ (Fin 3)} (hx : |‖x‖ - 1| < η) :
    φ x ∈ (W.slideLink hφ hinj hd hη hη' 1).carrier ↔ ∃ p ∈ mutationPoints, x = ‖x‖ • p := by
  rw [carrier_slideLink]
  constructor
  · rintro ⟨q, hq, h⟩
    by_cases h1 : ∃ y, φ y = q
    · obtain ⟨y, rfl⟩ := h1
      rw [slideMap_apply hinj] at h
      have hy := hinj h
      have hn : ‖x‖ = ‖y‖ := by rw [← hy, norm_slide hη fun h' => W.ne_zero y h' hq]
      rw [hn] at hx
      obtain ⟨h0, h1⟩ := W.ne_zero y (by linarith) hq
      obtain ⟨p, hp, h2, h3⟩ := exists_mem_mutationPoints h0 h1
      exact ⟨p, hp, by rw [hn, ← hy, slide_one hη hx.le hp h2 h3]⟩
    · rw [slideMap, extend_apply' _ _ _ h1] at h
      exact absurd ⟨x, h.symm⟩ h1
  · rintro ⟨p, hp, h⟩
    obtain ⟨y, hy, hyL, h0, h1⟩ := W.exists_mem ‖x‖ (by linarith) p hp
    refine ⟨φ y, hyL, ?_⟩
    rw [slideMap_apply hinj, slide_one hη (by rw [hy]; exact hx.le) hp h0 h1, hy, ← h]

end HasFourArcs

end Knot.TransverseMutation
