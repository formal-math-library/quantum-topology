/-
Discs in the ball: the rim of a tame disc, the sides of the disc and those of the rim.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.SphereCurves
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.SphereCone

/-!
# The sides of a tame disc

The rim of a tame disc is a Jordan curve.  Each side of the disc meets the sphere in a side of the
rim, and every side of the rim reaches the whole rim.

## Main results

* `FurtherTheory.TameDisc.exists_homeomorph_sphere`: a homeomorphism of the ball restricts to the
  sphere.
* `FurtherTheory.TameDisc.IsTame.isJordanCurve_rim`: the rim is a Jordan curve.
* `FurtherTheory.TameDisc.IsTame.preimage_connectedComponentIn`,
  `FurtherTheory.TameDisc.IsTame.exists_connectedComponentIn_eq`: the sides of a disc and those of
  its rim.
* `FurtherTheory.TameDisc.subset_closure_connectedComponentIn`: the sides of a Jordan curve reach
  all of it.
-/

open Homeomorph Jordan Metric Set Topology

noncomputable section

namespace FurtherTheory.TameDisc

variable {D : Set Ball}

/-! ### Homeomorphisms of the ball and of its sphere -/

/-- A homeomorphism of the ball keeps the sphere. -/
theorem norm_apply_eq_one_iff (h : Ball ≃ₜ Ball) {x : Ball} : ‖(h x).1‖ = 1 ↔ ‖x.1‖ = 1 := by
  have e := TopManifold.image_boundary (n := 3) h
  rw [TopManifold.boundary_closedBall] at e
  refine ⟨fun hx => ?_, fun hx => e.subset (mem_image_of_mem h hx)⟩
  have hx' : h x ∈ h '' {x | ‖x.1‖ = 1} := e.symm.subset hx
  exact h.injective.mem_set_image.1 hx'

/-- A homeomorphism of the ball restricts to the sphere. -/
theorem exists_homeomorph_sphere (h : Ball ≃ₜ Ball) :
    ∃ g : Sphere ≃ₜ Sphere, ∀ y, ofSphere (g y) = h (ofSphere y) := by
  have hs (h : Ball ≃ₜ Ball) (y : Sphere) :
      (h (ofSphere y)).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_iff_norm.2 ((norm_apply_eq_one_iff h).2 (norm_ofSphere y))
  have hc (h : Ball ≃ₜ Ball) : Continuous fun y : Sphere => (⟨_, hs h y⟩ : Sphere) :=
    (continuous_subtype_val.comp (h.continuous.comp isEmbedding_ofSphere.continuous)).subtype_mk _
  exact ⟨⟨⟨fun y => ⟨_, hs h y⟩, fun y => ⟨_, hs h.symm y⟩,
    fun y => Subtype.ext (congrArg Subtype.val (h.symm_apply_apply (ofSphere y)) :),
    fun y => Subtype.ext (congrArg Subtype.val (h.apply_symm_apply (ofSphere y)) :)⟩, hc h,
    hc h.symm⟩, fun _ => rfl⟩

/-- The rim of the image of a disc is the image of its rim. -/
theorem rim_image {h : Ball ≃ₜ Ball} {g : Sphere ≃ₜ Sphere}
    (hg : ∀ y, ofSphere (g y) = h (ofSphere y)) (D : Set Ball) : rim (h '' D) = g '' rim D := by
  ext y
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [g.injective.mem_set_image, rim, mem_preimage, hg, h.injective.mem_set_image]
  rfl

/-- **The rim of a tame disc is a Jordan curve.** -/
theorem IsTame.isJordanCurve_rim (hD : IsTame D) : IsJordanCurve (rim D) := by
  obtain ⟨h, rfl⟩ := hD
  obtain ⟨g, hg⟩ := exists_homeomorph_sphere h
  obtain ⟨γ, hγ, hi, hr⟩ := isJordanCurve_equator
  refine ⟨g ∘ γ, g.continuous.comp hγ, g.injective.comp hi, ?_⟩
  rw [range_comp, hr, rim_image hg]
  rfl

/-! ### The sides of the flat disc -/

/-- The parts into which the zeros of a function cut a space. -/
theorem connectedComponentIn_compl_eq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {x : X} (hx : f x ≠ 0) (h : IsPreconnected {z | 0 < f x * f z}) :
    connectedComponentIn {z | f z = 0}ᶜ x = {z | 0 < f x * f z} := by
  have hc : Continuous fun z => f x * f z := continuous_const.mul hf
  refine Subset.antisymm ?_ (h.subset_connectedComponentIn (mul_self_pos.2 hx) fun z hz h0 => ?_)
  · refine (isPreconnected_connectedComponentIn.subset_or_subset (isOpen_lt continuous_const hc)
      (isOpen_lt hc continuous_const) (disjoint_left.2 fun z h h' => lt_asymm (mem_ofPred.1 h) h')
      fun z hz => ?_).resolve_right fun h' => ?_
    · exact (mul_ne_zero hx (connectedComponentIn_subset _ _ hz)).lt_or_gt.symm
    · exact lt_asymm (mul_self_pos.2 hx) (h' (mem_connectedComponentIn hx))
  · rw [mem_ofPred_eq, mem_ofPred.1 h0, mul_zero] at hz
    exact hz.false

/-- A half space is convex. -/
theorem convex_halfSpace (a : ℝ) : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | 0 < a * v 2} :=
  convex_halfSpace_gt ⟨fun v w => by simp [mul_add], fun b v => by simp [mul_left_comm]⟩ 0

/-- The sides of the flat disc. -/
theorem connectedComponentIn_flat {x : Ball} (hx : x.1 2 ≠ 0) :
    connectedComponentIn {z : Ball | z.1 2 = 0}ᶜ x = {z | 0 < x.1 2 * z.1 2} := by
  refine connectedComponentIn_compl_eq (f := fun z : Ball => z.1 2) (by fun_prop) hx ?_
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).inter
    (convex_halfSpace (x.1 2))).isPreconnected
  ext v
  exact ⟨fun ⟨z, hz, h⟩ => h ▸ ⟨z.2, hz⟩, fun hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩⟩

/-- The direction of a vector depends continuously on it. -/
theorem continuous_dir {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => SphereCone.dir (f x) (h0 x) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 x)).smul hf).subtype_mk _

/-- The direction of a vector is on the same side of the equator. -/
theorem mul_dir_pos_iff {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < a * (SphereCone.dir v hv).1 2 ↔ 0 < a * v 2 := by
  have : a * (SphereCone.dir v hv).1 2 = ‖v‖⁻¹ * (a * v 2) := mul_left_comm _ _ _
  rw [this, mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hv))]

/-- The sides of the equator. -/
theorem connectedComponentIn_equator {y : Sphere} (hy : y.1 2 ≠ 0) :
    connectedComponentIn {z : Sphere | z.1 2 = 0}ᶜ y = {z | 0 < y.1 2 * z.1 2} := by
  refine connectedComponentIn_compl_eq (f := fun z : Sphere => z.1 2) (by fun_prop) hy ?_
  -- the half space is connected and projects onto the hemisphere
  have h0 (v : {v : EuclideanSpace ℝ (Fin 3) | 0 < y.1 2 * v 2}) : v.1 ≠ 0 := fun h => by
    have := v.2
    simp [h] at this
  have := isPreconnected_iff_preconnectedSpace.1 (convex_halfSpace (y.1 2)).isPreconnected
  convert isPreconnected_range (continuous_dir continuous_subtype_val h0)
  ext z
  constructor
  · intro hz
    refine ⟨⟨z.1, hz⟩, Subtype.ext ?_⟩
    simp [SphereCone.dir]
  · rintro ⟨v, rfl⟩
    exact (mul_dir_pos_iff _).2 v.2

/-- Both sides of the equator reach all of it. -/
theorem equator_subset_closure {a : ℝ} (ha : a ≠ 0) :
    {y : Sphere | y.1 2 = 0} ⊆ closure {y : Sphere | 0 < a * y.1 2} := by
  intro y hy
  -- push the point off the equator
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => y.1 + (t * a) • EuclideanSpace.single 2 1
  have hv (t : ℝ) : v t 2 = t * a := by simp [v, mem_ofPred.1 hy]
  have h0 (t : ℝ) : v t ≠ 0 := fun h => by
    have ht : t * a = 0 := by rw [← hv, h]; rfl
    exact ne_zero_of_mem_unit_sphere y (by simpa [v, ht] using h)
  have hc : Continuous v := by fun_prop
  have hy0 : SphereCone.dir (v 0) (h0 0) = y := Subtype.ext (by simp [SphereCone.dir, v])
  rw [← hy0]
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_dir hc h0)
    (mem_image_of_mem _ (closure_Ioi (0 : ℝ) ▸ self_mem_Ici)))
  rintro _ ⟨t, ht, rfl⟩
  refine (mul_dir_pos_iff _).2 ?_
  rw [hv, mul_left_comm]
  exact mul_pos ht (mul_self_pos.2 ha)

/-! ### The sides of a tame disc -/

/-- **A side of a tame disc meets the sphere in a side of the rim.** -/
theorem IsTame.preimage_connectedComponentIn (hD : IsTame D) {y : Sphere} (hy : y ∉ rim D) :
    ofSphere ⁻¹' connectedComponentIn Dᶜ (ofSphere y) = connectedComponentIn (rim D)ᶜ y := by
  obtain ⟨h, rfl⟩ := hD
  obtain ⟨g, hg⟩ := exists_homeomorph_sphere h
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [rim_image hg, g.injective.mem_set_image] at hy
  rw [rim_image hg, hg, ← h.image_compl, ← g.image_compl, ← h.image_connectedComponentIn hy,
    ← g.image_connectedComponentIn hy, connectedComponentIn_flat hy]
  exact (rim_image hg _).trans (congrArg _ (connectedComponentIn_equator hy).symm)

/-- **Every side of a tame disc reaches the sphere.** -/
theorem IsTame.exists_connectedComponentIn_eq (hD : IsTame D) {x : Ball} (hx : x ∉ D) :
    ∃ y ∉ rim D, connectedComponentIn Dᶜ x = connectedComponentIn Dᶜ (ofSphere y) := by
  obtain ⟨h, rfl⟩ := hD
  obtain ⟨g, hg⟩ := exists_homeomorph_sphere h
  obtain ⟨x, rfl⟩ := h.surjective x
  rw [h.injective.mem_set_image] at hx
  have h0 : x.1 ≠ 0 := fun h => hx (by simp [h])
  have hy : 0 < x.1 2 * (SphereCone.dir x.1 h0).1 2 := (mul_dir_pos_iff h0).2 (mul_self_pos.2 hx)
  have hy' : SphereCone.dir x.1 h0 ∉ rim {x | x.1 2 = 0} := right_ne_zero_of_mul hy.ne'
  refine ⟨g (SphereCone.dir x.1 h0), ?_, ?_⟩
  · rwa [rim_image hg, g.injective.mem_set_image]
  · rw [hg, ← h.image_compl, ← h.image_connectedComponentIn hx, ← h.image_connectedComponentIn hy']
    refine congrArg _ (connectedComponentIn_eq ?_)
    rw [connectedComponentIn_flat hx]
    exact hy

/-- **The sides of a Jordan curve on the sphere reach all of it.** -/
theorem subset_closure_connectedComponentIn {c : Set Sphere} (hc : IsJordanCurve c) {y : Sphere}
    (hy : y ∉ c) : c ⊆ closure (connectedComponentIn cᶜ y) := by
  obtain ⟨g, rfl⟩ := exists_homeomorph_image_equator_eq hc
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [g.injective.mem_set_image] at hy
  rw [← g.image_compl, ← g.image_connectedComponentIn hy, ← g.image_closure,
    connectedComponentIn_equator hy]
  exact image_mono (equator_subset_closure hy)

end FurtherTheory.TameDisc

end
