/-
The multiplicities at the basepoints of the annulus that no class tells apart.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleNear
import Canon.Lemmas.NegativeDefiniteFilling.BasepointPotential
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Crossing

/-!
# Potentials at the basepoints of the annulus

At two points of one region of two families the classes of discs have equal multiplicities, so
their loops are balanced and the zero function is a potential.  The basepoints of a pushed frame
lie in one region of the pushed lower circles with the meridian system, and in one region of the
meridian system with each thin family.

## Main results

* `FloerTheory.NegativeDefinite.hasBalancedLoops_of_mem_connectedComponentIn`,
  `FloerTheory.NegativeDefinite.isPotential_zero_of_mem_connectedComponentIn`: one region.
* `FloerTheory.NegativeDefinite.pushPoint_mem_meridian_region`,
  `FloerTheory.NegativeDefinite.pushPoint_mem_middle_region`,
  `FloerTheory.NegativeDefinite.pushPoint_mem_longitude_region`: the regions.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding
  FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

section Region

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z z' : S}

/-- At two points of one region a class of discs has one multiplicity. -/
theorem eq_of_isClassMultiplicity_of_region (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hz : z' ∈ connectedComponentIn (offCurves a b) z) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y} {n n' : ℤ}
    (hn : IsClassMultiplicity a b z φ n) (hn' : IsClassMultiplicity a b z' φ n') : n = n' := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hz₀ : z ∈ offCurves a b := connectedComponentIn_nonempty_iff.1 ⟨z', hz⟩
  have hz₁ : z' ∈ offCurves a b := connectedComponentIn_subset _ _ hz
  rw [(hf z hz₀ n).1 hn, (hf z' hz₁ n').1 hn', hf.eq_of_mem_connectedComponentIn ha hb hz₀ hz]

/-- At two points of one region the loops are balanced. -/
theorem hasBalancedLoops_of_mem_connectedComponentIn (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) (hz : z' ∈ connectedComponentIn (offCurves a b) z)
    (x : SymmetricProductSpace S d) : HasBalancedLoops a b z z' x :=
  fun _ _ _ hn hn' => eq_of_isClassMultiplicity_of_region ha hb hz hn hn'

/-- At two points of one region the zero function is a potential. -/
theorem isPotential_zero_of_mem_connectedComponentIn (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) (hz : z' ∈ connectedComponentIn (offCurves a b) z)
    (G : Set (SymmetricProductSpace S d)) : IsPotential a b z z' G 0 :=
  fun _ _ _ _ _ n n' hn hn' => by
    simpa using eq_of_isClassMultiplicity_of_region ha hb hz hn hn'

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A preconnected set off two families of circles lies in one of their regions. -/
theorem mem_region_of_isPreconnected {α β : Fin d → Circle → S} {O : Set S}
    (hO : IsPreconnected O) (hα : Disjoint O (circleSet α)) (hβ : Disjoint O (circleSet β))
    (hz : z ∈ O) (hz' : z' ∈ O) :
    z' ∈ connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) z :=
  hO.subset_connectedComponentIn hz
    (subset_compl_iff_disjoint_right.2 (disjoint_union_right.2 ⟨hα, hβ⟩)) hz'

end Region

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- **The basepoints lie in one region of the pushed lower circles with the meridian system.** -/
theorem pushPoint_mem_meridian_region (h : IsPush F a w) (ha : 0 < a) {k : ℕ} (hk : k ≤ a)
    {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    pushPoint F w a j ∈ connectedComponentIn
      (offCurves (range ∘ (h.frame ha hk).lower) (range ∘ (h.frame ha hk).meridianSystem))
      (pushPoint F w a i) := by
  rcases le_total i j with hij | hij
  · exact h.mem_connectedComponentIn ha hij hj
  · have hm := h.mem_connectedComponentIn ha hij hi
    exact connectedComponentIn_eq hm ▸
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩)

/-- The outside of the thinner cross misses the meridian system. -/
theorem disjoint_outside_meridianSystem (h : IsPush F a w) (ha : 0 < a) {k : ℕ} (hk : k ≤ a) :
    Disjoint ((⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (w / 2))ᶜ
      (circleSet (h.frame ha hk).meridianSystem) := by
  refine disjoint_compl_left_iff_subset.2 ?_
  rw [(h.frame ha hk).circleSet_meridianSystem]
  exact union_subset_union
    (iUnion_mono fun i => range_subset_iff.2 fun s => ⟨(s, 0), by simp, rfl⟩)
    (range_subset_iff.2 fun v =>
      ⟨(0, v), mem_cross.2 (Or.inl ⟨0, by simp [h.pos]⟩), rfl⟩)

omit [RiemannSurface S] in
/-- The thin bands and the thin cross of width `2 ε` are inside the thinner cross. -/
theorem thin_subset_inside (h : IsPush F a w) {ε : ℝ} (hεw : 4 * ε ≤ w) :
    (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) ⊆
      (⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (w / 2) :=
  union_subset_union
    (iUnion_mono fun i => image_mono fun p (hp : |p.2| ≤ 2 * ε) =>
      show |p.2| < 1 / 2 by linarith [h.le_radius, F.radius_lt, h.pos])
    (image_mono fun x hx => mem_cross.2 ((mem_cross.1 hx).imp
      (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩))

/-- **The basepoints lie in one region of the meridian system with the middle family.** -/
theorem pushPoint_mem_middle_region (h : IsPush F a w) (ha : 0 < a) {k : ℕ} (hk : k ≤ a)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hεw : 4 * ε ≤ w) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    pushPoint F w a j ∈ connectedComponentIn
      (offCurves (range ∘ (h.frame ha hk).meridianSystem)
        (range ∘ (h.frame ha hk).middleSystem hε hε'))
      (pushPoint F w a i) :=
  mem_region_of_isPreconnected h.isPreconnected_outside
    (disjoint_outside_meridianSystem h ha hk)
    (disjoint_compl_left_iff_subset.2
      (((h.frame ha hk).middleSystem_subset hε hε').trans (thin_subset_inside h hεw)))
    (h.pushPoint_outside hi ha) (h.pushPoint_outside hj ha)

/-- **The basepoints lie in one region of the meridian system with the third family.** -/
theorem pushPoint_mem_longitude_region (h : IsPush F a w) (ha : 0 < a) {k : ℕ} (hk : k ≤ a)
    {ε : ℝ} (hε : 0 < ε) (hεw : 4 * ε ≤ w) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    pushPoint F w a j ∈ connectedComponentIn
      (offCurves (range ∘ (h.frame ha hk).meridianSystem)
        (range ∘ (h.frame ha hk).longitudeSystem ε))
      (pushPoint F w a i) :=
  mem_region_of_isPreconnected h.isPreconnected_outside
    (disjoint_outside_meridianSystem h ha hk)
    (disjoint_compl_left_iff_subset.2
      (((h.frame ha hk).longitudeSystem_subset hε).trans (thin_subset_inside h hεw)))
    (h.pushPoint_outside hi ha) (h.pushPoint_outside hj ha)

end FloerTheory.NegativeDefinite

end
