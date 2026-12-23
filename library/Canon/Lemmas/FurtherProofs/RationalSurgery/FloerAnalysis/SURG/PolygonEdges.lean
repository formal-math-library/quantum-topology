/-
A polygon in the symmetric product as its domain with the ends of the angles on its edges.
-/
import Canon.Lemmas.FloerAnalysis.HS.PolygonJump
import Canon.Lemmas.FloerAnalysis.TRI.DomainLocallyConstant
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel

/-!
# The edges of a polygon

The boundary of a polygon lifts edge by edge to angles on the curves of the edge.  Only the ends
of these angles matter: across a curve off the other families the domain jumps by the passages
between them, and for every map to the circle the increases of its lifts between them add up to
zero.

## Main results

* `FloerAnalysis.Surgery.exists_polygon_edges`: the domain and the ends of the angles.
-/

noncomputable section

open Set Metric Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {m : ℕ} {t : ℕ → ℝ} {c : ℕ → Fin d → Circle → S}
  {x : ℕ → SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The edges of a polygon.**  A polygon has a domain `f`, constant on the regions, and for each
edge angles `s i` and `e i` of its two vertices on the curves of the edge, such that `f` jumps
across each curve by the passages between them and the increases of the lifts of any map to the
circle between them add up to zero. -/
theorem exists_polygon_edges (hm : 2 ≤ m) (hmono : ∀ i < m, t i ≤ t (i + 1))
    (hend : t m = t 0 + 2 * π) (hc : ∀ i < m, IsCurveFamily (c i))
    (hu : Polygon.IsPolygonMap SymmetricProductSpace.mk m t c x u) :
    ∃ (f : S → ℤ) (s e : ℕ → Fin d → ℝ),
      (∀ w, (∀ i < m, w ∉ circleSet (c i)) → HasWindingAt w u (f w)) ∧
      (∀ w ∈ (⋃ i ∈ Finset.range m, circleSet (c i))ᶜ,
        ∀ w' ∈ connectedComponentIn (⋃ i ∈ Finset.range m, circleSet (c i))ᶜ w, f w' = f w) ∧
      (∀ i < m, SymmetricProductSpace.mk (fun k => c i k (Circle.exp (s i k))) = x i ∧
        SymmetricProductSpace.mk (fun k => c i k (Circle.exp (e i k))) = x (i + 1)) ∧
      (∀ i < m, ∀ k θ, (∀ j < m, j ≠ i → c i k (Circle.exp θ) ∉ circleSet (c j)) →
        HasJump f (c i k) θ (crossCount θ (s i k) (e i k))) ∧
      ∀ (g : C(S, Circle)) (H : ℕ → Fin d → ℝ → ℝ),
        (∀ i < m, ∀ k, IsCircleLift g (c i k) (H i k)) →
        ∑ i ∈ Finset.range m, ∑ k, (H i k (e i k) - H i k (s i k)) = 0 := by
  classical
  obtain ⟨hvert, hedge⟩ := hu
  choose V hV using fun i (hi : i < m) =>
    exists_isBoundaryLift (hc i hi) (t₀ := t i) (t₁ := t (i + 1)) fun r hr => hedge i hi r hr
  set v : ℕ → Fin d → ℝ → ℝ := fun i => if h : i < m then V i h else fun _ _ => 0 with hv
  have hlift : ∀ i < m, IsBoundaryLift (c i) u (t i) (t (i + 1)) (v i) := fun i hi => by
    simp only [hv, dif_pos hi]
    exact hV i hi
  have hoff : ∀ w, (∀ i < m, w ∉ circleSet (c i)) → ∀ z ∈ sphere (0 : ℂ) 1, ∀ P,
      SymmetricProductSpace.mk P = diskExtension u z → ∀ k, P k ≠ w := by
    intro w hw z hz P hP k hk
    obtain ⟨i, hi, r, hr, rfl⟩ := exists_mem_arc hend z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 (((hlift i hi).2 r hr).trans hP.symm)
    exact hw i hi (mem_iUnion.2 ⟨σ k, hk ▸ (congrFun hσ k).symm ▸ mem_range_self _⟩)
  obtain ⟨f, hf⟩ : ∃ f : S → ℤ, ∀ w, (∀ i < m, w ∉ circleSet (c i)) → HasWindingAt w u (f w) := by
    refine ⟨fun w => if h : ∃ k, HasWindingAt w u k then h.choose else 0, fun w hw => ?_⟩
    have h := exists_hasWindingAt fun z hz => hoff w hw z (mem_sphere_zero_iff_norm.2 hz)
    simp only [dif_pos h]
    exact h.choose_spec
  have hcompl : ∀ w ∈ (⋃ i ∈ Finset.range m, circleSet (c i))ᶜ, ∀ i < m,
      w ∉ circleSet (c i) := fun w hw i hi h =>
    hw (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, h⟩)
  refine ⟨f, fun i k => v i k (t i), fun i k => v i k (t (i + 1)), hf, fun w hw w' hw' => ?_,
    fun i hi => ⟨((hlift i hi).2 _ (left_mem_Icc.2 (hmono i hi))).trans (hvert i hi.le),
      ((hlift i hi).2 _ (right_mem_Icc.2 (hmono i hi))).trans (hvert (i + 1) hi)⟩,
    fun i hi k θ hθ => hasJump_polygon hm hmono hend hc hlift
      (fun w hw => hf w fun j hj h => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact hw j hj l hl) hi k θ fun j hj hne l hl => hθ j hj hne (mem_iUnion.2 ⟨l, hl⟩),
    fun g H hH => sum_circleLift_increase_eq_zero g u hmono hend hlift hH⟩
  have hmem := connectedComponentIn_subset _ _ hw'
  exact (hf w' (hcompl w' hmem)).unique (HasDiscWinding.of_isPreconnected
    SymmetricProductSpace.isQuotientMap_mk mk_fibres
    (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn
    (fun z hz => hoff z (hcompl z (connectedComponentIn_subset _ _ hz)))
    (mem_connectedComponentIn hw) hw' (hf w (hcompl w hw)))

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
