/-
Polygons with equal turns of maps to the circle have domains that differ by a constant.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.EdgeTurns

/-!
# Turns along the edges of a polygon and domains

On a surface let finitely many families of circles have dual maps to the circle.  The product of
such a map over the entries of a tuple has an angle along a map of a polygon, whose increases
between the vertices are its increases along the edges.  Two polygons with the same vertices for
which all these increases agree therefore pass every angle equally often along each edge, so
their windings differ, at the points off all the curves, by one constant.

## Main results

* `FloerAnalysis.Bubble.exists_eq_add_const_of_polygon_turns`: the constant.
-/

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Real Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Arcs between the same points along which the dual maps turn equally pass every angle equally
often. -/
theorem crossCount_eq_of_turns [T2Space S] {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {U : Fin d → C(S, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨c j, hc.continuous j⟩) = if j = i then 1 else 0)
    {p q : SymmetricProductSpace S d} {s t σ τ : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = p)
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = q)
    (hσ : SymmetricProductSpace.mk (fun k => c k (Circle.exp (σ k))) = p)
    (hτ : SymmetricProductSpace.mk (fun k => c k (Circle.exp (τ k))) = q)
    (hturn : ∀ i, ∀ H : Fin d → C(ℝ, ℝ), (∀ k θ, Circle.exp (H k θ) = U i (c k (Circle.exp θ))) →
      ∑ k, (H k (t k) - H k (s k)) = ∑ k, (H k (τ k) - H k (σ k))) (k : Fin d) (θ : ℝ) :
    crossCount θ (s k) (t k) = crossCount θ (σ k) (τ k) := by
  choose H hH using fun i k => Circle.exists_lift ((U i).comp ⟨c k, hc.continuous k⟩)
  have h := crossCount_eq_sum hc hU hH (l := 1) (p := ![p, q]) (s := s) (t := t)
    (σ := fun _ => σ) (τ := fun _ => τ) hs ht
    (fun j => by rw [Fin.fin_one_eq_zero j]; exact hσ)
    (fun j => by rw [Fin.fin_one_eq_zero j]; exact hτ)
    (fun i => by rw [Fin.sum_univ_one]; exact hturn i (H i) (hH i)) k θ
  rwa [Fin.sum_univ_one] at h

variable [RiemannSurface S] [Nonempty S]

/-- **Domains from turns, for polygons.**  Let the families of the edges of two polygons with the
same vertices meet in finitely many points and have dual maps to the circle.  If along each edge
the angles of the products of its dual maps increase equally along both, then off all the curves
their windings differ by one constant. -/
theorem exists_eq_add_const_of_polygon_turns [PreconnectedSpace S] {m : ℕ} (hm : 2 ≤ m)
    {t : ℕ → ℝ} (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π)
    {c : ℕ → Fin d → Circle → S} (hc : ∀ i < m, IsCurveFamily (c i))
    (hcross : ∀ i < m, ∀ i' < m, i ≠ i' → (circleSet (c i) ∩ circleSet (c i')).Finite)
    {U : ℕ → Fin d → C(S, Circle)}
    (hU : ∀ i (hi : i < m) k j, Circle.degree ((U i k).comp ⟨c i j, (hc i hi).continuous j⟩) =
      if j = k then 1 else 0)
    {p : ℕ → SymmetricProductSpace S d}
    {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : Polygon.IsPolygonMap SymmetricProductSpace.mk m t c p u)
    (hu₀ : Polygon.IsPolygonMap SymmetricProductSpace.mk m t c p u₀) {f f₀ : S → ℤ}
    (hf : ∀ q, (∀ i < m, ∀ k, q ∉ range (c i k)) → HasWindingAt q u (f q))
    (hf₀ : ∀ q, (∀ i < m, ∀ k, q ∉ range (c i k)) → HasWindingAt q u₀ (f₀ q))
    (hturn : ∀ i < m, ∀ k, ∀ Θ Θ₀ : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap (U i k) (u z)) →
      (∀ z, Circle.exp (Θ₀ z) = ClassExistence.productMap (U i k) (u₀ z)) →
      ∀ z z' : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (t i * Complex.I) →
        (z' : ℂ) = Complex.exp (t (i + 1) * Complex.I) → Θ z' - Θ z = Θ₀ z' - Θ₀ z) :
    ∃ K : ℤ, ∀ q, (∀ i < m, ∀ k, q ∉ range (c i k)) → f q = f₀ q + K := by
  choose! v hv using fun i hi => exists_isBoundaryLift (hc i hi) (hu.2 i hi)
  choose! w hw using fun i hi => exists_isBoundaryLift (hc i hi) (hu₀.2 i hi)
  -- passages along the edges
  have hcount : ∀ i < m, ∀ k θ, crossCount θ (v i k (t i)) (v i k (t (i + 1))) =
      crossCount θ (w i k (t i)) (w i k (t (i + 1))) := fun i hi => by
    have hl := left_mem_Icc.2 (hmono i hi)
    have hr := right_mem_Icc.2 (hmono i hi)
    refine crossCount_eq_of_turns (hc i hi) (hU i hi) (((hv i hi).2 _ hl).trans (hu.1 i hi.le))
      (((hv i hi).2 _ hr).trans (hu.1 (i + 1) hi)) (((hw i hi).2 _ hl).trans (hu₀.1 i hi.le))
      (((hw i hi).2 _ hr).trans (hu₀.1 (i + 1) hi)) fun k H hH => ?_
    obtain ⟨Θ, hΘ⟩ :=
      exists_angle_closedBall ((ClassExistence.productMap (d := d) (U i k)).comp u)
    obtain ⟨Θ₀, hΘ₀⟩ :=
      exists_angle_closedBall ((ClassExistence.productMap (d := d) (U i k)).comp u₀)
    let pt : ℝ → closedBall (0 : ℂ) 1 := fun s => ⟨Complex.exp (s * Complex.I),
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le⟩
    rw [← turn_eq_sum (hmono i hi) (hv i hi) hH hΘ (z₀ := pt (t i)) (z₁ := pt (t (i + 1))) rfl rfl,
      ← turn_eq_sum (hmono i hi) (hw i hi) hH hΘ₀ (z₀ := pt (t i)) (z₁ := pt (t (i + 1))) rfl rfl]
    exact hturn i hi k Θ Θ₀ hΘ hΘ₀ _ _ rfl rfl
  -- the difference jumps nowhere
  set C : Fin m → Fin d → Circle → S := fun i => c i
  set Z : Set S := ⋃ (i : Fin m) (i' : Fin m) (_ : i ≠ i'), circleSet (C i) ∩ circleSet (C i')
  have hjump : ∀ i k θ, C i k (Circle.exp θ) ∉ Z → HasJump (f - f₀) (C i k) θ 0 := by
    intro i k θ hZ
    have hp : ∀ i' < m, i' ≠ i.1 → ∀ j, c i k (Circle.exp θ) ∉ range (c i' j) :=
      fun i' hi' hne j hj => hZ (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨i', hi'⟩, mem_iUnion.2
        ⟨fun h => hne (congrArg Fin.val h).symm, mem_iUnion.2 ⟨k, mem_range_self _⟩,
          mem_iUnion.2 ⟨j, hj⟩⟩⟩⟩)
    simpa [C, hcount i i.2 k θ] using (hasJump_polygon hm hmono hend hc hv hf i.2 k θ hp).sub
      (hasJump_polygon hm hmono hend hc hw hf₀ i.2 k θ hp)
  -- and is constant on the regions
  have hoff : ∀ {q}, q ∈ (⋃ i, circleSet (C i))ᶜ → ∀ i < m, ∀ k, q ∉ range (c i k) :=
    fun hq i hi k hk => hq (mem_iUnion.2 ⟨⟨i, hi⟩, mem_iUnion.2 ⟨k, hk⟩⟩)
  have hwind : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {f : S → ℤ},
      Polygon.IsPolygonMap SymmetricProductSpace.mk m t c p u →
      (∀ q, (∀ i < m, ∀ k, q ∉ range (c i k)) → HasWindingAt q u (f q)) →
      ∀ r ∈ (⋃ i, circleSet (C i))ᶜ,
        ∀ r' ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ r, f r' = f r := by
    intro u f hu hf r hr r' hr'
    refine (hf r' (hoff (connectedComponentIn_subset _ _ hr'))).unique
      (HasDiscWinding.of_isPreconnected SymmetricProductSpace.isQuotientMap_mk mk_fibres
        (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn
        (fun z hz ζ hζ P hP j hj => ?_) (mem_connectedComponentIn hr) hr' (hf r (hoff hr)))
    obtain ⟨i, hi, s, hs, rfl⟩ := exists_mem_arc hend ζ (mem_sphere_zero_iff_norm.1 hζ)
    obtain ⟨Q, hQ, hQu⟩ := hu.2 i hi s hs
    obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 (hQu.trans hP.symm)
    obtain ⟨θ, hθ⟩ := hQ (σ j)
    refine hoff (connectedComponentIn_subset _ _ hz) i hi (σ j) ⟨θ, ?_⟩
    rw [hθ, ← hj, hσ]
    rfl
  rcases ((⋃ i, circleSet (C i))ᶜ).eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
  · exact ⟨0, fun q hq => absurd (he ▸ notMem_empty q) fun h => h fun h' => by
      obtain ⟨i, k, hk⟩ := (mem_iUnion.1 h').imp fun i => mem_iUnion.1
      exact hq i i.2 k hk⟩
  refine ⟨f q₀ - f₀ q₀, fun q hq => ?_⟩
  have hqU : q ∉ ⋃ i, circleSet (C i) := fun h => by
    obtain ⟨i, k, hk⟩ := (mem_iUnion.1 h).imp fun i => mem_iUnion.1
    exact hq i i.2 k hk
  have hZs : Z ⊆ ⋃ i, circleSet (C i) :=
    iUnion_subset fun i => iUnion_subset fun i' => iUnion_subset fun _ z hz =>
      mem_iUnion.2 ⟨i, hz.1⟩
  have key := HS.eq_zero_of_hasJump_zero (C := C) (Z := Z) (fun i => hc i i.2)
    (finite_iUnion fun i => finite_iUnion fun i' => finite_iUnion fun h =>
      hcross i i.2 i' i'.2 fun e => h (Fin.ext e))
    (fun i i' h z hz => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨i', mem_iUnion.2 ⟨h, hz⟩⟩⟩)
    (g := (f - f₀) - fun _ => f q₀ - f₀ q₀)
    (fun r hr r' hr' => by
      simp only [Pi.sub_apply, hwind hu hf r hr r' hr', hwind hu₀ hf₀ r hr r' hr'])
    (fun i k θ hz => by simpa using (hjump i k θ hz).sub (hasJump_const (f q₀ - f₀ q₀)))
    hq₀ (fun h => hq₀ (hZs h)) (sub_self _) q fun h => h.elim hqU fun h => hqU (hZs h)
  simp only [Pi.sub_apply] at key
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble
