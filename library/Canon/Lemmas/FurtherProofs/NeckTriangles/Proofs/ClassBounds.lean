/-
The multiplicities of the holomorphic triangles of a stabilised triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TrianglePositive
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Canon.Lemmas.FurtherProofs.NeckTriangles.LimitCount
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMarks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.OldClasses

/-!
# The multiplicities of triangles of a stabilised triple

A holomorphic triangle of the model of a stabilised triple has no negative multiplicities.  If its
index is at most that of the torus at its corners, the class of the triple below it, with what is
added to it, is bounded, and so are the multiplicities of the triangle.

## Main results

* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldTriangles.exists_class_of_nonneg`: the bounds.
* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldTriangles.exists_class`: those of triangles.
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

section Regions

variable {D : MultiDiagram 3} {x y v : SymmetricProductSpace D.Surface D.d}
  {ψ : TriangleClass (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
    (torus (range ∘ D.curve 2)) x y v} {f : D.Surface → ℤ}
  (hf : HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ f)

include hf

/-- The multiplicities of a class of triangles are constant on the regions of the circles. -/
theorem eq_of_mem_connectedComponentIn {p w : D.Surface}
    (hp : p ∈ connectedComponentIn (circleUnion D)ᶜ w) : f p = f w := by
  have hoff : ∀ q ∉ circleUnion D, ∀ a k, q ∉ (range ∘ D.curve a) k := fun q hq a k =>
    D.notMem_circle hq a k
  have hp' := hoff p (connectedComponentIn_subset _ _ hp)
  have hw := hoff w (connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩)
  exact isTriangleMultiplicity_unique (fun k => ⟨hp' 0 k, hp' 1 k, hp' 2 k⟩)
    (hf p (hp' 0) (hp' 1) (hp' 2))
    (isTriangleMultiplicity_of_mem_connectedComponentIn hp (hf w (hw 0) (hw 1) (hw 2)))

/-- They are constant on a coordinate disc off the circles. -/
theorem eq_of_mem_coord_source {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4) (hdis : Disjoint (c.coord 0).source (circleUnion D))
    {p : D.Surface} (hp : p ∈ (c.coord 0).source) : f p = f (c.point 0) := by
  refine eq_of_mem_connectedComponentIn hf (IsPreconnected.subset_connectedComponentIn ?_
    (c.point_mem 0) (fun a ha => disjoint_left.1 hdis ha) hp)
  rw [← (c.coord 0).symm_image_target_eq_source, hc]
  exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)

end Regions

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}

/-- The points of the model over old points off the circles are off the circles. -/
theorem oldMap_notMem_circleUnion {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    {p : D.Surface} (hp : p ∈ (oldMap c).source) (hpD : p ∉ circleUnion D) :
    oldMap c p ∉ circleUnion (modelMultiDiagram D c hc hdis hδ) := by
  rw [circleUnion_modelMultiDiagram]
  rintro (⟨q, hq, he⟩ | h)
  · refine hpD ((oldMap c).injOn ?_ hp he ▸ hq)
    rw [oldMap_source]
    exact notMem_small_disc c fun h => disjoint_left.1 hdis h (Or.inl hq)
  · exact oldMap_notMem_newMap_image c hp (disjoint_iUnion_right.2 fun i =>
      disjoint_right.2 (forall_mem_range.2 (hδ.notMem i))) hc h

/-- The points of the model over those near the marked points of the torus are off the circles. -/
theorem newMap_notMem_circleUnion (T : MarkedCircles) {e : AngleTorus}
    (he : e ∈ markDiscs T.mark (2 * T.radius)) :
    newMap c e ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) := by
  obtain ⟨hes, het⟩ := mem_newMap_source_crossNbhd hc
    (crossNbhd_mono (by norm_num) (T.markDiscs_subset he))
  rw [circleUnion_modelMultiDiagram]
  rintro (⟨q, hq, hqe⟩ | ⟨e', he', hee'⟩)
  · refine het (hqe ▸ (oldMap c).map_source ?_)
    rw [oldMap_source]
    exact notMem_small_disc c fun h => disjoint_left.1 hdis h (Or.inl hq)
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 he'
    have hs : T.circle i s ∈ (newMap c).source := by
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)
    exact disjoint_left.1 (T.markDiscs_disjoint i) he
      ((newMap c).injOn hs hes hee' ▸ mem_range_self s)

/-- **The bounds.**  Let the multiplicities of a class of triangles of the model be non-negative,
and its index at most that of the torus at its corners.  It comes from a class of the triple, and
its multiplicities are at most `N` at the old points and at most `N + b N` everywhere. -/
theorem MarkedCircles.HasOldTriangles.exists_class_of_nonneg {T : MarkedCircles} {b : ℕ → ℕ}
    (hb : T.HasOldTriangles b) (hk : D.k = 1) {V : ∀ i j, Set (D.Generator i j)} {N : ℕ}
    (hN : HasLowTriangleBound D V N) (Δ : MultiAnalyticData D)
    {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2} (hx : x ∈ V 0 1)
    (hy : y ∈ V 1 2) (hv : v ∈ V 0 2) {e e₁ e₂ : AngleTorus}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e₁))
    (hv' : v'.1 = gluePoint (oldMap c) (v.1, newMap c e₂))
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'} {μ' : ℤ}
    (hμ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' μ')
    (hσ : μ' ≤ T.triangleIndex e e₁ e₂) {g : ModelSurface c → ℤ}
    (hg : HS.IsTriangleMultiplicities ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' g)
    (hg0 : ∀ p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem), 0 ≤ g p) :
    ∃ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ) (k : ℕ),
      HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ f ∧
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ ∧
      μ' = μ + 2 * m + T.triangleIndex e e₁ e₂ ∧
      (∀ p ∈ (oldMap c).source, p ∉ circleUnion D → g (oldMap c p) = f p + m) ∧
      f (c.point 0) + m = k ∧ k ≤ N ∧
      ∀ p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem), g p ≤ N + b N := by
  obtain ⟨ψ, f, μ, m, t, hf, hμ, hμeq, hold, hmark, hbt⟩ := hb hk hc hdis hx' hy' hv' ψ' hg hμ'
  have hdis' : Disjoint (c.coord 0).source (circleUnion D) := hdis.mono_right subset_union_left
  -- the old multiplicities
  have hold0 : ∀ p ∈ (oldMap c).source, p ∉ circleUnion D → 0 ≤ f p + m := fun p hp hpD =>
    hold p hp hpD ▸ hg0 _ (oldMap_notMem_circleUnion T.isTorusSystem hp hpD)
  have hneck := (neck_coord c hc).1
  have hf0 : ∀ p ∉ circleUnion D, 0 ≤ f p + m := fun p hpD => by
    by_cases hp : p ∈ (c.coord 0).source
    · rw [eq_of_mem_coord_source hf hc hdis' hp, ← eq_of_mem_coord_source hf hc hdis' hneck.2]
      exact hold0 _ hneck.1 (disjoint_left.1 hdis' hneck.2)
    · exact hold0 p (by rw [oldMap_source]; exact notMem_small_disc c hp) hpD
  have hfN := hN x hx y hy v hv ψ f μ m hf hμ (by rw [hk]; push_cast; linarith) hf0
  have hcen : c.point 0 ∉ circleUnion D := disjoint_left.1 hdis' (c.point_mem 0)
  have hkeq : ((f (c.point 0) + m).toNat : ℤ) = f (c.point 0) + m :=
    Int.toNat_of_nonneg (hf0 _ hcen)
  refine ⟨ψ, f, μ, m, (f (c.point 0) + m).toNat, hf, hμ, hμeq, hold, hkeq.symm,
    by exact_mod_cast hkeq.trans_le (hfN _ hcen), fun p hp => ?_⟩
  -- the multiplicities at the marked points of the torus
  have hmarkD : ∀ i, newMap c (AngleTorus.proj (T.mark i)) ∉
      circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) := fun i =>
    newMap_notMem_circleUnion T ⟨T.mark i, mem_iUnion.2 ⟨i, mem_closedBall_self
      (mul_nonneg zero_le_two T.radius_pos.le)⟩, rfl⟩
  have ht : ∀ i, g (newMap c (AngleTorus.proj (T.mark i))) ≤ N + b N := fun i => by
    have h := hbt N (fun j => by linarith [hg0 _ (hmarkD j), hmark j, hfN _ hcen]) i
    exact (hmark i).trans_le (add_le_add (hfN _ hcen) h)
  obtain ⟨z, hz, hzp⟩ := exists_mark_mem_model_component hc hdis T.isTorusSystem
    (fun e he => (T.exists_mem_component e he).imp_right fun ⟨i, hi⟩ => ⟨_, mem_range_self i, hi⟩)
    Δ.meetsEveryRegion hp
  rw [← eq_of_mem_connectedComponentIn (D := modelMultiDiagram D c hc hdis T.isTorusSystem) hg hzp]
  have hz' := connectedComponentIn_subset _ _ hzp
  have hNb : (0 : ℤ) ≤ b N := Int.natCast_nonneg _
  have hle : ∀ q ∈ (oldMap c).source, oldMap c q = z → g z ≤ N + b N := fun q hq hqz => by
    have hqD : q ∉ circleUnion D := fun h => hz' (by
      rw [circleUnion_modelMultiDiagram]
      exact Or.inl ⟨q, h, hqz⟩)
    rw [← hqz, hold q hq hqD]
    exact le_add_of_le_of_nonneg (hfN q hqD) (Nat.cast_nonneg _)
  rcases hz with (rfl | ⟨q, hq, rfl⟩) | ⟨_, ⟨i, rfl⟩, rfl⟩
  · exact hle _ hneck.1 rfl
  · exact hle q (by rw [oldMap_source]; exact notMem_small_disc c hq.2) rfl
  · exact ht i

/-- The bounds for the classes of holomorphic triangles. -/
theorem MarkedCircles.HasOldTriangles.exists_class {T : MarkedCircles} {b : ℕ → ℕ}
    (hb : T.HasOldTriangles b) (hk : D.k = 1) {V : ∀ i j, Set (D.Generator i j)} {N : ℕ}
    (hN : HasLowTriangleBound D V N) (Δ : MultiAnalyticData D)
    {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
    {Jab Jbc Jac : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn} {τ : ℝ}
    {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
    (hfam : IsTriangleFamily (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
      Δ'.marked Δ'.nearDiagonal Δ'.metric Jab Jbc Jac τ K')
    {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2} (hx : x ∈ V 0 1)
    (hy : y ∈ V 1 2) (hv : v ∈ V 0 2) {e e₁ e₂ : AngleTorus}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e₁))
    (hv' : v'.1 = gluePoint (oldMap c) (v.1, newMap c e₂))
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'}
    (hψ' : (triangleModuli 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      K' ψ').Nonempty) {μ' : ℤ}
    (hμ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' μ')
    (hσ : μ' ≤ T.triangleIndex e e₁ e₂) {g : ModelSurface c → ℤ}
    (hg : HS.IsTriangleMultiplicities ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' g) :
    ∃ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ) (k : ℕ),
      HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ f ∧
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ ∧
      μ' = μ + 2 * m + T.triangleIndex e e₁ e₂ ∧
      (∀ p ∈ (oldMap c).source, p ∉ circleUnion D → g (oldMap c p) = f p + m) ∧
      f (c.point 0) + m = k ∧ k ≤ N ∧
      ∀ p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem), g p ≤ N + b N :=
  hb.exists_class_of_nonneg hk hN Δ hx hy hv hx' hy' hv' hμ' hσ hg fun p hp => by
    have hoff := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hp
    exact Δ'.nonneg_of_triangleModuli hfam hψ' (hoff 0) (hoff 1) (hoff 2)
      (hg p (hoff 0) (hoff 1) (hoff 2))

end FurtherProofs.NeckTriangles

end
