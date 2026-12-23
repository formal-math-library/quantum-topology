/-
The multiplicities of the holomorphic discs of a stabilised triple.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ClassBounds

/-!
# The multiplicities of discs of a stabilised triple

Let a class of discs of the model of a stabilised triple have no negative multiplicities, as that of
a holomorphic disc.  If its index is at most one more than that of the torus at its corners, the
class of the pair below it, with what is added to it, is bounded, and so are its multiplicities.

## Main results

* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldDiscs.exists_class_of_nonneg`: the bounds.
* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldDiscs.exists_class`: holomorphic discs.
* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldDiscs.domain_eq_zero`: classes without old
  multiplicities.
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}

section Pair

variable {n : ℕ} {D : MultiDiagram n} {i j : Fin n}

/-- A point off all circles is off those of a pair. -/
theorem mem_offCurves_of_notMem_circleUnion {p : D.Surface} (hp : p ∉ circleUnion D) :
    p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨D.notMem_circle hp i, D.notMem_circle hp j⟩

/-- The domain of a class of discs of a pair is constant on a coordinate disc off the circles. -/
theorem domain_eq_of_mem_coord_source {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4) (hdis : Disjoint (c.coord 0).source (circleUnion D))
    {x y : D.Generator i j} {φ : D.DiscClass x y} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f) {p : D.Surface}
    (hp : p ∈ (c.coord 0).source) : f p = f (c.point 0) := by
  have hcl : ∀ i k, IsClosed (range (D.curve i k)) := fun i k =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed
  have hsub : (c.coord 0).source ⊆ offCurves (range ∘ D.curve i) (range ∘ D.curve j) :=
    fun q hq => mem_offCurves_of_notMem_circleUnion (disjoint_left.1 hdis hq)
  refine hf.eq_of_mem_connectedComponentIn (hcl i) (hcl j) (hsub (c.point_mem 0))
    (IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0) hsub hp)
  rw [← (c.coord 0).symm_image_target_eq_source, hc]
  exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)

/-- Near every point off the circles of a pair its domains have the same value at a point off all
circles. -/
theorem exists_domain_eq {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j)) : ∃ q ∉ circleUnion D,
      ∀ {x y : D.Generator i j} {φ : D.DiscClass x y} {f : D.Surface → ℤ},
        IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f →
        ∀ z ∈ connectedComponentIn (circleUnion D)ᶜ q, f z = f p := by
  have hcl : ∀ i k, IsClosed (range (D.curve i k)) := fun i k =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨q, hqp, hq⟩ := D.dense_compl_curves.inter_open_nonempty _
    (isOpen_offCurves (hcl i) (hcl j)).connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
  refine ⟨q, hq, fun hf z hz => hf.eq_of_mem_connectedComponentIn (hcl i) (hcl j) hp ?_⟩
  rw [connectedComponentIn_eq hqp]
  exact connectedComponentIn_mono q (fun a ha => mem_offCurves_of_notMem_circleUnion ha) hz

end Pair

/-- **Every multiplicity** of a class of discs of the model is one at an old point or at a marked
point of the torus, the same for all classes. -/
theorem MarkedCircles.exists_old_or_mark (T : MarkedCircles) {i j : Fin 3} {p : ModelSurface c}
    (hp : p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) :
    ∃ z : ModelSurface c, ((∃ q ∈ (oldMap c).source, q ∉ circleUnion D ∧ oldMap c q = z) ∨
        ∃ a, newMap c (AngleTorus.proj (T.mark a)) = z) ∧
      ∀ {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
        {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
        {g : ModelSurface c → ℤ},
        IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g → g p = g z := by
  obtain ⟨q, hq, hqp⟩ := exists_domain_eq hp
  obtain ⟨z, hz, hzq⟩ := exists_mark_mem_model_component hc hdis T.isTorusSystem
    (fun e he => (T.exists_mem_component e he).imp_right fun ⟨i, hi⟩ => ⟨_, mem_range_self i, hi⟩)
    (fun x hx => ⟨x, mem_univ x, mem_connectedComponentIn hx⟩) hq
  have hz' := connectedComponentIn_subset _ _ hzq
  have hold : ∀ q ∈ (oldMap c).source, oldMap c q = z → q ∉ circleUnion D := fun q hq hqz h =>
    hz' (by
      rw [circleUnion_modelMultiDiagram]
      exact Or.inl ⟨q, h, hqz⟩)
  refine ⟨z, ?_, fun hg => (hqp hg z hzq).symm⟩
  rcases hz with (rfl | ⟨q, hq, rfl⟩) | ⟨_, ⟨i, rfl⟩, rfl⟩
  · exact Or.inl ⟨_, (neck_coord c hc).1.1, hold _ (neck_coord c hc).1.1 rfl, rfl⟩
  · have hs : q ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c hq.2
    exact Or.inl ⟨q, hs, hold q hs rfl, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Generators of the model with a class of discs between them are over such generators. -/
theorem MarkedCircles.HasOldDiscs.nonempty_class {T : MarkedCircles} {b : ℕ → ℕ}
    (hb : T.HasOldDiscs b) (hk : D.k = 1) {i j : Fin 3} (hij : i < j) {x y : D.Generator i j}
    {e e' : AngleTorus} {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e'))
    (φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y') :
    Nonempty (D.DiscClass x y) := by
  obtain ⟨g, hg⟩ := exists_isDomain φ'
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne) φ'
  exact ⟨(hb hk hc hdis hij hx' hy' φ' hg hμ).choose⟩

section Bounds

variable {T : MarkedCircles} {b : ℕ → ℕ} (hb : T.HasOldDiscs b) (hk : D.k = 1) {i j : Fin 3}
  (hij : i < j) {V : Set (D.Generator i j)} {N : ℕ}
  (hN : HasLowDomainBound (D.pair i j hij.ne) V N) {x y : D.Generator i j} (hx : x ∈ V) (hy : y ∈ V)
  {e e' : AngleTorus} {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
  (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e'))
  {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'} {μ' : ℤ}
  (hμ' : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' μ')
  (hσ : μ' ≤ 1 + T.discIndex i j e e') {g : ModelSurface c → ℤ}
  (hg : IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g)

include hb hk hN hx hy hx' hy' hμ' hσ hg

/-- **The bounds.**  Let the index of a class of the model be at most one more than that of the
torus at its corners, and let its multiplicities be nowhere negative.  It comes from a class of the
pair, and its multiplicities are at most `N` at the old points and at most `N + b N` everywhere. -/
theorem MarkedCircles.HasOldDiscs.exists_class_of_nonneg
    (hg0 : ∀ p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j), 0 ≤ g p) :
    ∃ (φ : D.DiscClass x y) (f : D.Surface → ℤ) (μ m : ℤ) (k : ℕ),
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧
      μ' = μ + 2 * m + T.discIndex i j e e' ∧
      (∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
        g (oldMap c p) = f p + m) ∧
      f (c.point 0) + m = k ∧ k ≤ N ∧
      ∀ p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j), g p ≤ N + b N := by
  obtain ⟨φ, f, μ, m, t, hf, hμ, hμeq, hold, hmark, hbt⟩ := hb hk hc hdis hij hx' hy' φ' hg hμ'
  have hdis' : Disjoint (c.coord 0).source (circleUnion D) := hdis.mono_right subset_union_left
  -- the old multiplicities
  have hold0 : ∀ p ∈ (oldMap c).source, p ∉ circleUnion D → 0 ≤ f p + m := fun p hp hpD =>
    hold p hp (mem_offCurves_of_notMem_circleUnion hpD) ▸ hg0 _
      (mem_offCurves_of_notMem_circleUnion (oldMap_notMem_circleUnion T.isTorusSystem hp hpD))
  have hneck := (neck_coord c hc).1
  have hf0 : ∀ p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j), 0 ≤ f p + m := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := exists_domain_eq hp
    rw [← hqp hf q (mem_connectedComponentIn hq)]
    by_cases hqc : q ∈ (c.coord 0).source
    · rw [domain_eq_of_mem_coord_source hc hdis' hf hqc,
        ← domain_eq_of_mem_coord_source hc hdis' hf hneck.2]
      exact hold0 _ hneck.1 (disjoint_left.1 hdis' hneck.2)
    · exact hold0 q (by rw [oldMap_source]; exact notMem_small_disc c hqc) hq
  have hfN := hN x hx y hy φ f μ m hμ hf (by
    show μ + 2 * m * (D.k : ℤ) ≤ 1
    rw [hk]
    push_cast
    linarith) hf0
  have hcen := mem_offCurves_of_notMem_circleUnion (i := i) (j := j)
    (disjoint_left.1 hdis' (c.point_mem 0))
  have hkeq : ((f (c.point 0) + m).toNat : ℤ) = f (c.point 0) + m :=
    Int.toNat_of_nonneg (hf0 _ hcen)
  refine ⟨φ, f, μ, m, (f (c.point 0) + m).toNat, hf, hμ, hμeq, hold, hkeq.symm,
    by exact_mod_cast hkeq.trans_le (hfN _ hcen), fun p hp => ?_⟩
  -- the multiplicities at the marked points of the torus
  have hmarkD : ∀ a, newMap c (AngleTorus.proj (T.mark a)) ∈
      offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) := fun a =>
    mem_offCurves_of_notMem_circleUnion (newMap_notMem_circleUnion T ⟨T.mark a, mem_iUnion.2 ⟨a,
      mem_closedBall_self (by linarith [T.radius_pos])⟩, rfl⟩)
  have ht : ∀ a, g (newMap c (AngleTorus.proj (T.mark a))) ≤ N + b N := fun a => by
    have h := hbt N (fun a => by linarith [hg0 _ (hmarkD a), hmark a, hfN _ hcen]) a
    linarith [hmark a, hfN _ hcen]
  obtain ⟨z, ⟨q, hq, hqD, rfl⟩ | ⟨a, rfl⟩, hpz⟩ := T.exists_old_or_mark hp
  · rw [hpz hg, hold q hq (mem_offCurves_of_notMem_circleUnion hqD)]
    linarith [hfN q (mem_offCurves_of_notMem_circleUnion hqD), Int.natCast_nonneg (b N)]
  · exact (hpz hg).trans_le (ht a)

/-- **Holomorphic discs** have no negative multiplicities, so the bounds hold for them. -/
theorem MarkedCircles.HasOldDiscs.exists_class
    {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (hP : (Δ'.pairData i j hij.ne).IsPath P)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) P
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ') :
    ∃ (φ : D.DiscClass x y) (f : D.Surface → ℤ) (μ m : ℤ) (k : ℕ),
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧
      μ' = μ + 2 * m + T.discIndex i j e e' ∧
      (∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
        g (oldMap c p) = f p + m) ∧
      f (c.point 0) + m = k ∧ k ≤ N ∧
      ∀ p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j), g p ≤ N + b N := by
  refine hb.exists_class_of_nonneg hk hij hN hx hy hx' hy' hμ' hσ hg ?_
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := (Δ'.pairData i j hij.ne).exists_isNearlySymmetric
  obtain ⟨g₀, hg₀, h0⟩ := exists_nonneg_isDomain
    (fun k => (((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j
      hij.ne).isClosed_circles k).1)
    (fun k => (((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j
      hij.ne).isClosed_circles k).2)
    (Δ'.pairData i j hij.ne).meetsEveryRegion hV hBV hP.2.1 hu
  exact fun p hp => hg.eqOn hg₀ hp ▸ h0 p hp

end Bounds

/-- **Classes without old multiplicities.**  If `b 0` is at most one, a class of the model from a
generator to itself that has no multiplicities at the old points, and nowhere negative ones, has
none: those of its double at the marked points are even and at most one. -/
theorem MarkedCircles.HasOldDiscs.domain_eq_zero {T : MarkedCircles} {b : ℕ → ℕ}
    (hb : T.HasOldDiscs b) (hb1 : b 0 ≤ 1) (hk : D.k = 1) {i j : Fin 3} (hij : i < j)
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' x'} {g : ModelSurface c → ℤ}
    (hg : IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g)
    (hg0 : ∀ p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j), 0 ≤ g p)
    (hold : ∀ p ∈ (oldMap c).source, p ∉ circleUnion D → g (oldMap c p) = 0) {p : ModelSurface c}
    (hp : p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) : g p = 0 := by
  obtain ⟨x, e, he, hx⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
  have hx' := congrArg Subtype.val hx
  have hg2 := isDomain_juxtapose x'.2 x'.2 x'.2 hg hg
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne) (juxtapose φ' φ')
  obtain ⟨_, f, _, m, t, hf, -, -, hfg, hgt, hbt⟩ := hb hk hc hdis hij hx' hx' _ hg2 hμ
  have hneck := (neck_coord c hc).1
  have hdis' : Disjoint (c.coord 0).source (circleUnion D) := hdis.mono_right subset_union_left
  have hcen : f (c.point 0) + m = 0 := by
    have hac := disjoint_left.1 hdis' hneck.2
    rw [← domain_eq_of_mem_coord_source hc hdis' hf hneck.2,
      ← hfg _ hneck.1 (mem_offCurves_of_notMem_circleUnion hac)]
    exact (congrArg₂ (· + ·) (hold _ hneck.1 hac) (hold _ hneck.1 hac)).trans (add_zero 0)
  have hmark : ∀ a, 0 ≤ g (newMap c (AngleTorus.proj (T.mark a))) := fun a =>
    hg0 _ (mem_offCurves_of_notMem_circleUnion (newMap_notMem_circleUnion T ⟨T.mark a,
      mem_iUnion.2 ⟨a, mem_closedBall_self (by linarith [T.radius_pos])⟩, rfl⟩))
  have hgt' : ∀ a, g (newMap c (AngleTorus.proj (T.mark a))) +
      g (newMap c (AngleTorus.proj (T.mark a))) = t a := fun a =>
    (hgt a).trans (by rw [hcen, zero_add])
  obtain ⟨z, ⟨q, hq, hqD, rfl⟩ | ⟨a, rfl⟩, hpz⟩ := T.exists_old_or_mark hp
  · exact (hpz hg).trans (hold q hq hqD)
  · have h1 := hbt 0 (fun a => by have := hmark a; have := hgt' a; omega) a
    have h2 := hpz hg
    have h3 := hmark a
    have h4 := hgt' a
    omega

end FurtherProofs.NeckTriangles

end
