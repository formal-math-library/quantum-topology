/-
Edges of polygons on the model of a stabilised multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# Edges on the model of a stabilised multi-diagram

A point of the torus of a family of the model over a point of the old torus has the old angles.  So
a polygon of the model and one of the diagram with the same old vertices, whose windings differ by a
constant on the old piece, pass the old circles equally often along each edge, and a map to the
circle that is one on the coordinate disc turns along them as its continuation does.

## Main definitions

* `FurtherProofs.NeckTriangles.IsSumFamily`: old circles with one of the torus.

## Main results

* `FurtherProofs.NeckTriangles.IsSumFamily.angles_eq`: the angles of a vertex.
* `FurtherProofs.NeckTriangles.IsSumFamily.turn_eq`: the turns along an edge.
* `FurtherProofs.NeckTriangles.polygon_turn_eq`: the turns along the edges of polygons.
* `FurtherProofs.NeckTriangles.triangle_turn_eq_of_model`,
  `FurtherProofs.NeckTriangles.disc_turn_eq_of_model`: triangles and discs.
-/

open Set Metric Filter Topology SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- A function on the sewn surface that is one of the old surface with a constant added, at the
points of a set, jumps as it across the old circles beside which there are points of the set. -/
theorem hasJump_of_oldMap {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {c : BoundaryCoordinates X 1} {γ : Circle → X} {θ : ℝ} (hγ : ∀ s, γ s ∈ (oldMap c).source)
    {O : Set X} (hoff : ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint γ θ ε ∈ O ∧ sidePoint γ θ (-ε) ∈ O)
    {f : X → ℤ} {g : ModelSurface c → ℤ} {m l : ℤ}
    (hold : ∀ p ∈ (oldMap c).source, p ∈ O → g (oldMap c p) = f p + m)
    (h : HasJump g (oldMap c ∘ γ) θ l) : HasJump f γ θ l := by
  have hs := hγ (Circle.exp θ)
  have hside : ∀ ε : ℝ, sidePoint (oldMap c ∘ γ) θ ε = oldMap c (sidePoint γ θ ε) := fun ε => by
    simp only [sidePoint, Function.comp_apply, velocity_oldMap_comp c hγ, chartAt_oldMap c hs,
      OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
      OpenPartialHomeomorph.symm_symm, (oldMap c).left_inv hs]
  have ht : ∀ᶠ ε : ℝ in 𝓝 0, sidePoint γ θ ε ∈ (oldMap c).source :=
    (tendsto_sidePoint γ θ).eventually ((oldMap c).open_source.mem_nhds hs)
  filter_upwards [h, hoff, nhdsWithin_le_nhds ht,
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually ht)]
    with ε hε ho hp hn
  rw [hside, hside, hold _ hp ho.1, hold _ hn ho.2] at hε
  linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}

/-- The curves `Γ` are the images of the old circles `γ` off the disc of radius four and of the
circle `δ` of the torus off that at the puncture. -/
structure IsSumFamily (c : BoundaryCoordinates X 1) (γ : Fin d → Circle → X)
    (δ : Circle → AngleTorus) (Γ : Fin (d + 1) → Circle → ModelSurface c) : Prop where
  /-- The disc has radius four. -/
  target : (c.coord 0).target = ball 0 4
  /-- The old circles. -/
  old : ∀ k, Γ k.castSucc = oldMap c ∘ γ k
  /-- The circle of the torus. -/
  new : Γ (Fin.last d) = newMap c ∘ δ
  /-- They are a family of curves. -/
  family : IsCurveFamily Γ
  /-- So are the old circles. -/
  familyOld : IsCurveFamily γ
  /-- The old circles avoid the disc. -/
  notMem : ∀ k t, γ k t ∉ (c.coord 0).source
  /-- The circle of the torus avoids the disc at the puncture. -/
  notMemNew : ∀ t, δ t ∉ (torusCoordinates.coord 0).source

namespace IsSumFamily

variable {c : BoundaryCoordinates X 1} {γ : Fin d → Circle → X} {δ : Circle → AngleTorus}
  {Γ : Fin (d + 1) → Circle → ModelSurface c} (h : IsSumFamily c γ δ Γ)

include h

/-- The old circles lie in the old piece. -/
theorem mem_source (k : Fin d) (t : Circle) : γ k t ∈ (oldMap c).source := by
  rw [oldMap_source]
  exact notMem_small_disc c (h.notMem k t)

/-- The circle of the torus lies in its piece. -/
theorem mem_source_new (t : Circle) : δ t ∈ (newMap c).source := by
  rw [newMap_source c h.target]
  exact notMem_small_disc torusCoordinates (h.notMemNew t)

/-- A tuple of the circles is an old one with a point of the torus added. -/
theorem mk_eq (s : Fin (d + 1) → Circle) :
    SymmetricProductSpace.mk (fun k => Γ k (s k)) =
      gluePoint (oldMap c) (SymmetricProductSpace.mk fun k => γ k (s k.castSucc),
        newMap c (δ (s (Fin.last d)))) := by
  rw [gluePoint_mk, eq_comm]
  refine (mk_eq_mk_iff _ _).2 ⟨finRotate (d + 1), funext fun k => ?_⟩
  refine k.lastCases ?_ fun k => ?_
  · simp [h.new]
  · simp [h.old, Fin.coeSucc_eq_succ]

/-- **The angles of a vertex**: a point of the torus of the family over a point of the old torus has
its angles on the old circles. -/
theorem angles_eq {s : Fin (d + 1) → Circle} {σ : Fin d → Circle} {q : ModelSurface c}
    (he : SymmetricProductSpace.mk (fun k => Γ k (s k)) =
      gluePoint (oldMap c) (SymmetricProductSpace.mk fun k => γ k (σ k), q)) :
    (∀ k, s k.castSucc = σ k) ∧ newMap c (δ (s (Fin.last d))) = q := by
  have hq : newMap c (δ (s (Fin.last d))) = q := by
    have hm : newMap c (δ (s (Fin.last d))) ∈ points (gluePoint (oldMap c)
        (SymmetricProductSpace.mk fun k => γ k (σ k), q)) := by
      rw [← he, mem_points_mk]
      exact ⟨Fin.last d, by simp [h.new]⟩
    rw [points_gluePoint, Multiset.mem_cons] at hm
    refine hm.resolve_right fun hm => ?_
    obtain ⟨p, hp, he⟩ := Multiset.mem_map.1 hm
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact oldMap_notMem_newMap_image c (h.mem_source k (σ k))
      (T := range δ) (Set.disjoint_right.2 (forall_mem_range.2 h.notMemNew)) h.target
      ⟨_, mem_range_self _, he.symm⟩
  refine ⟨fun k => ?_, hq⟩
  have h' := he.trans ((h.mk_eq (Fin.snoc σ (s (Fin.last d)))).trans (by simp [hq])).symm
  simpa using congrFun ((isClosedEmbedding_mk_curves h.family).injective h') k.castSucc

/-- **The turns along an edge.**  Let an arc on the torus of the family lie over an arc on the old
torus at both ends and pass one angle of each old circle as often.  A map to the circle that is one
on the piece of the torus turns equally along both. -/
theorem turn_eq {W : C(X, Circle)} {W' : C(ModelSurface c, Circle)}
    (hWold : ∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p)
    (hWnew : ∀ t ∈ (newMap c).source, W' (newMap c t) = 1)
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (d + 1))}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {a' : Fin (d + 1) → ℝ → ℝ} (ha' : IsBoundaryLift Γ u' t₀ t₁ a') {a : Fin d → ℝ → ℝ}
    (ha : IsBoundaryLift γ u t₀ t₁ a)
    (hends : ∀ t ∈ ({t₀, t₁} : Set ℝ), ∃ q, diskExtension u' (Complex.exp (t * Complex.I)) =
      gluePoint (oldMap c) (diskExtension u (Complex.exp (t * Complex.I)), q))
    (hcount : ∀ k, ∃ θ, crossCount θ (a' k.castSucc t₀) (a' k.castSucc t₁) =
      crossCount θ (a k t₀) (a k t₁))
    {Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z))
    (hΘ' : ∀ z, Circle.exp (Θ' z) = ClassExistence.productMap W' (u' z))
    {z₀ z₁ : closedBall (0 : ℂ) 1} (h₀ : (z₀ : ℂ) = Complex.exp (t₀ * Complex.I))
    (h₁ : (z₁ : ℂ) = Complex.exp (t₁ * Complex.I)) : Θ' z₁ - Θ' z₀ = Θ z₁ - Θ z₀ := by
  -- the ends agree up to whole turns
  have hturn : ∀ t ∈ ({t₀, t₁} : Set ℝ), ∀ k, ∃ m : ℤ, a' k.castSucc t = a k t + m * (2 * π) := by
    intro t htt k
    have htI : t ∈ Icc t₀ t₁ := by
      rcases htt with rfl | rfl
      exacts [left_mem_Icc.2 ht, right_mem_Icc.2 ht]
    obtain ⟨q, hq⟩ := hends t htt
    rw [← ha'.2 t htI, ← ha.2 t htI] at hq
    exact Circle.exp_eq_exp.1 ((h.angles_eq hq).1 k)
  choose m₀ hm₀ using hturn t₀ (mem_insert _ _)
  choose m₁ hm₁ using hturn t₁ (mem_insert_of_mem _ rfl)
  have hm : ∀ k, m₁ k = m₀ k := by
    intro k
    obtain ⟨θ, hθ⟩ := hcount k
    rw [hm₀, hm₁] at hθ
    have := crossCount_add θ (a k t₀ + m₀ k * (2 * π)) (a k t₀) (a k t₁ + m₁ k * (2 * π))
    have := crossCount_add θ (a k t₀) (a k t₁) (a k t₁ + m₁ k * (2 * π))
    have := DomainDetermines.crossCount_add_int_mul θ (a k t₁) (m₁ k)
    have := DomainDetermines.crossCount_add_int_mul θ (a k t₀) (m₀ k)
    have := crossCount_swap θ (a k t₀) (a k t₀ + m₀ k * (2 * π))
    omega
  -- the angles
  choose H hH using fun k => Circle.exists_lift (W.comp ⟨γ k, h.familyOld.continuous k⟩)
  let H' : Fin (d + 1) → C(ℝ, ℝ) := Fin.snoc H 0
  have hH' : ∀ k θ, Circle.exp (H' k θ) = W' (Γ k (Circle.exp θ)) := by
    intro k θ
    refine k.lastCases ?_ fun k => ?_
    · simp [H', h.new, hWnew _ (h.mem_source_new _)]
    · simp [H', h.old, hWold _ (h.mem_source k _), hH k θ]
  rw [Bubble.turn_eq_sum ht ha' hH' hΘ' h₀ h₁, Bubble.turn_eq_sum ht ha hH hΘ h₀ h₁,
    Fin.sum_univ_castSucc]
  simp only [H', Fin.snoc_castSucc, Fin.snoc_last, ContinuousMap.zero_apply, sub_self, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hm₀, hm₁, hm k, Circle.lift_add_int_mul (H k).continuous (hH k),
    Circle.lift_add_int_mul (H k).continuous (hH k)]
  ring

end IsSumFamily

/-- **The turns along the edges of polygons.**  Let a polygon with edges on the tori of sum families
lie over one with edges on the old tori at its vertices, and let their windings differ by a constant
at the points of the old piece.  A map to the circle that is one on the piece of the torus turns
equally along both between the ends of each edge. -/
theorem polygon_turn_eq {c : BoundaryCoordinates X 1} {W : C(X, Circle)}
    {W' : C(ModelSurface c, Circle)} (hWold : ∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p)
    (hWnew : ∀ t ∈ (newMap c).source, W' (newMap c t) = 1) {m : ℕ} (hm : 2 ≤ m) {t : ℕ → ℝ}
    (hmono : ∀ e < m, t e ≤ t (e + 1)) (hend : t m = t 0 + 2 * π) {γ : ℕ → Fin d → Circle → X}
    {δ : ℕ → Circle → AngleTorus} {Γ : ℕ → Fin (d + 1) → Circle → ModelSurface c}
    (h : ∀ e < m, IsSumFamily c (γ e) (δ e) (Γ e))
    (hcross : ∀ e < m, ∀ e' < m, e ≠ e' → Crosses (γ e) (γ e'))
    {x : ℕ → SymmetricProductSpace X d} {x' : ℕ → SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hx : ∀ e ≤ m, ∃ q, x' e = gluePoint (oldMap c) (x e, q))
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (d + 1))}
    (hu' : Polygon.IsPolygonMap SymmetricProductSpace.mk m t Γ x' u')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
    (hu : Polygon.IsPolygonMap SymmetricProductSpace.mk m t γ x u) {g : ModelSurface c → ℤ}
    (hg : ∀ q, (∀ e < m, ∀ k, q ∉ range (Γ e k)) → HasWindingAt q u' (g q)) {f : X → ℤ}
    (hf : ∀ q, (∀ e < m, ∀ k, q ∉ range (γ e k)) → HasWindingAt q u (f q)) {l : ℤ}
    (hold : ∀ p ∈ (oldMap c).source, (∀ e < m, ∀ k, p ∉ range (γ e k)) → g (oldMap c p) = f p + l)
    {Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z))
    (hΘ' : ∀ z, Circle.exp (Θ' z) = ClassExistence.productMap W' (u' z)) {e : ℕ} (he : e < m)
    {z₀ z₁ : closedBall (0 : ℂ) 1} (h₀ : (z₀ : ℂ) = Complex.exp (t e * Complex.I))
    (h₁ : (z₁ : ℂ) = Complex.exp (t (e + 1) * Complex.I)) : Θ' z₁ - Θ' z₀ = Θ z₁ - Θ z₀ := by
  have : Nonempty X := ⟨c.point 0⟩
  have : Nonempty (ModelSurface c) := ⟨newMap c (AngleTorus.mk 1 1)⟩
  choose! a' ha' using fun e he => exists_isBoundaryLift (h e he).family (hu'.2 e he)
  choose! a ha using fun e he => exists_isBoundaryLift (h e he).familyOld (hu.2 e he)
  refine (h e he).turn_eq hWold hWnew (hmono e he) (ha' e he) (ha e he) ?_ (fun k => ?_) hΘ hΘ'
    h₀ h₁
  · rintro s (rfl | rfl)
    · rw [hu'.1 e he.le, hu.1 e he.le]
      exact hx e he.le
    · rw [hu'.1 (e + 1) he, hu.1 (e + 1) he]
      exact hx (e + 1) he
  -- an angle of the circle off the other families
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ e' < m, e' ≠ e → ∀ j, γ e k (Circle.exp θ) ∉ range (γ e' j) := by
    have hF := (finite_iUnion fun i : {e' : Fin m // e'.1 ≠ e} => finite_iUnion fun j : Fin d =>
      finite_crossings (h e he).familyOld (h i.1 i.1.2).familyOld
        (hcross e he i.1 i.1.2 i.2.symm) k j).image Prod.fst
    have hinf : (Circle.exp '' Ioo (0 : ℝ) 1).Infinite :=
      (Ioo_infinite zero_lt_one).image
        ((Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])).mono Ioo_subset_Icc_self)
    obtain ⟨_, ⟨θ, -, rfl⟩, hθ⟩ := hinf.exists_notMem_finite hF
    refine ⟨θ, fun e' he' hne j ⟨s, hs⟩ => hθ ⟨(_, s), ?_, rfl⟩⟩
    exact mem_iUnion.2 ⟨⟨⟨e', he'⟩, hne⟩, mem_iUnion.2 ⟨j, hs.symm⟩⟩
  refine ⟨θ, ?_⟩
  have hθ' : ∀ e' < m, e' ≠ e → ∀ j, Γ e k.castSucc (Circle.exp θ) ∉ range (Γ e' j) := by
    rintro e' he' hne j ⟨s, hs⟩
    rw [(h e he).old] at hs
    revert hs
    refine j.lastCases (fun hs => ?_) fun j hs => ?_
    · rw [(h e' he').new] at hs
      exact oldMap_notMem_newMap_image c ((h e he).mem_source k (Circle.exp θ))
        (T := range (δ e')) (Set.disjoint_right.2 (forall_mem_range.2 (h e' he').notMemNew))
        (h e he).target ⟨_, mem_range_self _, hs⟩
    · rw [(h e' he').old] at hs
      exact hθ e' he' hne j ⟨s, (oldMap c).injOn ((h e' he').mem_source j s)
        ((h e he).mem_source k _) hs⟩
  have h1 := hasJump_polygon hm hmono hend (fun e he => (h e he).family) ha' hg he k.castSucc θ hθ'
  rw [(h e he).old] at h1
  -- the points beside it
  have hoff : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      sidePoint (γ e k) θ ε ∈ {p | ∀ e < m, ∀ k, p ∉ range (γ e k)} ∧
        sidePoint (γ e k) θ (-ε) ∈ {p | ∀ e < m, ∀ k, p ∉ range (γ e k)} := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ e' ∈ (Finset.range m).erase e,
        sidePoint (γ e k) θ ε ∈ offCurves (range ∘ γ e) (range ∘ γ e') ∧
          sidePoint (γ e k) θ (-ε) ∈ offCurves (range ∘ γ e) (range ∘ γ e') := by
      refine (Finset.eventually_all _).2 fun e' he' => ?_
      obtain ⟨hne, he'⟩ := Finset.mem_erase.1 he'
      exact eventually_sidePoint_mem_offCurves (h e he).familyOld
        (h e' (Finset.mem_range.1 he')).familyOld (hθ e' (Finset.mem_range.1 he') hne)
    obtain ⟨e₁, he₁, hne₁⟩ : ∃ e₁ < m, e₁ ≠ e := by
      by_cases h0 : e = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, Ne.symm h0⟩
    filter_upwards [hev] with ε hε
    have key : ∀ p, (∀ e' ∈ (Finset.range m).erase e, p ∈ offCurves (range ∘ γ e) (range ∘ γ e')) →
        ∀ e < m, ∀ k, p ∉ range (γ e k) := by
      intro p hp e' he' j
      by_cases hee : e' = e
      · rw [hee]
        exact (notMem_of_mem_offCurves
          (hp e₁ (Finset.mem_erase.2 ⟨hne₁, Finset.mem_range.2 he₁⟩))).1 j
      · exact (notMem_of_mem_offCurves
          (hp e' (Finset.mem_erase.2 ⟨hee, Finset.mem_range.2 he'⟩))).2 j
    exact ⟨key _ fun e' he' => (hε e' he').1, key _ fun e' he' => (hε e' he').2⟩
  exact (hasJump_of_oldMap ((h e he).mem_source k) hoff hold h1).unique
    (hasJump_polygon hm hmono hend (fun e he => (h e he).familyOld) ha hf he k θ hθ)

section Model

variable {n : ℕ} {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- The families of the model. -/
theorem isSumFamily_curve (i : Fin n) :
    IsSumFamily c (D.curve i) (δ i) ((modelMultiDiagram D c hc hdis hδ).curve i) where
  target := hc
  old k := Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ i)
    (fun m => oldMap c ∘ D.curve i m) k
  new := Fin.snoc_last (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ i)
    fun m => oldMap c ∘ D.curve i m
  family := (modelMultiDiagram D c hc hdis hδ).isCurveFamily_curve i
  familyOld := D.isCurveFamily_curve i
  notMem := (curve_notMem_coord_source hdis).1 i
  notMemNew := hδ.notMem i

end Model

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) {W : C(D.Surface, Circle)}
  {W' : C(ModelSurface c, Circle)} (hWold : ∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p)
  (hWnew : ∀ t ∈ (newMap c).source, W' (newMap c t) = 1)

include hWold hWnew

/-- **Turns of triangles.**  A triangle of the model and a triangle of the diagram at the same old
corners, whose multiplicities differ by a constant on the old piece, turn alike between the
vertices for a map that is one on the coordinate disc and its continuation. -/
theorem triangle_turn_eq_of_model
    {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2} {e e₁ e₂ : AngleTorus}
    {x' : (modelMultiDiagram D c hc hdis hδ).Generator 0 1}
    {y' : (modelMultiDiagram D c hc hdis hδ).Generator 1 2}
    {v' : (modelMultiDiagram D c hc hdis hδ).Generator 0 2}
    (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c e₁))
    (hv : v'.1 = gluePoint (oldMap c) (v.1, newMap c e₂))
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu' : IsWhitneyTriangle (torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve 0))
      (torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve 1))
      (torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve 2)) x'.1 y'.1 v'.1 u')
    {g : ModelSurface c → ℤ}
    (hg : HS.IsTriangleMultiplicities ((modelMultiDiagram D c hc hdis hδ).curve 0)
      ((modelMultiDiagram D c hc hdis hδ).curve 1) ((modelMultiDiagram D c hc hdis hδ).curve 2)
      (Quot.mk _ ⟨u', hu'⟩ : (modelMultiDiagram D c hc hdis hδ).TriClass x' y' v') g)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u) {f : D.Surface → ℤ}
    (hf : HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2)
      (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) f) {m : ℤ}
    (hold : ∀ p ∈ (oldMap c).source, p ∉ circleUnion D → g (oldMap c p) = f p + m)
    {Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z))
    (hΘ' : ∀ z, Circle.exp (Θ' z) = ClassExistence.productMap W' (u' z))
    {z z' : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ))
    (hz' : (z' : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ)) :
    Θ' z' - Θ' z = Θ z' - Θ z := by
  have hne : ∀ e < 3, ∀ e' < 3, e ≠ e' →
      Polygon.triangleFamilies (0 : Fin 3) 1 2 e ≠ Polygon.triangleFamilies (0 : Fin 3) 1 2 e' := by
    intro e he e' he' h
    interval_cases e <;> interval_cases e' <;> first | exact absurd rfl h | decide
  have hfam : ∀ e, Polygon.triangleFamilies (D.curve 0) (D.curve 1) (D.curve 2) e =
      D.curve (Polygon.triangleFamilies 0 1 2 e) := fun e => by
    rcases e with _ | _ | _ | e <;> rfl
  have key : ∀ {e : ℕ} (_ : e < 3) {z₀ z₁ : closedBall (0 : ℂ) 1},
      (z₀ : ℂ) = Complex.exp (Polygon.triangleTimes e * Complex.I) →
      (z₁ : ℂ) = Complex.exp (Polygon.triangleTimes (e + 1) * Complex.I) →
        Θ' z₁ - Θ' z₀ = Θ z₁ - Θ z₀ := fun {e} he {z₀ z₁} h₀ h₁ =>
    polygon_turn_eq hWold hWnew (m := 3) (by norm_num) Polygon.triangleTimes_le
      Polygon.triangleTimes_three (δ := fun e => δ (Polygon.triangleFamilies 0 1 2 e))
      (fun e he => match e, he with
        | 0, _ => isSumFamily_curve hc hdis hδ 0
        | 1, _ => isSumFamily_curve hc hdis hδ 2
        | 2, _ => isSumFamily_curve hc hdis hδ 1)
      (fun e he e' he' h => by
        rw [hfam, hfam]
        exact (D.pair _ _ (hne e he e' he' h)).crosses)
      (fun e he => match e, he with
        | 0, _ => ⟨_, hx⟩
        | 1, _ => ⟨_, hv⟩
        | 2, _ => ⟨_, hy⟩
        | 3, _ => ⟨_, hx⟩)
      (Polygon.isPolygonMap_of_isWhitneyTriangle hu') (Polygon.isPolygonMap_of_isWhitneyTriangle hu)
      (fun q hq => hg.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
      (fun q hq => hf.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
      (fun p hp h => hold p hp fun hm => by
        obtain ⟨i, k, hk⟩ := (mem_iUnion.1 hm).imp fun i => mem_iUnion.1
        match i with
        | 0 => exact h 0 (by omega) k hk
        | 1 => exact h 2 (by omega) k hk
        | 2 => exact h 1 (by omega) k hk)
      hΘ hΘ' he h₀ h₁
  -- the three vertices in turn
  have h0 : Complex.exp (Polygon.triangleTimes 0 * Complex.I) = -Complex.I :=
    ModelDisk.exp_neg_pi_div_two_mul_I
  have h1 : Complex.exp (Polygon.triangleTimes (0 + 1) * Complex.I) = Complex.I :=
    ModelDisk.exp_pi_div_two_mul_I'
  have h2 : Complex.exp (Polygon.triangleTimes (1 + 1) * Complex.I) = -1 := Complex.exp_pi_mul_I
  let za : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let zb : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  let zc : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have k1 := key (e := 0) (by omega) (z₀ := za) (z₁ := zb) h0.symm h1.symm
  have k2 := key (e := 1) (by omega) (z₀ := zb) (z₁ := zc) h1.symm h2.symm
  have hall : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
      Θ' z - Θ z = Θ' za - Θ za := by
    rintro z (hz | hz | hz)
    · rw [show z = za from Subtype.ext hz]
    · rw [show z = zc from Subtype.ext hz]
      linarith
    · rw [show z = zb from Subtype.ext hz]
      linarith
  linarith [hall z hz, hall z' hz']

/-- **Turns of discs.**  The same for the discs of a pair of families. -/
theorem disc_turn_eq_of_model {i j : Fin 3} (hij : i < j) {x y : D.Generator i j}
    {e e' : AngleTorus} {x' y' : (modelMultiDiagram D c hc hdis hδ).Generator i j}
    (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c e'))
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu' : IsWhitneyDisk (torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve j)) x'.1 y'.1 u')
    {g : ModelSurface c → ℤ}
    (hg : IsDomain (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis hδ).curve j)
      (Quot.mk _ ⟨u', hu'⟩ : (modelMultiDiagram D c hc hdis hδ).DiscClass x' y') g)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 u)
    {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve j)
      (Quot.mk _ ⟨u, hu⟩ : D.DiscClass x y) f) {m : ℤ}
    (hold : ∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
      g (oldMap c p) = f p + m) {Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z))
    (hΘ' : ∀ z, Circle.exp (Θ' z) = ClassExistence.productMap W' (u' z)) :
    Θ' StripPath.topPoint - Θ' StripPath.bottomPoint =
      Θ StripPath.topPoint - Θ StripPath.bottomPoint := by
  refine polygon_turn_eq hWold hWnew (m := 2) le_rfl Polygon.bigonTimes_le
    Polygon.bigonTimes_two (δ := Polygon.bigonFamilies (δ i) (δ j))
    (γ := Polygon.bigonFamilies (D.curve i) (D.curve j))
    (Γ := Polygon.bigonFamilies ((modelMultiDiagram D c hc hdis hδ).curve i)
      ((modelMultiDiagram D c hc hdis hδ).curve j))
    (fun e he => match e, he with
      | 0, _ => isSumFamily_curve hc hdis hδ i
      | 1, _ => isSumFamily_curve hc hdis hδ j)
    (fun e he e' he' h => match e, he, e', he' with
      | 0, _, 0, _ => absurd rfl h
      | 1, _, 1, _ => absurd rfl h
      | 0, _, 1, _ => (D.pair i j hij.ne).crosses
      | 1, _, 0, _ => (D.pair j i hij.ne').crosses)
    (fun e he => match e, he with
      | 0, _ => ⟨_, hx⟩
      | 1, _ => ⟨_, hy⟩
      | 2, _ => ⟨_, hx⟩)
    (Polygon.isPolygonMap_of_isWhitneyDisk hu') (Polygon.isPolygonMap_of_isWhitneyDisk hu)
    (fun q hq => hasWindingAt_of_isDomain hu' hg (hq 0 (by omega)) (hq 1 (by omega)))
    (fun q hq => hasWindingAt_of_isDomain hu hf (hq 0 (by omega)) (hq 1 (by omega)))
    (fun p hp h => hold p hp ?_) hΘ hΘ' (e := 0) (by omega)
    ModelDisk.exp_neg_pi_div_two_mul_I.symm ModelDisk.exp_pi_div_two_mul_I'.symm
  rintro (hm | hm) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  exacts [h 0 (by omega) k hk, h 1 (by omega) k hk]

end FurtherProofs.NeckTriangles

end
