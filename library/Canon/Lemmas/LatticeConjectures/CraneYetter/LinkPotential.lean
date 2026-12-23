/-
One-cocycles of the link of a vertex of a triangulated three-manifold.
-/
import Canon.Lemmas.EulerStructure.Locus.NullLoop
import Canon.Lemmas.Topology.ConstantCocycle
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Potentials on the links of the vertices

In a triangulation of a three-manifold a vertex has a neighbourhood that, without the vertex, is
the space of the nonzero vectors of `ℝ³`, so is simply connected. Hence a one-cocycle of the link
of the vertex, with values in any abelian group, is a difference of values at the vertices of the
link.

## Main results

* `LatticeConjectures.exists_vertexLink_potential`: cocycles of the link are coboundaries.
-/

open Set Filter Topology AbstractSimplicialComplex

namespace LatticeConjectures

/-- The point at `ε` from the vertex `v` towards the point of the edge on `a` and `b` at `t`. -/
noncomputable def linkPoint {ι : Type*} [DecidableEq ι] (v a b : ι) (ε t : ℝ) : ι → ℝ :=
  (1 - ε) • (Pi.single v 1 : ι → ℝ) +
    ε • ((1 - t) • (Pi.single a 1 : ι → ℝ) + t • (Pi.single b 1 : ι → ℝ))

/-- The points near a vertex lie in the closed faces at it. -/
theorem linkPoint_mem_closedFace {ι : Type*} [Fintype ι] [DecidableEq ι] {v a b : ι}
    {s : Finset ι} (hv : v ∈ s) (ha : a ∈ s) (hb : b ∈ s) {ε t : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : linkPoint v a b ε t ∈ closedFace s :=
  convex_closedFace s (single_mem_closedFace hv)
    (convex_closedFace s (single_mem_closedFace ha) (single_mem_closedFace hb)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _))
    (sub_nonneg.2 hε.2) hε.1 (sub_add_cancel _ _)

/-- The points at distance `ε` from a vertex lie in the ball of radius `ε` around it. -/
theorem dist_linkPoint_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v a b : ι) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (linkPoint v a b ε t) (Pi.single v 1 : ι → ℝ) ≤ ε := by
  refine (dist_pi_le_iff hε).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  simp only [linkPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  constructor <;> split_ifs <;> nlinarith [ht.1, ht.2, mul_nonneg hε ht.1]

/-- The coordinates of an end are positive away from the other end. -/
theorem linkPoint_pos {ι : Type*} [DecidableEq ι] {v a b : ι} (ha : a ≠ v) (hb : b ≠ v)
    (hab : a ≠ b) {ε t : ℝ} (hε : 0 < ε) :
    (t < 1 → 0 < linkPoint v a b ε t a) ∧ (0 < t → 0 < linkPoint v a b ε t b) := by
  constructor <;> intro h <;>
    simp [linkPoint, ha, hb, hab, hab.symm] <;> nlinarith

variable {Y : Type*} [TopologicalSpace Y]

/-- A point of the realisation other than a vertex lies in the open star of another vertex. -/
theorem exists_ne_mem_openStarB (τ : TriangulationB Y) {v : Fin τ.numVertices}
    {p : τ.complex.stdRealization} (hp : p ≠ τ.complex.vertex v) :
    ∃ i : {i // i ≠ v}, p ∈ τ.complex.openStarB i.1 := by
  by_contra! h
  have h0 : ∀ i, i ≠ v → (p : Fin τ.numVertices → ℝ) i = 0 := fun i hi =>
    le_antisymm (not_lt.1 (h ⟨i, hi⟩)) ((τ.complex.realization_subset_stdSimplex p.2).1 i)
  have hsum := (τ.complex.realization_subset_stdSimplex p.2).2
  rw [Finset.sum_eq_single v (fun i _ hi => h0 i hi) (by simp)] at hsum
  refine hp (Subtype.ext (funext fun i => ?_))
  rw [τ.complex.vertex_apply]
  rcases eq_or_ne i v with rfl | hi
  · simpa using hsum
  · simpa [hi] using h0 i hi

/-- Every vertex has a neighbourhood in its open star with a map to it from the space of vectors
that is continuous, with a continuous inverse on the neighbourhood, and sends zero to the
vertex. -/
theorem exists_vertexChart [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (τ : TriangulationB Y)
    (v : Fin τ.numVertices) :
    ∃ χ : OpenPartialHomeomorph τ.complex.stdRealization (EuclideanSpace ℝ (Fin 3)),
      τ.complex.vertex v ∈ χ.source ∧ χ.source ⊆ τ.complex.openStarB v ∧ χ.target = univ ∧
        χ (τ.complex.vertex v) = 0 := by
  set φ := ((τ.toHomeomorph.toOpenPartialHomeomorph.trans
    (chartAt (EuclideanSpace ℝ (Fin 3)) (τ.toHomeomorph (τ.complex.vertex v)))).restrOpen
      (τ.complex.openStarB v) (τ.complex.isOpen_openStar v)) with hφ
  have hv : τ.complex.vertex v ∈ φ.source := by
    simp [hφ, τ.complex.vertex_mem_openStar_iff]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hv)
  set ψ := OpenPartialHomeomorph.univBall (φ (τ.complex.vertex v)) r with hψ
  have hψt : ψ.target = Metric.ball (φ (τ.complex.vertex v)) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  refine ⟨φ.trans ψ.symm, ⟨hv, ?_⟩, fun y hy => hy.1.2, ?_, ?_⟩
  · change φ (τ.complex.vertex v) ∈ ψ.target
    rw [hψt]
    exact Metric.mem_ball_self hr
  · rw [eq_univ_iff_forall]
    intro z
    refine ⟨by simp [hψ], hball ?_⟩
    rw [← hψt]
    exact ψ.map_source (by simp [hψ])
  · change ψ.symm (φ (τ.complex.vertex v)) = 0
    exact (ψ.eq_symm_apply (by simp [hψ]) (hψt ▸ Metric.mem_ball_self hr)).2
      (OpenPartialHomeomorph.univBall_apply_zero _ _) |>.symm

/-- **A one-cocycle of the link of a vertex of a triangulated three-manifold is a coboundary.** -/
theorem exists_vertexLink_potential [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (τ : TriangulationB Y) (v : Fin τ.numVertices) {G : Type*} [AddCommGroup G]
    (c : Fin τ.numVertices → Fin τ.numVertices → G)
    (hc : ∀ s ∈ τ.faces, v ∈ s → ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ v → j ≠ v → k ≠ v →
      c i j + c j k = c i k) :
    ∃ g : Fin τ.numVertices → G, ∀ a b, a ≠ v → b ≠ v → a ≠ b →
      ({v, a, b} : Finset (Fin τ.numVertices)) ∈ τ.faces → g a + c a b = g b := by
  classical
  obtain ⟨χ, hv, hstar, htarget, hv0⟩ := exists_vertexChart τ v
  have := SmoothEulerStructure.Locus.simplyConnectedSpace_ne_zero
  have : LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  let K := τ.complex
  let f : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} → K.stdRealization := fun x => χ.symm x.1
  have hf : Continuous f :=
    χ.continuousOn_symm.comp_continuous continuous_subtype_val fun x => htarget ▸ mem_univ _
  have hfstar : ∀ x, 0 < (f x : Fin τ.numVertices → ℝ) v := fun x =>
    hstar (χ.map_target (htarget ▸ mem_univ _))
  -- the open stars of the other vertices cover the punctured neighbourhood
  have hcover : ∀ x, ∃ i : {i // i ≠ v}, f x ∈ K.openStarB i.1 := fun x =>
    exists_ne_mem_openStarB τ fun h => x.2 ((χ.right_inv (show x.1 ∈ χ.target by
      rw [htarget]; trivial)).symm.trans ((congrArg χ h).trans hv0))
  obtain ⟨H, H1, H2⟩ := exists_locallyConstant_sub_eq_of_cocycle
    (fun i : {i // i ≠ v} => f ⁻¹' K.openStarB i.1)
    (fun i => (K.isOpen_openStar _).preimage hf) hcover (fun i j => c i.1 j.1)
    fun i j k x hx => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (f x).2
      have hm : ∀ l, 0 < (f x : Fin τ.numVertices → ℝ) l → l ∈ s := fun l hl =>
        mem_of_mem_closedFace_of_ne_zero hxs hl.ne'
      exact hc s hs (hm v (hfstar x)) i (hm _ hx.1.1) j (hm _ hx.1.2) k (hm _ hx.2) i.2 j.2 k.2
  -- short segments near the vertex
  obtain ⟨ε, hε, hε1, hnear⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ y : K.stdRealization,
      dist (y : Fin τ.numVertices → ℝ) (K.vertex v : Fin τ.numVertices → ℝ) ≤ ε → y ∈ χ.source := by
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 χ.open_source _ hv
    exact ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun y hy =>
      h ((hy.trans (min_le_left _ _)).trans_lt (by linarith))⟩
  -- the values at the starts of the segments
  let F : Fin τ.numVertices → (Fin τ.numVertices → ℝ) → G := fun a p =>
    if h : a ≠ v ∧ ∃ hp : p ∈ K.stdRealization, χ ⟨p, hp⟩ ≠ 0 then
      H ⟨a, h.1⟩ ⟨χ ⟨p, h.2.choose⟩, h.2.choose_spec⟩ else 0
  refine ⟨fun a => F a (linkPoint v a a ε 0), fun a b ha hb hab he => ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, linkPoint v a b ε t ∈ K.stdRealization := fun t ht =>
    closedFace_subset_realization K he
      (linkPoint_mem_closedFace (by simp) (by simp) (by simp) ⟨hε.le, hε1⟩ ht)
  let γ : Icc (0 : ℝ) 1 → K.stdRealization := fun t => ⟨_, hmem t t.2⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    unfold linkPoint
    fun_prop
  have hγs : ∀ t, γ t ∈ χ.source := fun t => hnear _ ((K.coe_vertex v).symm ▸
    dist_linkPoint_le v a b hε.le t.2)
  have hpos : ∀ t : Icc (0 : ℝ) 1, (t.1 < 1 → 0 < linkPoint v a b ε t a) ∧
      (0 < t.1 → 0 < linkPoint v a b ε t b) := fun t => linkPoint_pos ha hb hab hε
  have hne : ∀ t, χ (γ t) ≠ 0 := fun t h0 => by
    have h : (γ t : Fin τ.numVertices → ℝ) = K.vertex v :=
      congrArg Subtype.val (χ.injOn (hγs t) hv (h0.trans hv0.symm))
    rcases lt_or_eq_of_le t.2.2 with h1 | h1
    · have := (hpos t).1 h1
      rw [show linkPoint v a b ε t = (γ t : Fin τ.numVertices → ℝ) from rfl, h] at this
      simp [K.vertex_apply, ha] at this
    · have := (hpos t).2 (by rw [h1]; exact one_pos)
      rw [show linkPoint v a b ε t = (γ t : Fin τ.numVertices → ℝ) from rfl, h] at this
      simp [K.vertex_apply, hb] at this
  let z : Icc (0 : ℝ) 1 → {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} := fun t => ⟨χ (γ t), hne t⟩
  have hz : Continuous z :=
    (χ.continuousOn.comp_continuous hγ hγs).subtype_mk _
  have hfz : ∀ t, f (z t) = γ t := fun t => χ.left_inv (hγs t)
  have hF : ∀ (w : Fin τ.numVertices) (hw : w ≠ v) (t : Icc (0 : ℝ) 1) (p : Fin τ.numVertices → ℝ),
      p = linkPoint v a b ε t → F w p = H ⟨w, hw⟩ (z t) := by
    rintro w hw t p rfl
    exact dif_pos ⟨hw, hmem t t.2, hne t⟩
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hconst : ∀ (w : Fin τ.numVertices) (hw : w ≠ v) (T : Set (Icc (0 : ℝ) 1)),
      IsPreconnected T → (∀ t ∈ T, 0 < linkPoint v a b ε t w) →
      ∀ s ∈ T, ∀ t ∈ T, H ⟨w, hw⟩ (z s) = H ⟨w, hw⟩ (z t) := by
    intro w hw T hT hwT s hs t ht
    refine hT.constant (f := fun u => H ⟨w, hw⟩ (z u)) (fun u hu => ?_) hs ht
    refine ((continuousAt_const (y := H ⟨w, hw⟩ (z u))).congr ?_).continuousWithinAt
    exact (hz.continuousAt.eventually (H1 ⟨w, hw⟩ (z u) (show f (z u) ∈ K.openStarB w from
      (hfz u).symm ▸ hwT u hu))).mono fun x hx => hx.symm
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let tm : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have ea : linkPoint v a a ε 0 = linkPoint v a b ε t₀ := by simp [linkPoint, t₀]
  have eb : linkPoint v b b ε 0 = linkPoint v a b ε t₁ := by simp [linkPoint, t₁]
  change F a _ + c a b = F b _
  rw [hF a ha t₀ _ ea, hF b hb t₁ _ eb]
  have h₁ := hconst a ha (Iic tm) isPreconnected_Iic
    (fun t ht => (hpos t).1 ((show t.1 ≤ 1 / 2 from ht).trans_lt (by norm_num)))
    t₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) tm (mem_Iic.2 le_rfl)
  have h₂ := hconst b hb (Ici tm) isPreconnected_Ici
    (fun t ht => (hpos t).2 (lt_of_lt_of_le (by norm_num) (show (1 / 2 : ℝ) ≤ t.1 from ht)))
    t₁ (show (1 / 2 : ℝ) ≤ 1 by norm_num) tm (mem_Ici.2 le_rfl)
  rw [h₁, h₂]
  exact H2 ⟨a, ha⟩ ⟨b, hb⟩ (z tm)
    ⟨show f (z tm) ∈ K.openStarB a from (hfz tm).symm ▸ (hpos tm).1 (by norm_num [tm]),
      show f (z tm) ∈ K.openStarB b from (hfz tm).symm ▸ (hpos tm).2 (by norm_num [tm])⟩

end LatticeConjectures
