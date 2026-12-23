/-
Barycentric weights on a space and its triangulations.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Barycentric weights and triangulations

The proofs about 3-manifolds describe a triangulated space by the barycentric weights of its
points, `Manifold3.Weights`.  The official notion of a triangulation is a simplicial complex with a
homeomorphism from its polyhedron onto the space, `SpaceTriangulation`.  The two carry the same
information: the barycentric coordinates of a locally finite triangulation are weights, in exactly
one way, and all weights are the barycentric coordinates of a locally finite triangulation.

## Main definitions

* `Published2.Links.BarycentricWeights.IsCoordinates`: the weights are the barycentric coordinates
  of a complex mapped onto the space.

## Main results

* `Published2.Links.BarycentricWeights.existsUnique_weights`: a locally finite triangulation has
  exactly one system of weights.
* `Published2.Links.BarycentricWeights.exists_spaceTriangulation`: each system of weights comes
  from a locally finite triangulation.
-/

noncomputable section

open Set Filter Topology Manifold3
open Geometry (SimplicialComplex)
open scoped ENNReal

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The weights `W` on the space `M` are the **barycentric coordinates** of the complex `K`, mapped
onto `M` by `f`: the simplices of `K` are those of `W`, the vertex `v` of the weights being the
vertex `e v` of the complex, and each point of `K` is the combination of the vertices with the
weights of its image. -/
structure IsCoordinates (W : Weights M V) (K : SimplicialComplex ℝ E) (e : V → E)
    (f : K.space → M) : Prop where
  /-- The complex is mapped onto the space. -/
  surjective : Function.Surjective f
  /-- The simplices are the same. -/
  mem_faces_iff : ∀ t : Finset E, t ∈ K.faces ↔ ∃ s ∈ W.faces, (t : Set E) = e '' s
  /-- The weights are the barycentric coordinates. -/
  sum_eq : ∀ x, ∑ v ∈ W.carrier (f x), W.weight v (f x) • e v = (x : E)

namespace IsCoordinates

variable {W : Weights M V} {K : SimplicialComplex ℝ E} {e : V → E} {f : K.space → M}

/-- The complex is mapped injectively. -/
theorem injective (h : IsCoordinates W K e f) : Function.Injective f := fun x y hxy =>
  Subtype.ext (by rw [← h.sum_eq x, ← h.sum_eq y, hxy])

/-- A combination of the vertices of a simplex is the point with these weights. -/
theorem exists_eq (h : IsCoordinates W K e f) {s : Finset V} (hs : s ∈ W.faces) {w : V → ℝ}
    (hw : ∀ v ∈ s, 0 ≤ w v) (hw₁ : ∑ v ∈ s, w v = 1) :
    ∃ x : K.space, (x : E) = ∑ v ∈ s, w v • e v ∧
      ∀ v, W.weight v (f x) = (↑s : Set V).indicator w v := by
  obtain ⟨p, hp⟩ := W.exists_point s hs w hw hw₁
  obtain ⟨x, rfl⟩ := h.surjective p
  refine ⟨x, ?_, hp⟩
  rw [← h.sum_eq x]
  have hsub : W.carrier (f x) ⊆ s := fun v hv => by
    by_contra hvs
    have h0 := W.mem_carrier.1 hv
    rw [hp, indicator_of_notMem (by simpa using hvs)] at h0
    exact lt_irrefl _ h0
  rw [Finset.sum_subset hsub fun v _ hv => by rw [Weights.weight_eq_zero hv, zero_smul]]
  exact Finset.sum_congr rfl fun v hv => by rw [hp, indicator_of_mem (by simpa using hv)]

end IsCoordinates

section Complex

variable {K : SimplicialComplex ℝ E}

/-- The coefficients of a combination of affinely independent points are determined. -/
theorem eq_of_sum_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {c d : E → ℝ}
    (h₁ : ∑ v ∈ s, c v = ∑ v ∈ s, d v) (h : ∑ v ∈ s, c v • v = ∑ v ∈ s, d v • v) :
    ∀ v ∈ s, c v = d v := by
  intro v hv
  have h' := affineIndependent_iff.1 hs Finset.univ (fun u => c u - d u)
    (by rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s c, Finset.sum_coe_sort s d, h₁, sub_self])
    (by
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s fun u => c u • u,
        Finset.sum_coe_sort s fun u => d u • u, h, sub_self]) ⟨v, hv⟩ (Finset.mem_univ _)
  exact sub_eq_zero.1 h'

/-- A point of a complex is a positive combination of the vertices of a simplex. -/
theorem exists_face_sum_eq {x : E} (hx : x ∈ K.space) : ∃ s ∈ K.faces, ∃ c : E → ℝ,
    (∀ v, 0 ≤ c v) ∧ (∀ v, v ∈ s ↔ 0 < c v) ∧ ∑ v ∈ s, c v = 1 ∧ ∑ v ∈ s, c v • v = x := by
  classical
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨c, hc, hc₁, rfl⟩ := Finset.mem_convexHull'.1 hxt
  set s := t.filter (0 < c ·)
  have hs : ∀ v ∈ t, v ∉ s → c v = 0 := fun v hv hvs =>
    le_antisymm (not_lt.1 fun h => hvs (Finset.mem_filter.2 ⟨hv, h⟩)) (hc v hv)
  have h1 : ∑ v ∈ s, c v = 1 := (Finset.sum_subset (Finset.filter_subset _ _) hs).trans hc₁
  refine ⟨s, K.down_closed ht (Finset.filter_subset _ _)
    (Finset.nonempty_of_sum_ne_zero (h1 ▸ one_ne_zero)), (↑s : Set E).indicator c, fun v => ?_,
    fun v => ?_, ?_, ?_⟩
  · exact indicator_nonneg (fun v hv => (Finset.mem_filter.1 hv).2.le) v
  · by_cases hv : v ∈ s
    · rw [indicator_of_mem (Finset.mem_coe.2 hv)]
      exact iff_of_true hv (Finset.mem_filter.1 hv).2
    · rw [indicator_of_notMem (by simpa using hv)]
      exact iff_of_false hv (lt_irrefl 0)
  · rw [← h1]
    exact Finset.sum_congr rfl fun v hv => indicator_of_mem (Finset.mem_coe.2 hv) c
  · rw [← Finset.sum_subset (Finset.filter_subset (0 < c ·) t) fun v hv hvs => by
      rw [hs v hv hvs, zero_smul]]
    exact Finset.sum_congr rfl fun v hv => by rw [indicator_of_mem (Finset.mem_coe.2 hv) c]

/-- The simplex of a positive combination lies in each simplex that contains the point, and its
coefficients are the coefficients there. -/
theorem subset_of_sum_eq {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {c d : E → ℝ}
    (hc : ∀ v ∈ s, 0 < c v) (hc₁ : ∑ v ∈ s, c v = 1) (hd : ∀ v ∈ t, 0 ≤ d v)
    (hd₁ : ∑ v ∈ t, d v = 1) (h : ∑ v ∈ s, c v • v = ∑ v ∈ t, d v • v) :
    s ⊆ t ∧ ∀ v ∈ t, d v = (↑s : Set E).indicator c v := by
  classical
  have hx : ∑ v ∈ s, c v • v ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht
      ⟨Finset.mem_convexHull'.2 ⟨c, fun v hv => (hc v hv).le, hc₁, rfl⟩,
        Finset.mem_convexHull'.2 ⟨d, hd, hd₁, h.symm⟩⟩
  obtain ⟨b, -, hb₁, hb⟩ := Finset.mem_convexHull'.1 hx
  have hst : s ⊆ t := fun v hv => by
    by_contra hvt
    have h0 := eq_of_sum_eq (K.indep hs) (c := c) (d := ((s ∩ t : Finset E) : Set E).indicator b)
      (by rw [hc₁, ← hb₁, Finset.sum_indicator_subset _ Finset.inter_subset_left])
      (by
        rw [← hb, ← Finset.sum_subset (Finset.inter_subset_left : s ∩ t ⊆ s) fun u _ hu => by
          rw [indicator_of_notMem (by simpa using hu), zero_smul]]
        exact Finset.sum_congr rfl fun u hu => by
          rw [indicator_of_mem (Finset.mem_coe.2 hu)]) v hv
    rw [indicator_of_notMem (by simp [hvt])] at h0
    exact (hc v hv).ne' h0
  refine ⟨hst, eq_of_sum_eq (K.indep ht) ?_ ?_⟩
  · rw [hd₁, ← hc₁, Finset.sum_indicator_subset _ hst]
  · rw [← h, ← Finset.sum_subset hst fun u _ hu => by
      rw [indicator_of_notMem (by simpa using hu), zero_smul]]
    exact Finset.sum_congr rfl fun u hu => by rw [indicator_of_mem (Finset.mem_coe.2 hu)]

end Complex

/-- Weights with the same simplices and the same values are equal. -/
theorem weights_ext {W W' : Weights M V} (hf : W.faces = W'.faces) (hw : W.weight = W'.weight) :
    W = W' := by
  have hc : W.carrier = W'.carrier := funext fun p => Finset.ext fun v => by
    rw [W.mem_carrier, W'.mem_carrier, hw]
  cases W
  cases W'
  simp only at hf hw hc
  subst hf hw hc
  rfl

section Coordinates

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {K : SimplicialComplex ℝ E} {f : K.space → M}

/-- A function on a simplex that is continuous in the barycentric coordinates is continuous. -/
theorem continuous_of_stdSimplex {X : Type*} [TopologicalSpace X] {s : Finset E}
    {φ : convexHull ℝ (s : Set E) → X}
    (h : ∀ g : stdSimplex ℝ s → convexHull ℝ (s : Set E),
      (∀ w, (g w : E) = ∑ v, w.1 v • (v : E)) → Continuous (φ ∘ g)) : Continuous φ := by
  let g : stdSimplex ℝ s → convexHull ℝ (s : Set E) := fun w => ⟨∑ v, w.1 v • (v : E),
    (convex_convexHull ℝ _).sum_mem (fun v _ => w.2.1 v) w.2.2 fun v _ => subset_convexHull ℝ _ v.2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun v _ => ?_) _
    exact ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hsurj : Function.Surjective g := by
    classical
    rintro ⟨x, hx⟩
    obtain ⟨c, hc, hc₁, rfl⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨⟨fun v => c v, fun v => hc v v.2, ?_⟩, Subtype.ext ?_⟩
    · rw [Finset.sum_coe_sort s c, hc₁]
    · exact Finset.sum_coe_sort s fun v => c v • v
  exact (hg.isClosedMap.isQuotientMap hg hsurj).continuous_iff.2 (h g fun _ => rfl)

/-- **A locally finite triangulation has exactly one system of barycentric weights.**  Here the
complex `K` of a topological vector space is mapped bijectively onto `M`, continuously on each
simplex, and a function on `M` is continuous when it is so on each simplex. -/
theorem existsUnique_weights (hK : ∀ v, {s ∈ K.faces | v ∈ s}.Finite)
    (hf : Function.Bijective f)
    (hcont : ∀ (s : Finset E) (hs : s ∈ K.faces), Continuous fun x : convexHull ℝ (s : Set E) =>
      f ⟨x, K.convexHull_subset_space hs x.2⟩)
    (hcoh : ∀ φ : M → ℝ, (∀ (s : Finset E) (hs : s ∈ K.faces),
      Continuous fun x : convexHull ℝ (s : Set E) =>
        φ (f ⟨x, K.convexHull_subset_space hs x.2⟩)) → Continuous φ) :
    ∃! W : Weights M E, IsCoordinates W K id f := by
  classical
  set g := (Equiv.ofBijective f hf).symm with hg
  have hgf : ∀ x, g (f x) = x := (Equiv.ofBijective f hf).symm_apply_apply
  have hfg : ∀ p, f (g p) = p := (Equiv.ofBijective f hf).apply_symm_apply
  choose car hcar c hc₀ hc hc₁ hcx using fun x : K.space => exists_face_sum_eq x.2
  -- the coefficients of a point of a simplex
  have hcs : ∀ {s : Finset E}, s ∈ K.faces → ∀ {d : E → ℝ}, (∀ v ∈ s, 0 ≤ d v) →
      ∑ v ∈ s, d v = 1 → ∀ x : K.space, ∑ v ∈ s, d v • v = (x : E) →
      car x ⊆ s ∧ ∀ v, c x v = (↑s : Set E).indicator d v := by
    intro s hs d hd hd₁ x hx
    obtain ⟨h1, h2⟩ := subset_of_sum_eq (hcar x) hs (fun v hv => (hc x v).1 hv) (hc₁ x) hd hd₁
      ((hcx x).trans hx.symm)
    have hzero : ∀ v, v ∉ car x → c x v = 0 := fun v hv =>
      le_antisymm (not_lt.1 fun h => hv ((hc x v).2 h)) (hc₀ x v)
    refine ⟨h1, fun v => ?_⟩
    by_cases hv : v ∈ s
    · rw [indicator_of_mem (Finset.mem_coe.2 hv), h2 v hv]
      by_cases hv' : v ∈ car x
      · rw [indicator_of_mem (Finset.mem_coe.2 hv')]
      · rw [indicator_of_notMem (by simpa using hv'), hzero v hv']
    · rw [indicator_of_notMem (by simpa using hv), hzero v fun h => hv (h1 h)]
  let W : Weights M E :=
    { faces := K.faces
      nonempty := fun s hs => K.nonempty_of_mem_faces hs
      mono := fun s hs t hts ht => K.down_closed hs hts ht
      weight := fun v p => c (g p) v
      continuous_weight := fun v => hcoh _ fun s hs => by
        refine continuous_of_stdSimplex fun γ hγ => ?_
        have hval : ∀ w : stdSimplex ℝ s,
            c (g (f ⟨γ w, K.convexHull_subset_space hs (γ w).2⟩)) v =
              if h : v ∈ s then w.1 ⟨v, h⟩ else 0 := by
          intro w
          rw [hgf, (hcs hs (d := fun v => if h : v ∈ s then w.1 ⟨v, h⟩ else 0) (fun u hu => by
            rw [dif_pos hu]; exact w.2.1 _) (by
              rw [← Finset.sum_coe_sort s, ← w.2.2]
              exact Finset.sum_congr rfl fun u _ => dif_pos u.2) _ (by
              rw [← Finset.sum_coe_sort s, hγ w]
              exact Finset.sum_congr rfl fun u _ => by rw [dif_pos u.2])).2 v]
          by_cases hv : v ∈ s
          · rw [indicator_of_mem (Finset.mem_coe.2 hv)]
          · rw [indicator_of_notMem (by simpa using hv), dif_neg hv]
        refine Continuous.congr ?_ fun w => (hval w).symm
        by_cases hv : v ∈ s
        · simp only [dif_pos hv]
          exact (continuous_apply _).comp continuous_subtype_val
        · simp only [dif_neg hv]
          exact continuous_const
      weight_nonneg := fun v p => hc₀ _ v
      carrier := fun p => car (g p)
      mem_carrier := fun {v p} => hc _ v
      carrier_mem := fun p => hcar _
      sum_carrier := fun p => hc₁ _
      eq_of_weight := fun p q h => by
        have hpq : car (g p) = car (g q) := Finset.ext fun v => by rw [hc, hc, h v]
        rw [← hfg p, ← hfg q]
        refine congrArg f (Subtype.ext ?_)
        rw [← hcx (g p), ← hcx (g q), hpq]
        exact Finset.sum_congr rfl fun v _ => by rw [h v]
      exists_point := fun s hs w hw hw₁ => by
        refine ⟨f ⟨∑ v ∈ s, w v • v, K.convexHull_subset_space hs
          (Finset.mem_convexHull'.2 ⟨w, hw, hw₁, rfl⟩)⟩, fun v => ?_⟩
        rw [hgf]
        exact (hcs hs hw hw₁ _ rfl).2 v
      finite_star := hK
      isCompact_face := fun s hs => by
        have : CompactSpace (convexHull ℝ (s : Set E)) :=
          isCompact_iff_compactSpace.1 (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
        convert isCompact_range (hcont s hs) using 1
        ext p
        constructor
        · intro hp
          refine ⟨⟨g p, convexHull_mono (Finset.coe_subset.2 hp)
            (Finset.mem_convexHull'.2 ⟨c (g p), fun v _ => hc₀ _ v, hc₁ _, hcx _⟩)⟩, hfg p⟩
        · rintro ⟨x, rfl⟩
          obtain ⟨d, hd, hd₁, hdx⟩ := Finset.mem_convexHull'.1 x.2
          rw [mem_ofPred_eq, hgf]
          exact (hcs hs hd hd₁ _ hdx).1 }
  have hW : IsCoordinates W K id f :=
    { surjective := hf.2
      mem_faces_iff := fun t => by simp [W]
      sum_eq := fun x => by
        show ∑ v ∈ car (g (f x)), c (g (f x)) v • v = (x : E)
        rw [hgf, hcx] }
  refine ⟨W, hW, fun W' hW' => ?_⟩
  have hfaces : W'.faces = K.faces := Set.ext fun t => by simp [hW'.mem_faces_iff t]
  refine weights_ext hfaces (funext fun v => funext fun p => ?_)
  obtain ⟨x, rfl⟩ := hf.2 p
  show W'.weight v (f x) = c (g (f x)) v
  rw [hgf, (hcs (hfaces ▸ W'.carrier_mem (f x)) (fun v _ => W'.weight_nonneg v _)
    (W'.sum_carrier _) x (hW'.sum_eq x)).2 v]
  by_cases hv : v ∈ W'.carrier (f x)
  · rw [indicator_of_mem (Finset.mem_coe.2 hv)]
  · rw [indicator_of_notMem (by simpa using hv), Weights.weight_eq_zero hv]

end Coordinates

/-- **The barycentric coordinates of an official triangulation**: a locally finite triangulation of
a space has exactly one system of barycentric weights. -/
theorem existsUnique_weights_spaceTriangulation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : SpaceTriangulation M E) (hT : T.complex.IsStarFinite) :
    ∃! W : Weights M E, IsCoordinates W T.complex id T.homeo := by
  let ι (s : Finset E) (hs : s ∈ T.complex.faces) (x : convexHull ℝ (s : Set E)) :
      T.complex.Polyhedron := ⟨x, T.complex.convexHull_subset_space hs x.2⟩
  have hι : ∀ (s : Finset E) (hs : s ∈ T.complex.faces), Continuous (ι s hs) := fun s hs =>
    continuous_iSup_rng (i := (⟨s, hs⟩ : T.complex.faces)) continuous_coinduced_rng
  refine existsUnique_weights (fun v => ?_) T.homeo.bijective
    (fun s hs => T.homeo.continuous.comp (hι s hs)) fun φ hφ => ?_
  · by_cases hv : v ∈ T.complex.vertices
    · exact hT v hv
    · exact finite_empty.subset fun s hs => hv (T.complex.down_closed hs.1
        (Finset.singleton_subset_iff.2 hs.2) (Finset.singleton_nonempty v))
  · have h : Continuous fun x : T.complex.Polyhedron => φ (T.homeo x) :=
      continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 (hφ s.1 s.2)
    exact (h.comp T.homeo.symm.continuous).congr fun p => by simp

section Realisation

variable (W : Weights M V)

/-- The abstract simplicial complex of barycentric weights. -/
def complex : PreAbstractSimplicialComplex V where
  faces := W.faces
  isRelLowerSet_faces := fun s hs => ⟨W.nonempty s hs, fun t ht hne => W.mono s hs t ht hne⟩

open Classical in
/-- The unit vector of a vertex, in the space of bounded families of reals. -/
def unit (v : V) : lp (fun _ : V => ℝ) ∞ := lp.single ∞ v (1 : ℝ)

/-- The coordinates of a combination of unit vectors are the coefficients. -/
theorem sum_unit_apply (s : Finset V) (c : V → ℝ) (v : V) :
    (∑ u ∈ s, c u • unit u : lp (fun _ : V => ℝ) ∞) v = (↑s : Set V).indicator c v := by
  classical
  have h := map_sum (lp.evalₗ (𝕜 := ℝ) (fun _ : V => ℝ) ∞ v) (fun u => c u • unit u) s
  simp only [lp.evalₗ_apply, map_smul, unit, lp.single_apply, Pi.single_apply] at h
  rw [show (∑ u ∈ s, c u • unit u : lp (fun _ : V => ℝ) ∞) v = _ from h]
  simp [Set.indicator_apply]

/-- The unit vectors are linearly independent. -/
theorem linearIndependent_unit : LinearIndependent ℝ (unit : V → lp (fun _ : V => ℝ) ∞) := by
  refine linearIndependent_iff'.2 fun s c h v hv => ?_
  have h' := sum_unit_apply s c v
  rw [h, indicator_of_mem (Finset.mem_coe.2 hv)] at h'
  exact h'.symm

open Classical in
/-- The geometric complex of barycentric weights, spanned by the unit vectors of the vertices. -/
def geometricComplex : SimplicialComplex ℝ (lp (fun _ : V => ℝ) ∞) :=
  SimplicialComplex.ofAffineIndependent ((complex W).map unit) (by
    refine linearIndependent_unit.affineIndependent.range.mono fun x hx => ?_
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨_, ⟨s, _, rfl⟩, hx⟩ := hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact mem_range_self v)

/-- The simplices of the geometric complex. -/
theorem mem_faces_geometricComplex (t : Finset (lp (fun _ : V => ℝ) ∞)) :
    t ∈ (geometricComplex W).faces ↔ ∃ s ∈ W.faces, (t : Set _) = unit '' (s : Set V) := by
  classical
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.coe_image⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans h.symm)⟩

/-- **All barycentric weights come from an official triangulation**, which is locally finite. -/
theorem exists_spaceTriangulation :
    ∃ T : SpaceTriangulation M (lp (fun _ : V => ℝ) ∞),
      T.complex.IsStarFinite ∧ IsCoordinates W T.complex unit T.homeo := by
  classical
  set K := geometricComplex W
  have hface : ∀ s ∈ W.faces, s.image unit ∈ K.faces := fun s hs =>
    (mem_faces_geometricComplex W _).2 ⟨s, hs, Finset.coe_image⟩
  let Φ (p : M) : lp (fun _ : V => ℝ) ∞ := ∑ v ∈ W.carrier p, W.weight v p • unit v
  have hΦs : ∀ {s : Finset V} {p : M}, p ∈ W.closedFace s →
      Φ p = ∑ v ∈ s, W.weight v p • unit v := fun hp =>
    Finset.sum_subset hp fun v _ hv => by rw [Weights.weight_eq_zero hv, zero_smul]
  have hΦ : ∀ {s : Finset V} {p : M}, p ∈ W.closedFace s →
      Φ p ∈ convexHull ℝ ((s.image unit : Finset _) : Set (lp (fun _ : V => ℝ) ∞)) := by
    intro s p hp
    rw [hΦs hp]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => W.weight_nonneg v p)
      (Weights.sum_eq_one hp) fun v hv => subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hv)
  let g (p : M) : K.Polyhedron :=
    ⟨Φ p, K.convexHull_subset_space (hface _ (W.carrier_mem p))
      (hΦ (show W.carrier p ⊆ W.carrier p from subset_rfl))⟩
  have hcoord : ∀ p v, Φ p v = W.weight v p := fun p v => by
    rw [sum_unit_apply]
    by_cases hv : v ∈ W.carrier p
    · rw [indicator_of_mem (Finset.mem_coe.2 hv)]
    · rw [indicator_of_notMem (by simpa using hv), Weights.weight_eq_zero hv]
  have hinj : Function.Injective Φ := fun p q h => W.eq_of_weight p q fun v => by
    rw [← hcoord p v, ← hcoord q v, h]
  have hsurj : ∀ s ∈ W.faces, ∀ x ∈ convexHull ℝ
      ((s.image unit : Finset _) : Set (lp (fun _ : V => ℝ) ∞)), ∃ p ∈ W.closedFace s, Φ p = x := by
    intro s hs x hx
    obtain ⟨c, hc, hc₁, rfl⟩ := Finset.mem_convexHull'.1 hx
    rw [Finset.sum_image linearIndependent_unit.injective.injOn] at hc₁ ⊢
    obtain ⟨p, hp⟩ := W.exists_point s hs (fun v => c (unit v))
      (fun v hv => hc _ (Finset.mem_image_of_mem _ hv)) hc₁
    have hps : p ∈ W.closedFace s := fun v hv => by
      by_contra hvs
      have h := W.mem_carrier.1 hv
      rw [hp, indicator_of_notMem (by simpa using hvs)] at h
      exact lt_irrefl _ h
    refine ⟨p, hps, ?_⟩
    rw [hΦs hps]
    exact Finset.sum_congr rfl fun v hv => by rw [hp, indicator_of_mem (Finset.mem_coe.2 hv)]
  have hgb : Function.Bijective g := by
    refine ⟨fun p q h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨t, ht, hx⟩ := SimplicialComplex.mem_space_iff.1 x.2
    obtain ⟨s, hs, hts⟩ := (mem_faces_geometricComplex W t).1 ht
    obtain ⟨p, -, hp⟩ := hsurj s hs x.1 (by rwa [Finset.coe_image, ← hts])
    exact ⟨p, Subtype.ext hp⟩
  have hcont : ∀ s, Continuous fun p : W.closedFace s => Φ p := fun s => by
    refine Continuous.congr (f := fun p : W.closedFace s => ∑ v ∈ s, W.weight v p • unit v)
      (continuous_finsetSum _ fun v _ => ?_) fun p => (hΦs p.2).symm
    exact ((W.continuous_weight v).comp continuous_subtype_val).smul continuous_const
  -- the map to the polyhedron is continuous, as the closed simplices are a locally finite cover
  have hg : Continuous g := by
    have hlf : LocallyFinite fun s : W.faces => W.closedFace (s : Finset V) := by
      intro p
      obtain ⟨v, hv⟩ := Weights.carrier_nonempty (W := W) p
      refine ⟨W.openStar {v}, (Weights.isOpen_openStar _).mem_nhds
        (Weights.mem_openStar_singleton.2 (W.mem_carrier.1 hv)), ?_⟩
      refine Set.Finite.of_finite_image (f := Subtype.val) ((W.finite_star v).subset ?_)
        Subtype.val_injective.injOn
      rintro _ ⟨s, ⟨q, hqs, hqv⟩, rfl⟩
      exact ⟨s.2, hqs (hqv (Finset.mem_singleton_self v))⟩
    refine hlf.continuous (eq_univ_of_forall fun p => mem_iUnion.2
      ⟨⟨_, W.carrier_mem p⟩, (subset_rfl : W.carrier p ⊆ W.carrier p)⟩)
      (fun s => Weights.isClosed_closedFace _) fun s => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    let ι (x : convexHull ℝ ((s.1.image unit : Finset _) : Set (lp (fun _ : V => ℝ) ∞))) :
        K.Polyhedron := ⟨x, K.convexHull_subset_space (hface s s.2) x.2⟩
    have hι : Continuous ι :=
      continuous_iSup_rng (i := (⟨_, hface s s.2⟩ : K.faces)) continuous_coinduced_rng
    exact hι.comp ((hcont s).subtype_mk fun p => hΦ p.2)
  let G := Equiv.ofBijective g hgb
  have hG : Continuous G.symm := by
    refine continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 ?_
    obtain ⟨s, hs, hts⟩ := (mem_faces_geometricComplex W t.1).1 t.2
    have hts' : t.1 = s.image unit := Finset.coe_injective (hts.trans Finset.coe_image.symm)
    have : CompactSpace (W.closedFace s) := isCompact_iff_compactSpace.1 (W.isCompact_face s hs)
    let γ (p : W.closedFace s) : convexHull ℝ ((t.1 : Finset _) : Set (lp (fun _ : V => ℝ) ∞)) :=
      ⟨Φ p, hts' ▸ hΦ p.2⟩
    have hγ : Continuous γ := (hcont s).subtype_mk _
    have hγs : Function.Surjective γ := fun x => by
      obtain ⟨p, hp, hpx⟩ := hsurj s hs x (hts' ▸ x.2)
      exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩
    refine (hγ.isClosedMap.isQuotientMap hγ hγs).continuous_iff.2 ?_
    exact continuous_subtype_val.congr fun p => (G.symm_apply_eq.2 (Subtype.ext rfl)).symm
  let T : SpaceTriangulation M (lp (fun _ : V => ℝ) ∞) :=
    { complex := K
      homeo := { toEquiv := G.symm, continuous_toFun := hG, continuous_invFun := hg } }
  refine ⟨T, fun x hx => ?_, ⟨T.homeo.surjective, mem_faces_geometricComplex W, fun x => ?_⟩⟩
  · obtain ⟨s, hs, hxs⟩ := (mem_faces_geometricComplex W {x}).1 hx
    obtain ⟨v, hv, rfl⟩ : x ∈ unit '' (s : Set V) := hxs ▸ by simp
    refine ((W.finite_star v).image fun s => s.image unit).subset ?_
    rintro t ⟨ht, hvt⟩
    obtain ⟨s', hs', hts'⟩ := (mem_faces_geometricComplex W t).1 ht
    obtain ⟨u, hu, huv⟩ : unit v ∈ unit '' (s' : Set V) := hts' ▸ hvt
    obtain rfl := linearIndependent_unit.injective huv
    exact ⟨s', ⟨hs', hu⟩, Finset.coe_injective (Finset.coe_image.trans hts'.symm)⟩
  · exact congrArg Subtype.val (G.apply_symm_apply x)

end Realisation

end Published2.Links.BarycentricWeights
