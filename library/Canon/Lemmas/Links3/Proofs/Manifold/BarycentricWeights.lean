/-
Barycentric weights on a space: the proofs' notion and the official triangulations.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap
import Canon.Topology.ThreeManifold.Moise.Proofs.Realisation
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Barycentric weights and triangulations

`Manifold3.Weights M V` describes a triangulated space by the barycentric coordinates of its points
alone.  Weights on `M` are the barycentric coordinates of a locally finite triangulation of `M`
whose vertices are the unit vectors of the Hilbert space of square summable functions on `V`; and
conversely the barycentric coordinates of a triangulation of a locally compact space are weights.

## Main results

* `weights_agreement`
-/

noncomputable section

open Set Filter Topology Manifold3
open Geometry (SimplicialComplex)

namespace Published3.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

section Realisation

variable (W : Weights M V) {b : V → E}

/-- The complex of the weights, with its vertices at affinely independent points. -/
def complex (hb : AffineIndependent ℝ b) : SimplicialComplex ℝ E := by
  classical
  exact .ofAffineIndependent
    (PreAbstractSimplicialComplex.map ⟨W.faces, fun s hs => ⟨W.nonempty s hs, fun t h₁ h₂ =>
      W.mono s hs t h₁ h₂⟩⟩ b)
    (hb.range.mono (iUnion₂_subset (by rintro _ ⟨s, -, rfl⟩; simp)))

variable {W}

theorem mem_complex (hb : AffineIndependent ℝ b) {t : Finset E} :
    t ∈ (complex W hb).faces ↔ ∃ s ∈ W.faces, s.map ⟨b, hb.injective⟩ = t := by
  classical
  simp only [Finset.map_eq_image]
  exact Iff.rfl

variable (W b) in
/-- The point with the weights of `p`. -/
def point (p : M) : E := ∑ v ∈ W.carrier p, W.weight v p • b v

theorem point_eq {s : Finset V} {p : M} (hp : W.carrier p ⊆ s) :
    point W b p = ∑ v ∈ s, W.weight v p • b v :=
  Finset.sum_subset hp fun v _ hv => by rw [Weights.weight_eq_zero hv, zero_smul]

theorem point_mem {s : Finset V} {p : M} (hp : W.carrier p ⊆ s) :
    point W b p ∈ convexHull ℝ (b '' (s : Set V)) := by
  rw [point_eq hp]
  exact (convex_convexHull ℝ _).sum_mem (fun v _ => W.weight_nonneg v p) (Weights.sum_eq_one hp)
    fun v hv => subset_convexHull ℝ _ (mem_image_of_mem b hv)

theorem point_injective (hb : AffineIndependent ℝ b) : Function.Injective (point W b) := by
  classical
  intro p q h
  set s := W.carrier p ∪ W.carrier q
  rw [point_eq (Finset.subset_union_left : _ ⊆ s), point_eq (Finset.subset_union_right : _ ⊆ s)] at h
  refine W.eq_of_weight p q fun v => ?_
  by_cases hv : v ∈ s
  · refine sub_eq_zero.1 (affineIndependent_iff.1 hb s (fun v => W.weight v p - W.weight v q) ?_ ?_
      v hv)
    · rw [Finset.sum_sub_distrib, Weights.sum_eq_one Finset.subset_union_left,
        Weights.sum_eq_one Finset.subset_union_right, sub_self]
    · simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
  · rw [Weights.weight_eq_zero fun h => hv (Finset.mem_union_left _ h),
      Weights.weight_eq_zero fun h => hv (Finset.mem_union_right _ h)]

/-- The points of a closed simplex are those of its image. -/
theorem exists_point_eq {s : Finset V} (hs : s ∈ W.faces) {x : E}
    (hx : x ∈ convexHull ℝ (b '' (s : Set V))) (hb : AffineIndependent ℝ b) :
    ∃ p ∈ W.closedFace s, point W b p = x := by
  classical
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  rw [Finset.sum_image hb.injective.injOn] at hw₁ ⊢
  obtain ⟨p, hp⟩ := W.exists_point s hs (w ∘ b) (fun v hv => hw _ (Finset.mem_image_of_mem b hv)) hw₁
  have hps : W.carrier p ⊆ s := fun v hv => by
    by_contra hvs
    have := W.mem_carrier.1 hv
    rw [hp, indicator_of_notMem (by simpa using hvs)] at this
    exact lt_irrefl _ this
  refine ⟨p, hps, ?_⟩
  rw [point_eq hps]
  exact Finset.sum_congr rfl fun v hv => by rw [hp, indicator_of_mem (by simpa using hv)]; rfl

theorem continuousOn_point {s : Finset V} : ContinuousOn (point W b) (W.closedFace s) :=
  ((continuous_finsetSum s fun v _ => (W.continuous_weight v).smul continuous_const).continuousOn
    (s := W.closedFace s)).congr fun _ hp => point_eq hp

theorem image_closedFace {s : Finset V} (hs : s ∈ W.faces) (hb : AffineIndependent ℝ b) :
    point W b '' W.closedFace s = convexHull ℝ (b '' (s : Set V)) :=
  subset_antisymm (image_subset_iff.2 fun _ hp => point_mem hp) fun _ hx =>
    let ⟨p, hp, h⟩ := exists_point_eq hs hx hb
    ⟨p, hp, h⟩

theorem mem_space (hb : AffineIndependent ℝ b) {x : E} :
    x ∈ (complex W hb).space ↔ ∃ s ∈ W.faces, x ∈ convexHull ℝ (b '' (s : Set V)) := by
  simp only [SimplicialComplex.mem_space_iff, mem_complex]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    exact ⟨s, hs, by simpa using hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, ⟨s, hs, rfl⟩, by simpa using hx⟩

variable (W) in
/-- The bijection of the space with the polyhedron of the complex. -/
def toPolyhedron (hb : AffineIndependent ℝ b) : M ≃ (complex W hb).Polyhedron :=
  .ofBijective (fun p => (⟨point W b p, (mem_space hb).2 ⟨_, W.carrier_mem p,
    point_mem subset_rfl⟩⟩ : (complex W hb).space))
    ⟨fun _ _ h => point_injective hb (congrArg Subtype.val h), fun x => by
      obtain ⟨s, hs, hx⟩ := (mem_space hb).1 x.2
      obtain ⟨p, -, hp⟩ := exists_point_eq hs hx hb
      exact ⟨p, Subtype.ext hp⟩⟩

theorem continuous_toPolyhedron (hb : AffineIndependent ℝ b) : Continuous (toPolyhedron W hb) := by
  have hlf : LocallyFinite fun s : W.faces => W.closedFace (s : Finset V) := fun p => by
    obtain ⟨v, hv⟩ := Weights.carrier_nonempty (W := W) p
    refine ⟨_, (Weights.isOpen_openStar {v}).mem_nhds (Finset.singleton_subset_iff.2 hv), ?_⟩
    refine Set.Finite.of_finite_image (f := Subtype.val) ((W.finite_star v).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨s, ⟨q, hq, hqv⟩, rfl⟩
    exact ⟨s.2, hq (hqv (Finset.mem_singleton_self v))⟩
  refine hlf.continuous (eq_univ_of_forall fun p => mem_iUnion.2 ⟨⟨_, W.carrier_mem p⟩,
    (subset_rfl : W.carrier p ⊆ _)⟩) (fun s => Weights.isClosed_closedFace _) fun s => ?_
  have hs : s.1.map ⟨b, hb.injective⟩ ∈ (complex W hb).faces := (mem_complex hb).2 ⟨s, s.2, rfl⟩
  let ι : convexHull ℝ ((s.1.map ⟨b, hb.injective⟩ : Finset E) : Set E) →
      (complex W hb).Polyhedron := fun x => ⟨x.1, SimplicialComplex.convexHull_subset_space hs x.2⟩
  have hι : Continuous ι :=
    continuous_iSup_rng (i := (⟨_, hs⟩ : (complex W hb).faces)) continuous_coinduced_rng
  rw [continuousOn_iff_continuous_domRestrict]
  exact hι.comp ((continuousOn_iff_continuous_domRestrict.1
    (continuousOn_point (W := W) (b := b))).subtype_mk fun p => by simpa using point_mem p.2)

theorem isClosedMap_toPolyhedron (hb : AffineIndependent ℝ b) :
    IsClosedMap (toPolyhedron W hb) := fun C hC => by
  refine isClosed_iSup_iff.2 fun ⟨t, ht⟩ => isClosed_coinduced.2 ?_
  obtain ⟨s, hs, rfl⟩ := (mem_complex hb).1 ht
  have hcpt : IsCompact (point W b '' (W.closedFace s ∩ C)) :=
    ((W.isCompact_face s hs).inter_right hC).image_of_continuousOn
      (continuousOn_point.mono inter_subset_left)
  convert hcpt.isClosed.preimage continuous_subtype_val
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    have h : point W b p = x := congrArg Subtype.val hpx
    obtain ⟨q, hq, hqx⟩ := exists_point_eq hs (by simpa using x.2) hb
    exact ⟨p, ⟨point_injective hb (hqx.trans h.symm) ▸ hq, hp⟩, h⟩
  · rintro ⟨p, ⟨-, hp⟩, h⟩
    exact ⟨p, hp, Subtype.ext h⟩

variable (W) in
/-- The triangulation with the given weights, its vertices at affinely independent points. -/
@[simps]
def triangulation (hb : AffineIndependent ℝ b) : SpaceTriangulation M E where
  complex := complex W hb
  homeo := ((toPolyhedron W hb).toHomeomorphOfContinuousClosed (continuous_toPolyhedron hb)
    (isClosedMap_toPolyhedron hb)).symm

theorem isStarFinite_triangulation (hb : AffineIndependent ℝ b) :
    (triangulation W hb).complex.IsStarFinite := fun x hx => by
  obtain ⟨s, -, hsx⟩ := (mem_complex (W := W) hb).1 hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (hsx ▸ Finset.mem_singleton_self x)
  refine ((W.finite_star v).image (Finset.map ⟨b, hb.injective⟩)).subset ?_
  rintro _ ⟨ht, hvt⟩
  obtain ⟨t, ht', rfl⟩ := (mem_complex hb).1 ht
  exact ⟨t, ⟨ht', (Finset.mem_map' ⟨b, hb.injective⟩).1 hvt⟩, rfl⟩

end Realisation

/-- A triangulated space is a Hausdorff space. -/
theorem t2Space (T : SpaceTriangulation M E) : T2Space M := by
  have hb : ∀ v, Continuous fun x : T.complex.Polyhedron => Canon.bary T.complex v x.1 := fun v =>
    continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2
      (continuousOn_iff_continuous_domRestrict.1 (continuousOn_bary s.2 v))
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, Canon.bary T.complex v (T.homeo.symm p).1 ≠
      Canon.bary T.complex v (T.homeo.symm q).1 := by
    by_contra! h
    refine hpq (T.homeo.symm.injective (Subtype.ext ?_))
    obtain ⟨s, hs, hps⟩ := Canon.exists_face_mem_openFace T.complex (T.homeo.symm p).2
    obtain ⟨t, ht, hqt⟩ := Canon.exists_face_mem_openFace T.complex (T.homeo.symm q).2
    have hst : s = t := by
      ext v
      rw [← Canon.bary_pos_iff hs hps, ← Canon.bary_pos_iff ht hqt, h]
    subst hst
    rw [← (Canon.bary_spec hs (Canon.openFace_subset_convexHull s hps)).2.2.2,
      ← (Canon.bary_spec hs (Canon.openFace_subset_convexHull s hqt)).2.2.2]
    exact Finset.sum_congr rfl fun v _ => by rw [h]
  exact separated_by_continuous ((hb v).comp T.homeo.symm.continuous) hv

open scoped Classical in
/-- Weights on a space are the coordinates of a locally finite triangulation whose vertices are the
unit vectors of a Hilbert space, with the same simplices; and a triangulation of a locally compact
space has exactly one family of weights with its simplices which are the barycentric coordinates. -/
theorem weights_agreement :
    (∀ W : Weights M V, ∃ T : SpaceTriangulation M (lp (fun _ : V => ℝ) 2),
      T.complex.IsStarFinite ∧
      T.complex.faces = (Finset.image fun v => lp.single 2 v 1) '' W.faces ∧
      ∀ p v, (T.homeo.symm p).1 v = W.weight v p) ∧
    ∀ [WeaklyLocallyCompactSpace M] (T : SpaceTriangulation M E), ∃! W : Weights M E,
      W.faces = T.complex.faces ∧ ∀ p, ∑ v ∈ W.carrier p, W.weight v p • v = (T.homeo.symm p).1 := by
  constructor
  · intro W
    have hb : AffineIndependent ℝ fun v : V => (lp.single 2 v 1 : lp (fun _ : V => ℝ) 2) := by
      have h := (default : HilbertBasis V ℝ (lp (fun _ : V => ℝ) 2)).orthonormal.linearIndependent
      rw [show ⇑(default : HilbertBasis V ℝ (lp (fun _ : V => ℝ) 2)) = fun v => lp.single 2 v 1 from
        rfl] at h
      exact h.affineIndependent
    refine ⟨triangulation W hb, isStarFinite_triangulation hb, ?_, fun p v => ?_⟩
    · ext t
      exact (mem_complex hb).trans (by simp [Finset.map_eq_image])
    · show (point W _ p : lp (fun _ : V => ℝ) 2) v = _
      rw [point, lp.coeFn_sum]
      refine (Finset.sum_apply v _ _).trans ?_
      by_cases hv : v ∈ W.carrier p
      · simp [Pi.single_apply, hv]
      · simp [Pi.single_apply, hv, Weights.weight_eq_zero hv]
  · intro _ T
    have := t2Space T
    obtain ⟨W, hW, hW'⟩ : ∃ W : Weights M E, W.faces = T.complex.faces ∧
        ∀ v p, W.weight v p = Canon.bary T.complex v (T.homeo.symm p).1 := by
      rcases isEmpty_or_nonempty M with h | h
      · have hK : ∀ s, s ∉ T.complex.faces := fun s hs => by
          obtain ⟨v, hv⟩ := T.complex.nonempty_of_mem_faces hs
          exact h.elim (T.homeo ⟨v, T.complex.convexHull_subset_space hs (subset_convexHull ℝ _ hv)⟩)
        exact ⟨{
          faces := T.complex.faces
          nonempty := fun s hs => (hK s hs).elim
          mono := fun s hs => (hK s hs).elim
          weight := fun _ => h.elim
          continuous_weight := fun _ => continuous_of_discreteTopology
          weight_nonneg := fun _ => h.elim
          carrier := h.elim
          mem_carrier := fun {_ p} => h.elim p
          carrier_mem := h.elim
          sum_carrier := h.elim
          eq_of_weight := h.elim
          exists_point := fun s hs => (hK s hs).elim
          finite_star := fun v => Set.finite_empty.subset fun s hs => hK s hs.1
          isCompact_face := fun s hs => (hK s hs).elim }, rfl, fun _ => h.elim⟩
      obtain ⟨f, hbij, hcont, hfin, hf⟩ := T.exists_map
      obtain ⟨W, hW, hW'⟩ := exists_weights hbij hcont hfin
      refine ⟨W, hW, fun v p => ?_⟩
      rw [← hW' v _ (T.homeo.symm p).2, show f (T.homeo.symm p).1 = p from
        (hf (T.homeo.symm p)).trans (T.homeo.apply_symm_apply p)]
    refine ⟨W, ⟨hW, fun p => ?_⟩, fun W' ⟨h₁, h₂⟩ => ?_⟩
    · obtain ⟨s, hs, hps⟩ := Canon.exists_face_mem_openFace T.complex (T.homeo.symm p).2
      have hsp : W.carrier p = s := by
        ext v
        rw [W.mem_carrier, hW', Canon.bary_pos_iff hs hps]
      rw [hsp, Finset.sum_congr rfl fun v _ => by rw [hW']]
      exact (Canon.bary_spec hs (Canon.openFace_subset_convexHull s hps)).2.2.2
    · have hw : ∀ v p, W'.weight v p = W.weight v p := fun v p => by
        rw [hW', ← h₂, Canon.bary_eq (h₁ ▸ W'.carrier_mem p) (fun v _ => W'.weight_nonneg v p)
          (W'.sum_carrier p)]
        split_ifs with h
        exacts [rfl, Weights.weight_eq_zero h]
      have hc : W'.carrier = W.carrier := funext fun p => by
        ext v
        rw [W'.mem_carrier, W.mem_carrier, hw]
      obtain ⟨_, _, _, weight, _, _, carrier, _, _, _, _, _, _, _⟩ := W
      obtain ⟨_, _, _, weight', _, _, carrier', _, _, _, _, _, _, _⟩ := W'
      obtain rfl : weight' = weight := funext fun v => funext (hw v)
      simp_all

end Published3.Links.BarycentricWeights
