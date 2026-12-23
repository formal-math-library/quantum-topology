/-
The geometric realisation compared with the quotient of a disjoint union of simplices and with a
subset of a coordinate space.
-/
import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Canon.Published2.SimplicialRealization
import Canon.Triangulation.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Models of the geometric realisation

The geometric realisation of a simplicial complex is the disjoint union of the simplices with faces
glued, and for a complex with finitely many vertices it is a union of faces of a standard simplex.

* `Published2.SimplicialRealization.quotientHomeomorph K`: the first of these homeomorphisms.
* `Published2.SimplicialRealization.stdHomeomorph K`: the second.
-/

noncomputable section

namespace Published2.SimplicialRealization

open Convexity

variable {V : Type*}

/-! ### The closed simplices -/

section Faces

variable {K : PreAbstractSimplicialComplex V}

/-- The closed simplex of a simplex `s`, in the barycentric coordinates on `s`. -/
def ofFace (s : K.faces) : stdSimplex ℝ s.1 → SimplicialRealization K :=
  affineMap (Subtype.val : s.1 → V) ⟨s.1, s.2, Subtype.prop⟩

theorem continuous_ofFace (s : K.faces) : Continuous (ofFace s) :=
  continuous_affineMap _ _

/-- A map on the geometric realisation is continuous when it is continuous on every simplex. -/
theorem continuous_iff_ofFace {X : Type*} [TopologicalSpace X] {f : SimplicialRealization K → X} :
    Continuous f ↔ ∀ s, Continuous (f ∘ ofFace s) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- A set in the geometric realisation is open when it meets every simplex in an open set. -/
theorem isOpen_iff_ofFace {U : Set (SimplicialRealization K)} :
    IsOpen U ↔ ∀ s, IsOpen (ofFace s ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- The coordinates of a point of a closed simplex, at the vertices of this simplex. -/
theorem weights_ofFace (s : K.faces) (x : stdSimplex ℝ s.1) {v : V} (hv : v ∈ s.1) :
    (ofFace s x).1.weights v = x.1 ⟨v, hv⟩ :=
  Finsupp.mapDomain_apply Subtype.val_injective _ (⟨v, hv⟩ : s.1)

/-- The coordinates of a point of a closed simplex vanish at the other vertices. -/
theorem weights_ofFace_of_notMem (s : K.faces) (x : stdSimplex ℝ s.1) {v : V} (hv : v ∉ s.1) :
    (ofFace s x).1.weights v = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => hv (hw ▸ w.2)

/-- The coordinates of a point on the vertices of a simplex that contains all the vertices of
positive weight. -/
def coordinates (x : SimplicialRealization K) (s : Finset V) (hs : x.1.weights.support ⊆ s) :
    stdSimplex ℝ s :=
  ⟨fun v => x.1.weights v, fun v => x.1.nonneg v, by
    rw [Finset.sum_coe_sort s x.1.weights, ← x.1.total]
    exact (Finsupp.sum_of_support_subset _ hs (fun _ t => t) fun _ _ => rfl).symm⟩

theorem ofFace_coordinates (x : SimplicialRealization K) (s : K.faces)
    (hs : x.1.weights.support ⊆ s.1) : ofFace s (coordinates x s.1 hs) = x := by
  refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun v => ?_))
  by_cases hv : v ∈ s.1
  · exact weights_ofFace s _ hv
  · rw [weights_ofFace_of_notMem s _ hv]
    exact (Finsupp.notMem_support_iff.1 fun h => hv (hs h)).symm

/-- The weight of a vertex is a continuous function on the geometric realisation. -/
theorem continuous_weights (v : V) :
    Continuous fun x : SimplicialRealization K => x.1.weights v := by
  refine continuous_iff_ofFace.2 fun s => ?_
  by_cases hv : v ∈ s.1
  · exact ((continuous_apply (⟨v, hv⟩ : s.1)).comp continuous_subtype_val).congr fun x =>
      (weights_ofFace s x hv).symm
  · exact continuous_const.congr fun x => (weights_ofFace_of_notMem s x hv).symm

instance : T2Space (SimplicialRealization K) :=
  .of_injective_continuous (f := fun x v => x.1.weights v)
    (fun _ _ h => Subtype.ext (StdSimplex.ext (DFunLike.coe_injective h)))
    (continuous_pi continuous_weights)

/-- The geometric realisation of a finite complex is compact. -/
theorem compactSpace (hK : K.faces.Finite) : CompactSpace (SimplicialRealization K) := by
  have : Finite K.faces := hK
  rw [← isCompact_univ_iff]
  have h := isCompact_iUnion fun s : K.faces => isCompact_range (continuous_ofFace s)
  refine h.of_isClosed_subset isClosed_univ fun x _ => Set.mem_iUnion.2 ⟨⟨_, x.2⟩, ?_⟩
  exact ⟨_, ofFace_coordinates x ⟨_, x.2⟩ subset_rfl⟩

/-- The coordinates of the image of a point under the map `|f|`: the coordinate at `w` is the sum of
the coordinates at the vertices `v` with `f v = w`. -/
theorem weights_map {W : Type*} [DecidableEq W] {L : PreAbstractSimplicialComplex W} {f : V → W}
    (hf : K.IsCombinatorial L f) (x : SimplicialRealization K) {s : Finset V}
    (hs : x.1.weights.support ⊆ s) (w : W) :
    (map f hf x).1.weights w = ∑ v ∈ s with f v = w, x.1.weights v := by
  have h : x.1.weights.mapDomain f w = ∑ v ∈ x.1.weights.support with f v = w, x.1.weights v := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
  exact h.trans (Finset.sum_subset (Finset.filter_subset_filter _ hs) fun v hv hv' =>
    Finsupp.notMem_support_iff.1 fun h =>
      hv' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hv).2⟩))

end Faces

/-! ### The quotient of the disjoint union -/

section Quotient

universe u

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The map from the disjoint union of the closed simplices. -/
def ofSum (a : K.SimplexSum) : SimplicialRealization K.toPreAbstractSimplicialComplex :=
  ofFace a.1 a.2

theorem ofSum_eq_of_faceRel {a b : K.SimplexSum} (h : K.FaceRel a b) : ofSum K a = ofSum K b := by
  refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun v => ?_))
  by_cases hb : v ∈ b.1.1
  · rw [ofSum, ofSum, weights_ofFace b.1 _ hb]
    by_cases ha : v ∈ a.1.1
    · rw [weights_ofFace a.1 _ ha]
      exact ((h.2 ⟨v, hb⟩).1 ha).symm
    · rw [weights_ofFace_of_notMem a.1 _ ha]
      exact ((h.2 ⟨v, hb⟩).2 ha).symm
  · rw [ofSum, ofSum, weights_ofFace_of_notMem b.1 _ hb,
      weights_ofFace_of_notMem a.1 _ fun ha => hb (h.1 ha)]

/-- A point of a closed simplex is glued to the point with the same coordinates in the simplex of
its vertices of positive weight. -/
theorem faceRel_coordinates (a : K.SimplexSum) :
    K.FaceRel ⟨⟨_, (ofSum K a).2⟩, coordinates (ofSum K a) _ subset_rfl⟩ a := by
  refine ⟨fun v hv => ?_, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h
    exact Finsupp.mem_support_iff.1 hv (weights_ofFace_of_notMem a.1 _ h)
  · exact (weights_ofFace a.1 _ w.2).symm
  · exact (weights_ofFace a.1 _ w.2).symm.trans (Finsupp.notMem_support_iff.1 h)

theorem isQuotientMap_ofSum : Topology.IsQuotientMap (ofSum K) := by
  refine ⟨⟨?_⟩, fun x => ⟨⟨⟨_, x.2⟩, coordinates x _ subset_rfl⟩,
    ofFace_coordinates x ⟨_, x.2⟩ subset_rfl⟩⟩
  refine Eq.trans ?_ (coinduced_iSup).symm
  exact iSup_congr fun s => (coinduced_compose (f := Sigma.mk s) (g := ofSum K)).symm

/-- The points of the disjoint union of the closed simplices, with faces glued, are the points of
the geometric realisation. -/
def quotientEquiv : K.realization ≃ SimplicialRealization K.toPreAbstractSimplicialComplex :=
  Equiv.ofBijective (Quot.lift (ofSum K) fun _ _ => ofSum_eq_of_faceRel K) <| by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · induction a using Quot.ind with | _ a
      induction b using Quot.ind with | _ b
      have h : ofSum K a = ofSum K b := h
      rw [← Quot.sound (faceRel_coordinates K a), ← Quot.sound (faceRel_coordinates K b), h]
    · obtain ⟨a, rfl⟩ := (isQuotientMap_ofSum K).surjective x
      exact ⟨Quot.mk _ a, rfl⟩

/-- The geometric realisation is the disjoint union of the closed simplices, with every face glued
to the simplices that contain it. -/
def quotientHomeomorph :
    K.realization ≃ₜ SimplicialRealization K.toPreAbstractSimplicialComplex where
  toEquiv := quotientEquiv K
  continuous_toFun := continuous_quot_lift _ (isQuotientMap_ofSum K).continuous
  continuous_invFun := (isQuotientMap_ofSum K).continuous_iff.2 <|
    continuous_quot_mk.congr fun a => ((quotientEquiv K).symm_apply_apply (Quot.mk _ a)).symm

end Quotient

/-! ### Faces of a standard simplex -/

section Std

variable [Fintype V] (K : PreAbstractSimplicialComplex V)

/-- The points of the geometric realisation of a complex with finitely many vertices as points of
the standard simplex. -/
def stdEquiv :
    SimplicialRealization K ≃ ↥(⋃ s ∈ K.faces, AbstractSimplicialComplex.closedFace s) where
  toFun x := ⟨x.1.weights, Set.mem_biUnion x.2 ⟨⟨fun v => x.1.nonneg v, by
    rw [← x.1.total, Finsupp.sum_fintype _ _ fun _ => rfl]⟩, fun _ => Finsupp.notMem_support_iff.1⟩⟩
  invFun y :=
    have hy : y.1 ∈ stdSimplex ℝ V := by
      obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      exact hy.1
    ⟨⟨Finsupp.equivFunOnFinite.symm y.1, hy.1, by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hy.2⟩, by
      obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
      refine (K.isRelLowerSet_faces hs).2 (fun v hv => ?_) (StdSimplex.support_weights_nonempty _)
      by_contra h
      exact Finsupp.mem_support_iff.1 hv (hys.2 v h)⟩
  left_inv x := Subtype.ext (StdSimplex.ext (Finsupp.equivFunOnFinite.symm_apply_apply _))
  right_inv y := rfl

/-- The geometric realisation of a complex with finitely many vertices is a union of closed faces of
the standard simplex. -/
def stdHomeomorph :
    SimplicialRealization K ≃ₜ ↥(⋃ s ∈ K.faces, AbstractSimplicialComplex.closedFace s) :=
  have : CompactSpace (SimplicialRealization K) := compactSpace (Set.toFinite _)
  Continuous.homeoOfEquivCompactToT2 (f := stdEquiv K)
    (Continuous.subtype_mk (continuous_pi continuous_weights) _)

end Std

end Published2.SimplicialRealization
