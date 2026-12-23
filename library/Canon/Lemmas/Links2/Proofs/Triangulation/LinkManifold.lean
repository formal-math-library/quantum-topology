/-
The link of a vertex of an oriented combinatorial four-manifold, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.OrderedSimplex.Orientation
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.CombinatorialManifold
import Canon.Published2.SimplicialOrientation.Link
import Canon.SimplicialComplex.SingularManifold

/-!
# The link of a vertex of an oriented combinatorial four-manifold

In the proofs the link of a vertex is a complex on the numbered neighbours of the vertex, with the
order of the four-manifold and with the signs that the four-simplices induce. After renaming the
neighbours it is the official link, its orientation is the official one, and it triangulates the
three-sphere because the official link is a combinatorial three-sphere.

## Main results

* `Published2.Links.Triangulation.map_linkComplex`, `rel_linkComplex_iff`: the complex and its
  order.
* `Published2.Links.Triangulation.isCombinatorialSphere_linkTriangulation`: the triangulated sphere.
* `Published2.Links.Triangulation.link_orientation_eq`: the orientation.
-/

open Geometry Geometry.SimplicialComplex Published2.Links.OrderedSimplex

noncomputable section

namespace Published2.Links.Triangulation

variable {V : Type} [DecidableEq V] [Fintype V] (W : Canon.OrientedCombinatorialFourManifold V)
  (v : V)

/-- **The links of a vertex agree.** The complex of the link in the proofs, its vertices renamed as
vertices of the four-manifold, is the official link of the vertex. -/
theorem map_linkComplex :
    (W.linkComplex v).toPreAbstractSimplicialComplex.map (W.linkEmb v) =
      W.toPreAbstractSimplicialComplex.link {v} := by
  ext t
  constructor
  · rintro ⟨s, ⟨hs, hf⟩, rfl⟩
    show (s.image (W.linkEmb v)).Nonempty ∧ Disjoint (s.image (W.linkEmb v)) {v} ∧
      s.image (W.linkEmb v) ∪ {v} ∈ W.faces
    rw [← Finset.map_eq_image]
    refine ⟨hs.map, Finset.disjoint_singleton_right.2 fun h => ?_, ?_⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
      exact W.linkEmb_ne v a ha
    · rwa [Finset.union_comm]
  · rintro ⟨hs, hd, hf⟩
    obtain ⟨s, hs'⟩ := W.exists_map_linkEmb_eq v hf (by simp)
    have he : s.map (W.linkEmb v) = t := by
      rw [hs', Finset.union_comm, ← Finset.insert_eq,
        Finset.erase_insert (Finset.disjoint_singleton_right.1 hd)]
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · rw [← he, Finset.map_nonempty] at hs
      exact hs
    · rwa [he, Finset.insert_eq, Finset.union_comm]
    · exact (Finset.map_eq_image _ _).symm.trans he

/-- The order of the link in the proofs is the restriction of the order of the four-manifold to the
edges of the official link. -/
theorem rel_linkComplex_iff (a b : Fin (W.linkSize v)) :
    (W.linkComplex v).rel a b ↔ W.rel (W.linkEmb v a) (W.linkEmb v b) ∧
      {W.linkEmb v a, W.linkEmb v b} ∈ (W.toPreAbstractSimplicialComplex.link {v}).faces := by
  refine and_congr_right fun _ => ?_
  rw [Finset.map_insert, Finset.map_singleton]
  refine ⟨fun h => ⟨Finset.insert_nonempty _ _, ?_, by rwa [Finset.union_comm]⟩,
    fun h => by rw [Finset.insert_eq, Finset.union_comm]; exact h.2.2⟩
  simp [(W.linkEmb_ne v a).symm, (W.linkEmb_ne v b).symm]

/-- The simplices of the link in the realisation are those of the official abstract link. -/
theorem image_vertexVector_mem_link_iff (u : Finset V) :
    u.image vertexVector ∈
        ((realization W.toOrderedSimplicialComplex).link {vertexVector v}).faces ↔
      u ∈ (W.toPreAbstractSimplicialComplex.link {v}).faces := by
  have h := image_single_mem_faces_link_onFinsupp_iff W.toPreAbstractSimplicialComplex {v} u
  rw [Finset.image_singleton] at h
  refine h.trans ⟨fun ⟨h1, h2, h3⟩ => ⟨(W.isRelLowerSet_faces h1).1, h2.symm, ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(W.isRelLowerSet_faces h3).2 Finset.subset_union_left h1, h2.symm, ?_⟩⟩
  · rwa [Finset.union_comm]
  · rwa [Finset.union_comm]

/-- The simplices of the link in the realisation are those of the link in the proofs. -/
theorem faces_link_realization :
    ((realization W.toOrderedSimplicialComplex).link {vertexVector v}).faces =
      (fun s => s.image fun i => vertexVector (W.linkEmb v i)) '' (W.linkComplex v).faces := by
  refine Set.ext fun t => ⟨fun ht => ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    have hu := (image_vertexVector_mem_link_iff W v u).1 ht
    rw [← map_linkComplex] at hu
    obtain ⟨s, hs, rfl⟩ := hu
    exact ⟨s, hs, (Finset.image_image (s := s) (f := W.linkEmb v) (g := vertexVector)).symm⟩
  · rintro ⟨s, hs, rfl⟩
    have := (image_vertexVector_mem_link_iff W v (s.image (W.linkEmb v))).2
      (map_linkComplex W v ▸ ⟨s, hs, rfl⟩)
    rwa [Finset.image_image] at this

/-- **The triangulated sphere.** The official link of the vertex in the realisation of the
four-manifold is a combinatorial three-sphere, as the official definition of a combinatorial
four-manifold asks, and the triangulation of the three-sphere in the proofs is a triangulation by
this link: naming the neighbours by their numbers is a piecewise linear homeomorphism. -/
theorem isCombinatorialSphere_linkTriangulation :
    ((realization W.toOrderedSimplicialComplex).link {vertexVector v}).IsCombinatorialSphere 3 ∧
      ∃ e : PLEquiv (onFinsupp (𝕜 := ℝ)
          (W.linkTriangulation v).complex.toPreAbstractSimplicialComplex)
          ((realization W.toOrderedSimplicialComplex).link {vertexVector v}),
        ∀ x, (e.toFun x : V →₀ ℝ) =
          Finsupp.mapDomain (W.linkEmb v) (x.1 : Fin (W.linkSize v) →₀ ℝ) := by
  constructor
  · exact ((PiecewiseLinear.isCombinatorialFourManifold_iff W.toAbstractSimplicialComplex).1
      W.isCombinatorialFourManifold).2 _
        ((single_mem_vertices_onFinsupp _ v).2 (W.singleton_mem v))
  · exact ⟨PLEquiv.ofLinearBijOn (PreAbstractSimplicialComplex.finite_faces_realisation
      (Set.toFinite _)) (faces_link_realization W v ▸ (Set.toFinite _).image _) _
        (bijOn_linearCombination_space
          (W.linkComplex v).toPreAbstractSimplicialComplex
          (fun i => vertexVector (W.linkEmb v i)) _
          (fun i _ j _ h => (W.linkEmb v).injective (single_one_injective h))
          (faces_link_realization W v)),
      fun x => (Finsupp.linearCombination_apply ℝ _).trans
        (Finsupp.sum_congr fun i _ => Finsupp.smul_single_one _ _)⟩

/-- The signs of the four-simplices of an oriented combinatorial four-manifold, as an official
orientation of its realisation. -/
def fourOrientation : (realization W.toOrderedSimplicialComplex).Orientation 4 :=
  orientationEquiv W.toOrderedSimplicialComplex 3 ⟨W.sign, W.sign_coherent⟩

/-- The signs of the tetrahedra of an oriented singular manifold, as an official orientation of its
realisation. -/
def threeOrientation {V : Type*} [DecidableEq V] [Finite V] (T : Canon.OrientedSingularManifold V) :
    (realization T.toOrderedSimplicialComplex).Orientation 3 :=
  orientationEquiv T.toOrderedSimplicialComplex 2 ⟨T.sign, T.sign_coherent⟩

/-- **The orientations of the link agree.** The official orientation of the link of a vertex gives
every listing of four neighbours the sign that it has in the oriented manifold which the proofs use
as the link. -/
theorem link_orientation_eq (w : Fin 4 → Fin (W.linkSize v)) :
    (Published2.SimplicialOrientation.link (fourOrientation W) (vertexVector v)).toFun
        (fun i => vertexVector (W.linkEmb v (w i))) =
      (threeOrientation (W.vertexLinkManifold v)).toFun fun i => vertexVector (w i) := by
  by_cases hw : (realization (W.vertexLinkManifold v).toOrderedSimplicialComplex).IsOrderedFace
      fun i => vertexVector (w i)
  · obtain ⟨τ, π, h⟩ := isOrderedFace_iff.1 hw
    obtain rfl : w = τ.1 ∘ π := funext fun i => single_one_injective (congrFun h i)
    obtain ⟨hi, hτ⟩ := W.linkCoface_spec v τ
    have hcons : (Fin.cons (vertexVector v)
          (fun i => vertexVector (W.linkEmb v ((τ.1 ∘ π) i))) : Fin 5 → V →₀ ℝ) =
        vertexVector ∘ (W.linkCoface v τ).1.1 ∘
          ((Fin.cycleRange (W.linkCoface v τ).2).symm *
            Equiv.Perm.decomposeFin.symm (0, π) : Equiv.Perm (Fin 5)) := by
      have h1 := cons_face (W.linkCoface v τ).1 (W.linkCoface v τ).2
      rw [hi, hτ] at h1
      refine Eq.trans ?_ (congrArg (· ∘ Equiv.Perm.decomposeFin.symm (0, π)) h1)
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · simp [Canon.OrientedCombinatorialFourManifold.linkSimplex]
    refine (congrArg (fourOrientation W).toFun hcons).trans ?_
    refine (orientationEquiv_apply _ _ _).trans (Eq.trans ?_ (orientationEquiv_apply _ _ _).symm)
    rw [map_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Equiv.Perm.decomposeFin.symm_sign,
      if_pos rfl, one_mul]
    show _ = (Equiv.Perm.sign π : ℤ) *
      ((W.sign (W.linkCoface v τ).1 * (-1) ^ ((W.linkCoface v τ).2 : ℕ) : ℤˣ) : ℤ)
    push_cast
    ring
  · rw [Geometry.SimplicialComplex.Orientation.toFun_eq_zero _ _ hw]
    refine Geometry.SimplicialComplex.Orientation.toFun_eq_zero _ _ fun ⟨h1, h2⟩ => hw
      ⟨fun i j h => h1 (congrArg _ (congrArg (W.linkEmb v) (single_one_injective h))), ?_⟩
    rw [faces_link_realization] at h2
    obtain ⟨s, hs, he⟩ := h2
    obtain rfl : s = Finset.univ.image w :=
      Finset.image_injective (single_one_injective.comp (W.linkEmb v).injective)
        (he.trans (Finset.image_image (s := Finset.univ) (f := w)
          (g := fun i => vertexVector (W.linkEmb v i))).symm)
    have := (image_single_mem_faces_onFinsupp
      (W.vertexLinkManifold v).toPreAbstractSimplicialComplex _).2 hs
    rwa [Finset.image_image] at this

end Published2.Links.Triangulation
