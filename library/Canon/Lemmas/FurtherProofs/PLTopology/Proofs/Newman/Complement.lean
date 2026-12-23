import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CapComplex
import Canon.Lemmas.HandleCalculus.Collapse.Adapted

/-!
# Complements of subcomplexes

The closure of the complement of a subcomplex `K` of a finite complex `T` is the polyhedron of a
subcomplex.

## Main definitions

* `PLTopology.restComplex T K`: this subcomplex.

## Main results

* `PLTopology.space_restComplex`: its polyhedron.
* `PLTopology.link_restComplex`: its links.
-/

open Set Geometry Canon Canon.Ends HandleCalculus

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closure of the complement of `K` in `T`: the faces of `T` that lie in one outside of `K`. -/
def restComplex (T K : SimplicialComplex ℝ E) : SimplicialComplex ℝ E :=
  restrictFaces T (fun s ↦ ∃ t ∈ T.faces, t ∉ K.faces ∧ s ⊆ t)
    fun _ _ hts ⟨u, hu, huK, hsu⟩ ↦ ⟨u, hu, huK, hts.trans hsu⟩

variable {T K : SimplicialComplex ℝ E}

theorem finite_restComplex (hT : T.faces.Finite) : (restComplex T K).faces.Finite :=
  hT.subset fun _ h ↦ h.1

theorem restComplex_of_faces_eq_empty (hK : K.faces = ∅) : restComplex T K = T :=
  SimplicialComplex.ext (Set.ext fun s ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, s, h, hK ▸ notMem_empty s, subset_rfl⟩⟩)

theorem link_restComplex [DecidableEq E] (v : E) :
    (restComplex T K).link {v} = restComplex (T.link {v}) (K.link {v}) := by
  refine SimplicialComplex.ext (Set.ext fun s ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨hs, -⟩, hvs, hvsT, t, ht, htK, hst⟩
    have hvt : v ∈ t := hst (by simp)
    have hst' : s ⊆ t.erase v := fun x hx ↦ Finset.mem_erase.2
      ⟨fun h ↦ Finset.disjoint_singleton_left.1 hvs (h ▸ hx), hst (Finset.mem_union_right _ hx)⟩
    have he : {v} ∪ t.erase v = t := by rw [← Finset.insert_eq, Finset.insert_erase hvt]
    refine ⟨⟨hs, hvs, hvsT⟩, t.erase v, ⟨T.down_closed ht (Finset.erase_subset _ _)
      ((T.nonempty_of_mem_faces hs).mono hst'), by simp, by rwa [he]⟩, fun h ↦ htK ?_, hst'⟩
    exact he ▸ h.2.2
  · rintro ⟨⟨hs, hvs, hvsT⟩, t, ⟨ht, hvt, hvtT⟩, htK, hst⟩
    have h : {v} ∪ t ∉ K.faces := fun h ↦ htK ⟨K.down_closed h Finset.subset_union_right
      (T.nonempty_of_mem_faces ht), hvt, h⟩
    exact ⟨⟨hs, _, hvtT, h, hst.trans Finset.subset_union_right⟩, hvs, hvsT, _, hvtT, h,
      Finset.union_subset_union_right hst⟩

theorem isClosed_space (hT : T.faces.Finite) : IsClosed T.space :=
  (hT.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

theorem space_restComplex (hT : T.faces.Finite) (hKT : K.faces ⊆ T.faces) :
    (restComplex T K).space = closure (T.space \ K.space) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (closure_minimal (fun x ⟨hx, hxK⟩ ↦ ?_)
    (isClosed_space (finite_restComplex hT)))
  · obtain ⟨s, ⟨-, t, ht, htK, hst⟩, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    refine mem_closure_iff.2 fun V hV hxV ↦ ?_
    obtain ⟨w, hw, hwV⟩ := exists_mem_openFace_inter (convexHull_mono (Finset.coe_subset.2 hst) hxs)
      hV hxV
    refine ⟨w, hwV, openFace_subset_space ht hw, fun hwK ↦ htK ?_⟩
    obtain ⟨u, hu, hwu⟩ := SimplicialComplex.mem_space_iff.1 hwK
    exact K.down_closed hu (face_subset_of_mem ht (hKT hu) hw hwu) (T.nonempty_of_mem_faces ht)
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact (restComplex T K).convexHull_subset_space
      ⟨hs, s, hs, fun h ↦ hxK (K.convexHull_subset_space h hxs), subset_rfl⟩ hxs

end PLTopology
