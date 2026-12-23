/-
Unions of complexes along a common subcomplex, and collapses inside them.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching

/-!
# Unions of complexes

Two complexes with a common subcomplex that contains the intersection of their polyhedra form a
complex, and a collapse of one of them onto the common part collapses the union onto the other.

* `HandleCalculus.exists_union`: the union.
* `HandleCalculus.reflTransGen_union`: a collapse inside a union.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two complexes whose polyhedra meet only in the polyhedron of a common subcomplex form a
complex together. -/
theorem exists_union {A B C : SimplicialComplex ℝ E} (hA : C.faces ⊆ A.faces)
    (hB : C.faces ⊆ B.faces) (h : A.space ∩ B.space ⊆ C.space) :
    ∃ U : SimplicialComplex ℝ E, U.faces = A.faces ∪ B.faces ∧ U.space = A.space ∪ B.space := by
  classical
  have key : ∀ a ∈ A.faces, ∀ b ∈ B.faces,
      convexHull ℝ (a : Set E) ∩ convexHull ℝ (b : Set E) ⊆ convexHull ℝ (a ∩ b : Set E) := by
    rintro a ha b hb x ⟨hxa, hxb⟩
    obtain ⟨c, hc, hxc⟩ :=
      mem_space_iff.1 (h ⟨convexHull_subset_space ha hxa, convexHull_subset_space hb hxb⟩)
    have h1 := A.inter_subset_convexHull ha (hA hc) ⟨hxa, hxc⟩
    have h2 := B.inter_subset_convexHull hb (hB hc) ⟨hxb, hxc⟩
    rw [← Finset.coe_inter] at h1 h2
    have f1 : a ∩ c ∈ C.faces := C.down_closed hc Finset.inter_subset_right
      (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, h1⟩))
    have f2 : b ∩ c ∈ C.faces := C.down_closed hc Finset.inter_subset_right
      (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, h2⟩))
    refine convexHull_mono ?_ (C.inter_subset_convexHull f1 f2 ⟨h1, h2⟩)
    rintro y ⟨hy1, hy2⟩
    exact ⟨(Finset.mem_inter.1 hy1).1, (Finset.mem_inter.1 hy2).1⟩
  refine ⟨{ faces := A.faces ∪ B.faces
            isRelLowerSet_faces := fun s hs => ?_
            indep := fun hs => hs.elim A.indep B.indep
            inter_subset_convexHull := ?_ }, rfl, ?_⟩
  · exact hs.elim
      (fun hs => ⟨A.nonempty_of_mem_faces hs, fun t ht hne => Or.inl (A.down_closed hs ht hne)⟩)
      (fun hs => ⟨B.nonempty_of_mem_faces hs, fun t ht hne => Or.inr (B.down_closed hs ht hne)⟩)
  · rintro s t (hs | hs) (ht | ht)
    · exact A.inter_subset_convexHull hs ht
    · exact key s hs t ht
    · rw [inter_comm (convexHull ℝ (s : Set E)), inter_comm (s : Set E)]
      exact key t ht s hs
    · exact B.inter_subset_convexHull hs ht
  · exact biUnion_union _ _ _

/-- If the faces of `U` are those of `A` and `B`, the common ones are faces of `C`, and `A`
collapses onto `C`, then `U` collapses onto `B`. -/
theorem reflTransGen_union {A B C : SimplicialComplex ℝ E}
    (hcol : Relation.ReflTransGen IsElementaryCollapse A C) :
    ∀ U : SimplicialComplex ℝ E, U.faces = A.faces ∪ B.faces → A.faces ∩ B.faces ⊆ C.faces →
      C.faces ⊆ B.faces → Relation.ReflTransGen IsElementaryCollapse U B := by
  induction hcol using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro U hU _ hC
    have : U = B := SimplicialComplex.ext (by rw [hU, union_eq_self_of_subset_left hC])
    exact this ▸ Relation.ReflTransGen.refl
  | @head A A₁ hstep hrest ih =>
    intro U hU hAB hC
    have hsub := faces_subset_of_reflTransGen hrest
    obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hA₁⟩ := hstep
    have hτB : τ ∉ B.faces := fun h => by
      have := hsub (hAB ⟨hτ, h⟩)
      rw [hA₁] at this
      exact this.2 (Or.inr rfl)
    have hnot : ∀ v ∈ B.faces, ¬ τ ⊆ v := fun v hv hτv =>
      hτB (B.down_closed hv hτv (A.nonempty_of_mem_faces hτ))
    let U₁ : SimplicialComplex ℝ E :=
      { faces := A₁.faces ∪ B.faces
        isRelLowerSet_faces := fun s hs => hs.elim
          (fun hs => ⟨A₁.nonempty_of_mem_faces hs,
            fun t ht hne => Or.inl (A₁.down_closed hs ht hne)⟩)
          (fun hs => ⟨B.nonempty_of_mem_faces hs,
            fun t ht hne => Or.inr (B.down_closed hs ht hne)⟩)
        indep := fun hs => hs.elim A₁.indep B.indep
        inter_subset_convexHull := fun hs ht => U.inter_subset_convexHull
          (hU ▸ hs.imp_left fun h => (hA₁ ▸ h).1) (hU ▸ ht.imp_left fun h => (hA₁ ▸ h).1) }
    refine Relation.ReflTransGen.head ⟨σ, τ, hU ▸ Or.inl hσ, hU ▸ Or.inl hτ, hτσ, hcard,
        fun v hv hτv => ?_, ?_⟩
      (ih U₁ rfl (fun v hv => hAB ⟨(hA₁ ▸ hv.1 : v ∈ A.faces \ {σ, τ}).1, hv.2⟩) hC)
    · rcases (hU ▸ hv : v ∈ A.faces ∪ B.faces) with h | h
      · exact hfree v h hτv
      · exact absurd hτv (hnot v h)
    · show A₁.faces ∪ B.faces = U.faces \ {σ, τ}
      rw [hA₁, hU, union_sdiff_distrib]
      congr 1
      refine (sdiff_eq_left.2 (disjoint_left.2 fun v hv => ?_)).symm
      rintro (rfl | rfl)
      · exact hnot v hv hτσ
      · exact hτB hv

end HandleCalculus
