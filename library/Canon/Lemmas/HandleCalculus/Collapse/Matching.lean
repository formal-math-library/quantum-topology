/-
Collapses along a matching of simplices.
-/
import Canon.Topology.PiecewiseLinear.Collapse

/-!
# Collapses along a ranked matching

A complex collapses onto a subcomplex when the remaining simplices come in pairs, a face and a
coface of one dimension more, ranked so that every other coface of the lower simplex of a pair
belongs to a pair of higher rank.

* `HandleCalculus.reflTransGen_collapse_of_matching`: this criterion.
* `HandleCalculus.faces_subset_of_reflTransGen`: a collapse ends at a subcomplex.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A collapse ends at a subcomplex. -/
theorem faces_subset_of_reflTransGen {K L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse K L) : L.faces ⊆ K.faces := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hstep ih =>
    obtain ⟨σ, τ, -, -, -, -, -, hL⟩ := hstep
    rw [hL]
    exact sdiff_subset.trans ih

/-- A collapse of a complex with finitely many faces ends at one. -/
theorem finite_of_reflTransGen {K L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse K L) (hK : K.faces.Finite) :
    L.faces.Finite :=
  hK.subset (faces_subset_of_reflTransGen h)

/-- **Collapse along a ranked matching.** Let the faces of `S` be those of `L` and pairwise
different pairs `τ ⊆ f τ`, `τ` in `D`, of codimension one, such that every other face of `S` that
contains `τ` belongs to a pair of higher rank. Then `S` collapses onto `L`. -/
theorem reflTransGen_collapse_of_matching (S L : SimplicialComplex ℝ E) (D : Finset (Finset E))
    (f : Finset E → Finset E) (ρ : Finset E → ℕ)
    (hfaces : ∀ v, v ∈ S.faces ↔ v ∈ L.faces ∨ ∃ τ ∈ D, v = τ ∨ v = f τ)
    (hL : ∀ τ ∈ D, τ ∉ L.faces)
    (hsub : ∀ τ ∈ D, τ ⊆ f τ)
    (hcard : ∀ τ ∈ D, (f τ).card = τ.card + 1)
    (hne : ∀ τ ∈ D, ∀ τ' ∈ D, f τ ≠ τ')
    (hinj : ∀ τ ∈ D, ∀ τ' ∈ D, f τ = f τ' → τ = τ')
    (hrank : ∀ τ ∈ D, ∀ v ∈ S.faces, τ ⊆ v →
      v = τ ∨ v = f τ ∨ ∃ τ' ∈ D, ρ τ < ρ τ' ∧ (v = τ' ∨ v = f τ')) :
    Relation.ReflTransGen IsElementaryCollapse S L := by
  classical
  induction D using Finset.strongInduction generalizing S with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · have : S = L := SimplicialComplex.ext (Set.ext fun v => by simpa using hfaces v)
      exact this ▸ Relation.ReflTransGen.refl
    obtain ⟨τ, hτ, hmax⟩ := D.exists_max_image ρ hD
    have hτS : τ ∈ S.faces := (hfaces τ).2 (Or.inr ⟨τ, hτ, Or.inl rfl⟩)
    have hσS : f τ ∈ S.faces := (hfaces (f τ)).2 (Or.inr ⟨τ, hτ, Or.inr rfl⟩)
    have hcof : ∀ v ∈ S.faces, τ ⊆ v → v = τ ∨ v = f τ := fun v hv hτv => by
      rcases hrank τ hτ v hv hτv with h | h | ⟨τ', hτ', hlt, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hmax τ' hτ') (not_le.2 hlt)
    have hlow : IsLowerSet ((S.faces \ {f τ, τ}) ∪ {∅}) := by
      rintro u v hvu (⟨hu, hu'⟩ | hu)
      · rcases v.eq_empty_or_nonempty with rfl | hv
        · exact Or.inr rfl
        · refine Or.inl ⟨S.down_closed hu hvu hv, fun hv' => hu' ?_⟩
          have hτu : τ ⊆ u := by
            rcases hv' with rfl | rfl
            · exact (hsub τ hτ).trans hvu
            · exact hvu
          rcases hcof u hu hτu with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
      · exact Or.inr (Finset.subset_empty.1 ((hu : u = ∅) ▸ hvu))
    let S₁ : SimplicialComplex ℝ E :=
      { faces := S.faces \ {f τ, τ}
        isRelLowerSet_faces := fun u hu => ⟨S.nonempty_of_mem_faces hu.1, fun v hvu hv => by
          rcases hlow hvu (Or.inl hu) with h | h
          · exact h
          · exact absurd h hv.ne_empty⟩
        indep := fun h => S.indep h.1
        inter_subset_convexHull := fun hs ht => S.inter_subset_convexHull hs.1 ht.1 }
    have hstep : IsElementaryCollapse S S₁ :=
      ⟨f τ, τ, hσS, hτS, hsub τ hτ, hcard τ hτ, hcof, rfl⟩
    refine Relation.ReflTransGen.head hstep (ih (D.erase τ) (Finset.erase_ssubset hτ) S₁ ?_
      (fun t ht => hL t (Finset.mem_of_mem_erase ht))
      (fun t ht => hsub t (Finset.mem_of_mem_erase ht))
      (fun t ht => hcard t (Finset.mem_of_mem_erase ht))
      (fun t ht t' ht' => hne t (Finset.mem_of_mem_erase ht) t' (Finset.mem_of_mem_erase ht'))
      (fun t ht t' ht' => hinj t (Finset.mem_of_mem_erase ht) t' (Finset.mem_of_mem_erase ht'))
      ?_)
    · intro v
      constructor
      · rintro ⟨hv, hv'⟩
        rcases (hfaces v).1 hv with h | ⟨t, ht, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨t, Finset.mem_erase.2 ⟨?_, ht⟩, h⟩
          rintro rfl
          exact hv' (h.symm.imp id id)
      · rintro (h | ⟨t, ht, h⟩)
        · refine ⟨(hfaces v).2 (Or.inl h), ?_⟩
          rintro (rfl | rfl)
          · exact hL τ hτ (L.down_closed h (hsub τ hτ) (S.nonempty_of_mem_faces hτS))
          · exact hL _ hτ h
        · obtain ⟨hne', ht'⟩ := Finset.mem_erase.1 ht
          refine ⟨(hfaces v).2 (Or.inr ⟨t, ht', h⟩), ?_⟩
          rintro (rfl | rfl) <;> rcases h with h | h
          · exact hne τ hτ t ht' h
          · exact hne' (hinj τ hτ t ht' h).symm
          · exact hne' h.symm
          · exact hne t ht' _ hτ h.symm
    · intro t ht v hv htv
      rcases hrank t (Finset.mem_of_mem_erase ht) v hv.1 htv with h | h | ⟨t', ht', hlt, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨t', Finset.mem_erase.2 ⟨?_, ht'⟩, hlt, h⟩)
        rintro rfl
        exact hv.2 (h.symm.imp id id)

end HandleCalculus
