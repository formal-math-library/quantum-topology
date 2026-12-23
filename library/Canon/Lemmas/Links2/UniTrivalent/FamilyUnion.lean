import Canon.Jacobi.Space
import Canon.Lemmas.Links2.Algebra.MultilinearFree
import Canon.Published2.UniTrivalent.FamilyUnion

/-!
# Disjoint unions of families of uni-trivalent graphs: basic lemmas

The edges of a disjoint union, and its behaviour when one graph of the family is changed by a
bijection of its half-edges.
-/

namespace Published2.UniTrivalent

open Jacobi Function

variable {ι : Type*} [Finite ι] {V V' L L' : ι → Type*}

/-- In a disjoint union the half-edges of every graph are joined as in that graph. -/
@[simp]
theorem familyUnion_pair (D : ∀ i, Diagram (V i) (L i)) (i : ι) (x : HalfEdge (V i) (L i)) :
    (familyUnion D).pair (halfEdgeEquiv V L ⟨i, x⟩) = halfEdgeEquiv V L ⟨i, (D i).pair x⟩ := by
  simp [familyUnion, Diagram.ofPerm]

/-- Transport of the graphs of a family is a transport of their disjoint union. -/
theorem familyUnion_map (D : ∀ i, Diagram (V i) (L i))
    (e : ∀ i, HalfEdge (V i) (L i) ≃ HalfEdge (V' i) (L' i)) :
    familyUnion (fun i => (D i).map (e i)) = (familyUnion D).map
      (((halfEdgeEquiv V L).symm.trans (Equiv.sigmaCongrRight e)).trans (halfEdgeEquiv V' L')) := by
  ext x
  obtain ⟨⟨i, x⟩, rfl⟩ := (halfEdgeEquiv V' L').surjective x
  obtain ⟨x, rfl⟩ := (e i).surjective x
  have h : ∀ x : HalfEdge (V i) (L i), halfEdgeEquiv V' L' ⟨i, e i x⟩ =
      (((halfEdgeEquiv V L).symm.trans (Equiv.sigmaCongrRight e)).trans (halfEdgeEquiv V' L'))
        (halfEdgeEquiv V L ⟨i, x⟩) := fun x => by simp
  rw [familyUnion_pair, Diagram.map_pair_apply, h, h, Diagram.map_pair_apply, familyUnion_pair]

variable [DecidableEq ι]

/-- Changing one graph of a family by a bijection `e` of its half-edges changes the disjoint union
by a bijection `f` that extends `e`. -/
theorem familyUnion_update_map (D : ∀ i, Diagram (V i) (L i)) (i : ι)
    (e : Equiv.Perm (HalfEdge (V i) (L i))) (f : Equiv.Perm (HalfEdge (Σ i, V i) (Σ i, L i)))
    (hf : ∀ x, f (halfEdgeEquiv V L ⟨i, x⟩) = halfEdgeEquiv V L ⟨i, e x⟩)
    (hf' : ∀ j, j ≠ i → ∀ x, f (halfEdgeEquiv V L ⟨j, x⟩) = halfEdgeEquiv V L ⟨j, x⟩) :
    familyUnion (update D i ((D i).map e)) = (familyUnion D).map f := by
  have h : update D i ((D i).map e) =
      fun j => (D j).map (update (fun j => Equiv.refl (HalfEdge (V j) (L j))) i e j) := by
    funext j
    obtain rfl | hj := eq_or_ne j i
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj, Diagram.map_refl]
  rw [h, familyUnion_map]
  congr 1
  ext x : 1
  obtain ⟨⟨j, x⟩, rfl⟩ := (halfEdgeEquiv V L).surjective x
  obtain rfl | hj := eq_or_ne j i
  · simp [hf]
  · simp [hf' j hj, update_of_ne hj]

/-! ### The relations -/

section Relations

/-- A renaming of the vertices of one graph is a renaming of the vertices of the disjoint union. -/
theorem familyUnion_update_relabel (D : ∀ i, Diagram (V i) (L i)) (i : ι) (e : Equiv.Perm (V i)) :
    familyUnion (update D i ((D i).relabel e)) =
      (familyUnion D).relabel (Equiv.sigmaCongrRight
        (update (fun j => Equiv.refl (V j)) i e)) := by
  refine familyUnion_update_map D i _ _ (fun x => ?_) fun j hj x => ?_
  · rcases x with ⟨v, k⟩ | l <;> simp [halfEdgeEquiv]
  · rcases x with ⟨v, k⟩ | l <;> simp [halfEdgeEquiv, update_of_ne hj]

/-- Exchanging two half-edges of one graph exchanges them in the disjoint union. -/
theorem familyUnion_update_swap [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (L i)]
    (D : ∀ i, Diagram (V i) (L i)) (i : ι) (a b : HalfEdge (V i) (L i)) :
    familyUnion (update D i ((D i).conj (Equiv.swap a b))) =
      (familyUnion D).conj
        (Equiv.swap (halfEdgeEquiv V L ⟨i, a⟩) (halfEdgeEquiv V L ⟨i, b⟩)) := by
  refine familyUnion_update_map D i _ _ (fun x => ?_) fun j hj x => ?_
  · exact (Function.Injective.swap_apply
      ((halfEdgeEquiv V L).injective.comp sigma_mk_injective) a b x)
  · refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      exact fun h => hj (congrArg Sigma.fst ((halfEdgeEquiv V L).injective h))

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, DecidableEq (L i)]

/-- The class of a disjoint union respects the relations in each graph of the family. -/
theorem span_relators_le_ker (g : ∀ i, Gen (L i)) (i : ι) :
    Submodule.span R (relators R (L i)) ≤ LinearMap.ker (Finsupp.linearCombination R
      fun k : Gen (L i) => (familyUnion fun j => (update g i k j).2).cls R) := by
  let F (g : ∀ i, Gen (L i)) (k : Gen (L i)) := (familyUnion fun j => (update g i k j).2).cls R
  -- the graphs of the family other than the graph number `i` keep their vertices
  have key : ∀ (g : ∀ i, Gen (L i)) (D : Diagram (Fin (g i).1) (L i)),
      F g ⟨(g i).1, D⟩ = (familyUnion (update (fun j => (g j).2) i D)).cls R := by
    intro g D
    have h : update g i ⟨(g i).1, D⟩ = fun j => ⟨(g j).1, update (fun j => (g j).2) i D j⟩ := by
      funext j
      obtain rfl | hj := eq_or_ne j i
      · rw [update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj]
    exact congrArg (fun h : ∀ i, Gen (L i) => (familyUnion fun j => (h j).2).cls R) h
  have main : ∀ (n : ℕ) (D : Diagram (Fin n) (L i)), ∃ g' : ∀ i, Gen (L i), g' i = ⟨n, D⟩ ∧
      F g = F g' :=
    fun n D => ⟨update g i ⟨n, D⟩, update_self .., funext fun k =>
      congrArg (fun h : ∀ i, Gen (L i) => (familyUnion fun j => (h j).2).cls R)
        (update_idem ..).symm⟩
  refine Submodule.span_le.2 ?_
  change relators R (L i) ⊆ LinearMap.ker (Finsupp.linearCombination R (F g))
  rintro x ((⟨n, D, e, rfl⟩ | ⟨n, D, v, a, b, hab, rfl⟩) | ⟨n, D, v, w, hvw, h, rfl⟩) <;>
    obtain ⟨g, hg, hu⟩ := main n D <;>
    obtain rfl : n = (g i).1 := (congrArg Sigma.fst hg).symm <;>
    obtain rfl : D = (g i).2 := (eq_of_heq (Sigma.ext_iff.1 hg).2).symm <;>
    rw [hu] <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul]
  · rw [key, key, familyUnion_update_relabel, Diagram.cls_relabel, update_eq_self, sub_self]
  · rw [key, key, familyUnion_update_swap, update_eq_self, ← eq_neg_iff_add_eq_zero]
    exact Diagram.cls_swap_slots _ (⟨i, v⟩ : Σ i, Fin (g i).1) hab
  · rw [key, key, key, familyUnion_update_swap, familyUnion_update_swap, update_eq_self, sub_sub,
      sub_eq_zero]
    refine Diagram.cls_ihx _ (v := (⟨i, v⟩ : Σ i, Fin (g i).1)) (w := ⟨i, w⟩)
      (fun h => hvw (eq_of_heq (Sigma.mk.inj h).2)) ?_
    exact (familyUnion_pair (fun j => (g j).2) i (.inl (v, 0))).trans (by rw [h]; rfl)

/-- The disjoint union of formal combinations of graphs is zero modulo AS and IHX if one of the
combinations is. -/
theorem ofBasis_familyUnion_eq_zero (x : ∀ i, Gen (L i) →₀ R) (i : ι)
    (hx : Space.mk R (x i) = 0) :
    MultilinearMap.ofBasis R (fun g : ∀ i, Gen (L i) => (familyUnion fun i => (g i).2).cls R) x =
      0 := by
  have hx' : x i ∈ Submodule.span R (relators R (L i)) := (Submodule.Quotient.mk_eq_zero _).1 hx
  exact MultilinearMap.ofBasis_eq_zero (fun g : ∀ i, Gen (L i) => (familyUnion fun i => (g i).2).cls R)
    i (Submodule.span R (relators R (L i))) (fun g => span_relators_le_ker R g i) x hx'

end Relations

end Published2.UniTrivalent
