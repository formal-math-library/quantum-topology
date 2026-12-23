/-
The order and the vertices of the Coxeter complex.
-/
import Canon.Lemmas.Links3.Coxeter.Parabolic
import Canon.Published3.Coxeter.CoxeterComplex

/-!
# The order and the vertices of the Coxeter complex

A coset `w W_T` of a standard parabolic subgroup contains `u W_U` when `U ⊆ T` and both are in the
same coset of `W_T`.  The vertices of the Coxeter complex are the cosets `w W_(S ∖ s)`, and two
different ones are adjacent when they meet.

## Main results

* `Published3.CoxeterComplex.coset_le_coset_iff`: the order.
* `Published3.CoxeterComplex.isAtom_iff`: the vertices.
* `Published3.CoxeterComplex.adj_vertex_iff`: the edges.
-/

open scoped Pointwise

namespace Published3.CoxeterComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The coset `w W_T` as a simplex of the Coxeter complex. -/
def coset (w : W) (T : Set B) : CoxeterComplex cs :=
  .toDual ⟨w • (cs.parabolicSubgroup T : Set W), w, T, rfl⟩

variable {cs} {w u : W} {T U : Set B} {s t : B}

/-- Every simplex is a coset. -/
theorem exists_eq_coset (C : CoxeterComplex cs) : ∃ w T, C = coset cs w T :=
  (OrderDual.ofDual C).2.imp fun _ => Exists.imp fun _ h => Subtype.ext h

/-- The elements of a coset. -/
theorem mem_coset_iff {g : W} :
    g ∈ elements (coset cs w T) ↔ w⁻¹ * g ∈ cs.parabolicSubgroup T :=
  Set.mem_smul_set_iff_inv_smul_mem

/-- **The order of the Coxeter complex.** -/
theorem coset_le_coset_iff :
    coset cs w T ≤ coset cs u U ↔ U ⊆ T ∧ w⁻¹ * u ∈ cs.parabolicSubgroup T := by
  constructor
  · intro h
    have h1 : ∀ g, u⁻¹ * g ∈ cs.parabolicSubgroup U → w⁻¹ * g ∈ cs.parabolicSubgroup T :=
      fun g hg => mem_coset_iff.1 (h (mem_coset_iff.2 hg))
    have h2 : w⁻¹ * u ∈ cs.parabolicSubgroup T := h1 u (by simp)
    refine ⟨fun s hs => (Coxeter.simple_mem_parabolicSubgroup_iff cs).1 ?_, h2⟩
    have h3 := h1 (u * cs.simple s) (by
      simpa using (Coxeter.simple_mem_parabolicSubgroup_iff cs).2 hs)
    simpa [mul_assoc] using mul_mem (inv_mem h2) h3
  · rintro ⟨h, hu⟩ g hg
    have h1 : u⁻¹ * g ∈ cs.parabolicSubgroup T :=
      Subgroup.closure_mono (Set.image_mono h) (mem_coset_iff.1 hg)
    exact mem_coset_iff.2 (by simpa [mul_assoc] using mul_mem hu h1)

/-- The cosets of the whole group are the empty simplex. -/
theorem coset_univ : coset cs w Set.univ = ⊥ :=
  le_bot_iff.1 fun g _ => mem_coset_iff.2 (by
    rw [CoxeterSystem.parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]
    exact Subgroup.mem_top _)

/-- The cosets of the proper standard parabolic subgroups are not empty simplices. -/
theorem coset_eq_bot_iff : coset cs w T = ⊥ ↔ T = Set.univ := by
  refine ⟨fun h => ?_, fun h => h ▸ coset_univ⟩
  rw [← coset_univ (w := w)] at h
  exact Set.univ_subset_iff.1 (coset_le_coset_iff.1 h.le).1

/-- The cosets of the subgroups `W_(S ∖ s)` are vertices. -/
theorem isAtom_coset : IsAtom (coset cs w {s}ᶜ) := by
  refine ⟨fun h => ?_, fun C hC => ?_⟩
  · exact (coset_eq_bot_iff.1 h ▸ Set.mem_univ s : s ∈ ({s}ᶜ : Set B)) rfl
  · obtain ⟨u, T, rfl⟩ := exists_eq_coset C
    obtain ⟨hT, hu⟩ := coset_le_coset_iff.1 hC.le
    rw [coset_eq_bot_iff]
    by_contra hne
    refine hC.not_ge (coset_le_coset_iff.2 ?_)
    have hs : s ∉ T := fun hs => hne (Set.eq_univ_of_forall fun t => by
      by_cases h : t = s
      · exact h ▸ hs
      · exact hT h)
    have h : T = {s}ᶜ := Set.Subset.antisymm (fun t ht h => hs (h ▸ ht)) hT
    exact ⟨h.le, by simpa [h] using inv_mem hu⟩

/-- **The vertices** of the Coxeter complex are the cosets of the subgroups `W_(S ∖ s)`. -/
theorem isAtom_iff {C : CoxeterComplex cs} : IsAtom C ↔ ∃ w s, C = coset cs w {s}ᶜ := by
  refine ⟨fun h => ?_, fun ⟨w, s, h⟩ => h ▸ isAtom_coset⟩
  obtain ⟨w, T, rfl⟩ := exists_eq_coset C
  obtain ⟨s, hs⟩ := (Set.ne_univ_iff_exists_notMem T).1 fun hT => h.1 (coset_eq_bot_iff.2 hT)
  have h1 : coset cs w {s}ᶜ ≤ coset cs w T :=
    coset_le_coset_iff.2 ⟨fun t ht e => hs (e ▸ ht), by simp⟩
  exact ⟨w, s, ((h.le_iff.1 h1).resolve_left isAtom_coset.1).symm⟩

variable (cs) in
/-- The vertex `w W_(S ∖ s)` of the Coxeter complex. -/
def vertex (w : W) (s : B) : {v : CoxeterComplex cs // IsAtom v} := ⟨coset cs w {s}ᶜ, isAtom_coset⟩

/-- Two cosets are the same vertex when they are cosets of the same subgroup and meet. -/
theorem vertex_eq_vertex_iff :
    vertex cs w s = vertex cs u t ↔ s = t ∧ w⁻¹ * u ∈ cs.parabolicSubgroup {s}ᶜ := by
  refine Subtype.ext_iff.trans ⟨fun h => ?_, fun ⟨h, hu⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := coset_le_coset_iff.1 h.le
    exact ⟨Set.singleton_subset_singleton.1 (Set.compl_subset_compl.1 h1), h2⟩
  · subst h
    exact le_antisymm (coset_le_coset_iff.2 ⟨subset_rfl, hu⟩)
      (coset_le_coset_iff.2 ⟨subset_rfl, by simpa using inv_mem hu⟩)

/-- **The edges** of the Coxeter complex: two different vertices are adjacent when they meet. -/
theorem adj_vertex_iff : (coxeterComplexGraph cs).Adj (vertex cs w s) (vertex cs u t) ↔ s ≠ t ∧
    ∃ g, w⁻¹ * g ∈ cs.parabolicSubgroup {s}ᶜ ∧ u⁻¹ * g ∈ cs.parabolicSubgroup {t}ᶜ := by
  constructor
  · rintro ⟨hne, σ, hw, hu⟩
    obtain ⟨g, T, rfl⟩ := exists_eq_coset σ
    have h1 := (coset_le_coset_iff.1 hw).2
    have h2 := (coset_le_coset_iff.1 hu).2
    refine ⟨fun h => hne (vertex_eq_vertex_iff.2 ⟨h, ?_⟩), g, h1, h2⟩
    subst h
    simpa [mul_assoc] using mul_mem h1 (inv_mem h2)
  · rintro ⟨hst, g, hw, hu⟩
    exact ⟨fun h => hst (vertex_eq_vertex_iff.1 h).1, coset cs g ∅,
      coset_le_coset_iff.2 ⟨Set.empty_subset _, hw⟩, coset_le_coset_iff.2 ⟨Set.empty_subset _, hu⟩⟩

end Published3.CoxeterComplex
