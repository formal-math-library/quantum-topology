import Canon.FoamCategories.MarkedWeb
import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.CombinatorialMap.OrbitCount

/-!
# The ends of the segments of a web as darts

The ends of the segments of a web are the darts of a combinatorial map. The web lies in a disc
exactly when some turn about its vertices, and about the further point at which its free ends meet,
has face potentials.

## Main results

* `FoamCat.MarkedWeb.isPlane_iff`
-/

open CombinatorialMapB

namespace FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col)

/-- A web has finitely many ends of segments. -/
instance finite_end : Finite W.End := by
  have : Finite (B ⊕ W.Inner) := by
    refine Set.finite_univ_iff.1 (((List.finite_toSet (List.ofFn W.outs).flatten).union
      (List.finite_toSet (List.ofFn W.ins).flatten)).subset fun s _ => ?_)
    rcases s with b | s
    · by_cases hb : Sum.inl b ∈ (List.ofFn W.ins).flatten
      · exact Or.inr hb
      · exact Or.inl ((W.boundary_mem b).2 hb)
    · exact Or.inl (W.inner_mem s).1
  infer_instance

/-- The ends at a vertex. -/
theorem mem_star {v : Fin W.numVertices} {e : W.End} :
    e ∈ W.star v ↔ e.2 = true ∧ e.1 ∈ W.outs v ∨ e.2 = false ∧ e.1 ∈ W.ins v := by
  obtain ⟨s, _ | _⟩ := e <;> simp [star]

/-- No end is listed twice at a vertex. -/
theorem nodup_star (v : Fin W.numVertices) : (W.star v).Nodup := by
  have h1 := (List.nodup_flatten.1 W.outs_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)
  have h2 := (List.nodup_flatten.1 W.ins_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)
  refine List.nodup_append.2 ⟨(List.nodup_reverse.2 h1).map fun s t h => (Prod.ext_iff.1 h).1,
    h2.map fun s t h => (Prod.ext_iff.1 h).1, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ h
  exact absurd (Prod.ext_iff.1 h).2 (by simp)

/-- An end lies at one vertex at most. -/
theorem eq_of_mem_star {v v' : Fin W.numVertices} {e : W.End} (h : e ∈ W.star v)
    (h' : e ∈ W.star v') : v = v' := by
  have key : ∀ f : Fin W.numVertices → List (B ⊕ W.Inner), (List.ofFn f).flatten.Nodup →
      e.1 ∈ f v → e.1 ∈ f v' → v = v' := by
    intro f hf h1 h2
    by_contra hne
    have h3 := List.pairwise_ofFn.1 (List.nodup_flatten.1 hf).2
    rcases lt_or_gt_of_ne hne with h4 | h4
    · exact h3 h4 h1 h2
    · exact h3 h4 h2 h1
  rw [mem_star] at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact key _ W.outs_nodup h2 h4
  · simp [h1] at h3
  · simp [h1] at h3
  · exact key _ W.ins_nodup h2 h4

/-- A turn about the vertices keeps the ends at a vertex. -/
theorem apply_mem_star {σ : Equiv.Perm W.End}
    (hσ : ∀ v, (W.star v).map σ = (W.star v).rotate 1) {v : Fin W.numVertices} {e : W.End} :
    σ e ∈ W.star v ↔ e ∈ W.star v := by
  rw [← List.mem_rotate (n := 1), ← hσ, List.mem_map_of_injective σ.injective]

/-- The ends at a vertex are a cycle of a turn about the vertices. -/
theorem sameCycle_iff_mem_star {σ : Equiv.Perm W.End}
    (hσ : ∀ v, (W.star v).map σ = (W.star v).rotate 1) {v : Fin W.numVertices} {e e' : W.End}
    (he : e ∈ W.star v) : σ.SameCycle e e' ↔ e' ∈ W.star v := by
  refine ⟨fun h => ?_, fun he' => ?_⟩
  · obtain ⟨n, rfl⟩ := h
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact (W.apply_mem_star hσ).2 ih
    | pred n ih =>
      rw [← W.apply_mem_star hσ, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
      exact ih
  · have key : ∀ i (hi : i < (W.star v).length), σ.SameCycle ((W.star v)[0]'(by omega))
        (W.star v)[i] := by
      intro i
      induction i with
      | zero => exact fun _ => Equiv.Perm.SameCycle.refl _ _
      | succ i ih =>
        intro hi
        have h1 : σ (W.star v)[i] = (W.star v)[i + 1] := by
          have h2 := List.getElem_of_eq (hσ v) (i := i) (by rw [List.length_map]; omega)
          rw [List.getElem_map, List.getElem_rotate] at h2
          rw [h2]
          congr 1
          exact Nat.mod_eq_of_lt hi
        rw [← h1]
        exact Equiv.Perm.sameCycle_apply_right.2 (ih (by omega))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    exact (key i hi).symm.trans (key j hj)

/-- The other end of a segment. -/
theorem flipEnd_apply (e : W.End) : W.flipEnd e = (e.1, !e.2) := rfl

/-- The other end of the other end of a segment is the end itself. -/
theorem flipEnd_flipEnd (e : W.End) : W.flipEnd (W.flipEnd e) = e := by
  simp [flipEnd_apply]

/-- The two ends of a segment are different. -/
theorem flipEnd_ne (e : W.End) : W.flipEnd e ≠ e := fun h => by
  have := (Prod.ext_iff.1 h).2
  simp [flipEnd_apply] at this

/-- The orbits of permutations are the classes of the relation that they generate. -/
theorem card_quot_eq_numOrbits {D : Type*} {S : Set (Equiv.Perm D)} {r : D → D → Prop}
    (hr : ∀ x y, r x y ↔ ∃ g ∈ S, g x = y) : Nat.card (Quot r) = numOrbits S := by
  refine Nat.card_congr (β := MulAction.orbitRel.Quotient (Subgroup.closure S) D)
    ⟨Quot.lift (fun x => Quotient.mk'' x) fun x y h => ?_,
      fun q => Quotient.liftOn' q (Quot.mk r) ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := (hr _ _).1 h
    exact (Quotient.sound' (s₁ := MulAction.orbitRel (Subgroup.closure S) D)
      ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩).symm
  · rintro _ y ⟨g, rfl⟩
    exact apply_closure_eq (f := Quot.mk r)
      (fun g hg d => (Quot.sound ((hr _ _).2 ⟨g, hg, rfl⟩)).symm) g.2 y
  · obtain ⟨x, rfl⟩ := Quot.exists_rep q
    rfl
  · exact Quotient.inductionOn' q fun x => rfl

/-- **Webs in the disc and face potentials.** -/
theorem isPlane_iff [Fintype W.End] : W.IsPlane ↔ ∃ σ : Equiv.Perm W.End,
    (∀ v, (W.star v).map σ = (W.star v).rotate 1) ∧
      (∀ x y, (∀ v, x ∉ W.star v) → (∀ v, y ∉ W.star v) → σ.SameCycle x y) ∧
        HasFacePotentials σ W.flipEnd := by
  classical
  refine exists_congr fun σ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [hasFacePotentials_iff_euler σ W.flipEnd W.flipEnd_flipEnd W.flipEnd_ne,
    card_quot_eq_numOrbits (S := {σ}) (by simp),
    card_quot_eq_numOrbits (S := {σ * W.flipEnd}) (by simp),
    card_quot_eq_numOrbits (S := {σ, W.flipEnd}) (by simp), ← numOrbits_prodCongr_boolNot]
  exact Iff.rfl

end FoamCat.MarkedWeb
