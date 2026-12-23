/-
The numbers of a bordism whose ends are numbered in another way.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed

/-!
# The numbering of the ends

The numbers of solutions on a bordism do not change if its ends are numbered in another way.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.exists_isReindexed`: the ends of a model in the given
  order.
* `FurtherProofs.Orbifold.Bordism.IsCount.of_reindex`: the numbers of solutions.
-/

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {e : ι' ≃ ι} {e' : κ' ≃ κ}

/-- Data at the ends which agree in one numbering agree in the other one. -/
theorem heq_sumCongr_symm.{u} {β : ι ⊕ κ → Type u} {β' : ι' ⊕ κ' → Type u} {g : ∀ k, β k}
    {g' : ∀ k, β' k} (h : ∀ i, HEq (g' (.inl i)) (g (.inl (e i))))
    (h' : ∀ k, HEq (g' (.inr k)) (g (.inr (e' k)))) :
    ∀ k, HEq (g k) (g' ((e.sumCongr e').symm k))
  | .inl i => .symm <| (h (e.symm i)).trans <| by rw [e.apply_symm_apply]
  | .inr k => .symm <| (h' (e'.symm k)).trans <| by rw [e'.apply_symm_apply]

/-- The ends of a model of a bordism whose ends are numbered in another way, in the given order. -/
theorem Model.exists_isReindexed (m : (X.reindex e e').Model) :
    ∃ W : m.bundle.Ends (slice N N') (endSign ι κ), W.IsReindexed m.ends (e.sumCongr e').symm ∧
      (∀ i, ∃ r, ∀ p : ℝ × (N i).datum.Slice, p.1 < -r →
        (W.endAt (.inl i)).map p = X.incoming i p) ∧
      ∀ k, ∃ r, ∀ p : ℝ × (N' k).datum.Slice, r < p.1 →
        (W.endAt (.inr k)).map p = X.outgoing k p := by
  obtain ⟨W, hW⟩ := m.ends.exists_isReindexed (N' := slice N N') (ε' := endSign ι κ)
    (e.sumCongr e').symm
    (fun k => eq_of_heq (heq_sumCongr_symm (g := slice N N') (fun _ => .rfl) (fun _ => .rfl) k))
    fun k => by rcases k with k | k <;> rfl
  have h1 {k j} (h : (e.sumCongr e').symm k = j) : HEq (W.endAt k) (m.ends.endAt j) :=
    h ▸ hW.endAt_heq k
  refine ⟨W, hW, fun i => ?_, fun k => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [eq_of_heq (h1 (k := .inl (e i)) (congrArg Sum.inl (e.symm_apply_apply i)))]
    exact m.exists_incoming i
  · obtain ⟨k, rfl⟩ := e'.surjective k
    rw [eq_of_heq (h1 (k := .inr (e' k)) (congrArg Sum.inr (e'.symm_apply_apply k)))]
    exact m.exists_outgoing k

/-- The numbers of solutions on a bordism do not depend on the numbering of its ends. -/
theorem IsCount.of_reindex {r r' c} (h : IsCount (X.reindex e e') (r ∘ e) (r' ∘ e') c) :
    IsCount X r r' fun x y => c (fun i => x (e i)) fun k => y (e' k) := by
  obtain ⟨h₁, h₁', m, P, o, hm, ⟨R, hR, hs⟩, hP, ho, rfl⟩ := h
  obtain ⟨W, hW, h1, h2⟩ := m.exists_isReindexed
  exact ⟨(e.injective_comp _).1 h₁, (e'.injective_comp _).1 h₁',
    { frame := m.frame
      bundle := m.bundle
      agreesAlong := m.agreesAlong
      ends := W
      exists_incoming := h1
      exists_outgoing := h2 }, P, hW.signs o, hm, ⟨R, hR, hW.isSlicedAfter hs⟩,
    hW.isRegularOver hP,
    hW.isCoherent (fun k => eq_of_heq (heq_sumCongr_symm (fun _ => .rfl) (fun _ => .rfl) k))
      (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl)
      (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl) ho,
    funext fun x => funext fun y =>
      (hW.number_signs (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl)).symm⟩

end FurtherProofs.Orbifold.Bordism
