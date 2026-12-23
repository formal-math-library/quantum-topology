/-
The matrix of a bordism whose ends are numbered in another way.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed

/-!
# The numbering of the ends

The matrix of a bordism does not change if its ends are numbered in another way.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.of_reindex`
-/

open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The numbers of solutions on a bordism do not depend on the numbering of its ends. -/
theorem IsCount.of_reindex {o₀ : ∀ N : FloerSlice, N.datum.Signs} {X : Bordism N N'}
    {e : ι' ≃ ι} {e' : κ' ≃ κ} {r r' c} (h : IsCount o₀ (X.reindex e e') (r ∘ e) (r' ∘ e') c) :
    IsCount o₀ X r r' fun x y => c (fun i => x (e i)) fun k => y (e' k) := by
  obtain ⟨h₁, h₁', m, P, o, hm, ⟨R, hR, hs⟩, hP, ho, rfl⟩ := h
  set f := (e.sumCongr e').symm
  have h1 (k : ι ⊕ κ) :
      Sum.elim N N' k = Sum.elim (fun i => N (e i)) (fun k => N' (e' k)) (f k) := by
    rcases k with k | k
    · exact congrArg N (e.apply_symm_apply k).symm
    · exact congrArg N' (e'.apply_symm_apply k).symm
  obtain ⟨W, hW⟩ := m.ends.exists_isReindexed (N' := slice N N') (ε' := endSign ι κ) f
    (fun k => congrArg FloerSlice.datum (h1 k)) fun k => by rcases k with k | k <;> rfl
  have h2 {k j} (h : f k = j) : HEq (W.endAt k) (m.ends.endAt j) := h ▸ hW.endAt_heq k
  have h3 {α : Type} {N : α → FloerSlice} (x : ∀ i, (N i).Generator) {i j : α} (h : j = i) :
      HEq ((N i).classEquiv.symm (x i)) ((N j).classEquiv.symm (x j)) := by
    subst h
    rfl
  refine ⟨(e.injective_comp _).1 h₁, (e'.injective_comp _).1 h₁',
    { frame := m.frame
      bundle := m.bundle
      agreesAlong := m.agreesAlong
      ends := W
      exists_incoming := fun i => ?_
      exists_outgoing := fun k => ?_ }, P, hW.signs o, hm, ⟨R, hR, hW.isSlicedAfter hs⟩,
    hW.isRegularOver hP, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [eq_of_heq (h2 (k := .inl (e i)) (congrArg Sum.inl (e.symm_apply_apply i)))]
    exact m.exists_incoming i
  · obtain ⟨k, rfl⟩ := e'.surjective k
    rw [eq_of_heq (h2 (k := .inr (e' k)) (congrArg Sum.inr (e'.symm_apply_apply k)))]
    exact m.exists_outgoing k
  · refine hW.isCoherent (fun k => ?_) (fun k => ?_) (fun k => ?_) ho
    · rcases k with k | k
      · exact congrArg r (e.apply_symm_apply k).symm
      · exact congrArg r' (e'.apply_symm_apply k).symm
    · exact congr_arg_heq FloerSlice.degree (h1 k)
    · exact congr_arg_heq o₀ (h1 k)
  · funext x y
    refine congrArg Int.cast (hW.number_signs fun k => ?_).symm
    rcases k with k | k
    · exact h3 x (e.apply_symm_apply k)
    · exact h3 y (e'.apply_symm_apply k)

/-- **The matrix of a bordism** does not depend on the numbering of its ends. -/
theorem IsMatrix.of_reindex {o₀ : ∀ N : FloerSlice, N.datum.Signs} {X : Bordism N N'}
    {e : ι' ≃ ι} {e' : κ' ≃ κ} {r r' c}
    (h : IsMatrix o₀ (X.reindex e e') (r ∘ e) (r' ∘ e') c) :
    IsMatrix o₀ X r r' fun x y => c (fun i => x (e i)) fun k => y (e' k) := by
  obtain ⟨a, ha, c, hc, rfl⟩ := h
  exact ⟨a, ha, _, hc.of_reindex, rfl⟩

end FurtherProofs.InstantonKnot.Bordism
