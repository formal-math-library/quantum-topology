/-
Equality by graphical calculus in bordisms.
-/
import Canon.Lemmas.Bordism.Equiv
import Canon.FurtherTheorems.GeneralisedOrbifolds.Calculus

/-!
# Equality by graphical calculus in bordisms

* `FurtherTheorems.GeneralisedOrbifolds.isEqualInCalculus_equivalence`: it is an equivalence relation.
* `FurtherTheorems.GeneralisedOrbifolds.isEqualInCalculus_of_isDiffeomorphic`: diffeomorphic bordisms
  with graphs are equal.
-/

open CategoryTheory DGGPR

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type*} [CommRing k] {V : Type*} [Category* V] [Preadditive V] [Linear k V]
  [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {S S' : DecoratedSurface V}

/-- Equality by graphical calculus is an equivalence relation. -/
theorem isEqualInCalculus_equivalence :
    Equivalence (IsEqualInCalculus k θ (S := S) (S' := S')) where
  refl M := ⟨.refl _, by rw [sub_self]; exact Submodule.zero_mem _⟩
  symm h := ⟨h.1.symm, by rw [← neg_sub]; exact Submodule.neg_mem _ h.2⟩
  trans h h' := ⟨h.1.trans h'.1, by
    rw [← sub_add_sub_cancel]
    exact Submodule.add_mem _ h.2 h'.2⟩

/-- Diffeomorphic bordisms with graphs are equal by graphical calculus. -/
theorem isEqualInCalculus_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') : IsEqualInCalculus k θ M M' := by
  obtain ⟨ψ, hψ, h'⟩ := h
  exact ⟨⟨ψ, hψ⟩, Submodule.subset_span (Or.inl ⟨M, M', ⟨ψ, hψ, h'⟩, rfl⟩)⟩

end FurtherTheorems.GeneralisedOrbifolds

end
