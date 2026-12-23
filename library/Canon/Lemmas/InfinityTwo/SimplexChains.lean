import Canon.CategoryTheory.InfinityTwo.Functor.Replacement

/-!
# Chains of simplices

A chain in the category of simplices of a simplicial set is determined by its operators and its
first simplex.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.chainFrom`: the chain over given operators that starts at a given
  simplex.
* `AdditionalLemmas.InfinityTwo.simplexChain_ext`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace AdditionalLemmas.InfinityTwo

variable {K L : SSet.{u}} {d : ℕ}

/-- The chain of simplices of `K` that lies over a chain of operators and starts at a given
simplex. -/
def chainFrom (K : SSet.{u}) (τ : ComposableArrows SimplexCategoryᵒᵖ d) (a : K.obj (τ.obj 0)) :
    ComposableArrows K.Elements d where
  obj i := ⟨τ.obj i, K.map (τ.map (homOfLE (Fin.zero_le i))) a⟩
  map {i j} f := ⟨τ.map f, by
    rw [← Functor.map_comp_apply, ← τ.map_comp]
    rfl⟩
  map_id i := Subtype.ext (τ.map_id i)
  map_comp f g := Subtype.ext (τ.map_comp f g)

/-- The chain starts at the given simplex. -/
theorem chainFrom_obj_zero (τ : ComposableArrows SimplexCategoryᵒᵖ d) (a : K.obj (τ.obj 0)) :
    (chainFrom K τ a).obj 0 = ⟨τ.obj 0, a⟩ :=
  congrArg (Sigma.mk (τ.obj 0)) ((congrArg (K.map · a) (τ.map_id 0)).trans (K.map_id_apply _ a))

/-- The underlying operator of an identification of simplices. -/
theorem elements_eqToHom_val {x y : K.Elements} (h : x = y) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

/-- A chain of simplices is determined by its operators and its first simplex. -/
theorem eq_chainFrom (s : ComposableArrows K.Elements d) :
    s = chainFrom K (s ⋙ CategoryOfElements.π K) (s.obj 0).2 := by
  have h (i) : s.obj i = (chainFrom K (s ⋙ CategoryOfElements.π K) (s.obj 0).2).obj i :=
    congrArg (Sigma.mk (s.obj i).1) (s.map (homOfLE (Fin.zero_le i))).2.symm
  refine ComposableArrows.ext h fun i hi => CategoryOfElements.ext _ _ _ ?_
  have e₁ := elements_eqToHom_val (h ⟨i, by omega⟩)
  have e₂ := elements_eqToHom_val (h ⟨i + 1, by omega⟩).symm
  have e₃ : (s.map' i (i + 1)).val = 𝟙 _ ≫ (s.map' i (i + 1)).val ≫ 𝟙 _ := by simp
  exact e₃.trans (congrArg₂ (fun a b => a ≫ (s.map' i (i + 1)).val ≫ b) e₁ e₂).symm

/-- Chains of simplices with the same operators and the same first simplex are equal. -/
theorem simplexChain_ext {s t : ComposableArrows K.Elements d}
    (h : s ⋙ CategoryOfElements.π K = t ⋙ CategoryOfElements.π K) (h₀ : s.obj 0 = t.obj 0) :
    s = t := by
  have key : ∀ {τ τ' : ComposableArrows SimplexCategoryᵒᵖ d} (_ : τ = τ') {a : K.obj (τ.obj 0)}
      {a' : K.obj (τ'.obj 0)}, (⟨τ.obj 0, a⟩ : K.Elements) = ⟨τ'.obj 0, a'⟩ →
        chainFrom K τ a = chainFrom K τ' a' := by
    rintro τ _ rfl a a' ha
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj ha).2
    rfl
  rw [eq_chainFrom s, eq_chainFrom t]
  exact key h h₀

end AdditionalLemmas.InfinityTwo
