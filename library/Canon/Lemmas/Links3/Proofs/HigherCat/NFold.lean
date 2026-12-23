import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant

/-!
# n-uple and complete n-fold Segal spaces

`Canon.MultiSimplicialSpace.IsNUpleSegalSpace` asks for the Segal condition in each direction and
for levels that are Kan complexes. In `HigherCat.IsNUpleSegal` the second requirement is not
stated: it follows from the first as soon as there is a direction, so that the two notions agree
for `n ≥ 1`. The two notions of a complete n-fold Segal space agree for every `n`.

## Main results

* `Published3.Links.NFoldSegal.isNUpleSegalSpace_iff`
* `Published3.Links.NFoldSegal.isNUpleSegalSpace_iff_kanComplex`: the statement for every `n`.
* `Published3.Links.NFoldSegal.isCompleteNFoldSegalSpace_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3.Links.NFoldSegal

variable {n : ℕ}

/-- The first notion of an n-uple Segal space is the second one together with the requirement
that all levels are Kan complexes. -/
theorem isNUpleSegalSpace_iff_kanComplex (X : NUpleSimplicialSpace.{u} n) :
    Canon.MultiSimplicialSpace.IsNUpleSegalSpace X ↔
      IsNUpleSegal X ∧ ∀ k, SSet.KanComplex (X.obj k) :=
  ⟨fun h => ⟨Bridge.isNUpleSegal_of_canon h, h.isKan⟩,
    fun h => ⟨h.2, fun i k => Bridge.canon_isSegalSpace (h.1 i k)⟩⟩

/-- With at least one direction the levels of an n-uple Segal space are Kan complexes, being
levels of its slices. -/
theorem kanComplex_of_isNUpleSegal {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsNUpleSegal X)
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex (X.obj k) := by
  have e : (sliceFunctor 0 k.unop).obj (k.unop 0) = k.unop := by
    funext j
    simp only [sliceFunctor, Functor.pi'_obj]
    split_ifs with hj
    · exact congrArg k.unop hj.symm
    · rfl
  have := (h 0 k.unop).1 (k.unop 0).len
  rw [← op_unop k, ← e]
  exact this

/-- The two notions of an n-uple Segal space agree when there is at least one direction. -/
theorem isNUpleSegalSpace_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Canon.MultiSimplicialSpace.IsNUpleSegalSpace X ↔ IsNUpleSegal X :=
  (isNUpleSegalSpace_iff_kanComplex X).trans
    (and_iff_left_of_imp kanComplex_of_isNUpleSegal)

/-- The two notions of a complete n-fold Segal space agree. -/
theorem isCompleteNFoldSegalSpace_iff (X : NUpleSimplicialSpace.{u} n) :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace X ↔ IsCompleteNFoldSegal X :=
  ⟨Bridge.isCompleteNFoldSegal_of_canon, Bridge.canon_isCompleteNFoldSegalSpace⟩

end Published3.Links.NFoldSegal
