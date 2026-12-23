import Canon.Lemmas.HigherCat.LiftablePart
import Canon.Lemmas.HigherCat.UnderlyingSegalComponents

/-!
# The part of an N-uple simplicial space that is globular in the first directions

The cells of an `N`-uple simplicial space whose faces in every direction `d < n` are joined by a
path to cells that are degenerate in the directions between `d` and `n` form a part with the same
underlying `N`-fold Segal space.

## Main definitions

* `HigherCat.flagDegeneracy n`: the degeneracies in the directions between some `d < n` and `n`, at
  the levels that are zero in direction `d`.

## Main results

* `HigherCat.isIso_underlyingSegal_map_liftablePartι`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace HigherCat

variable {N : ℕ}

/-- The maps between multi-indices that only change the entries between some `d < n` and `n`, if
the entry `d` of the target is zero. -/
def flagDegeneracy (n : ℕ) : MorphismProperty (Fin N → SimplexCategory)ᵒᵖ := fun _ K g =>
  ∃ d : Fin N, d.1 < n ∧ K.unop d = ⦋0⦌ ∧ ∀ e : Fin N, e < d ∨ n ≤ e.1 → IsIso (g.unop e)

variable {A : NUpleSimplicialSpace.{u} N} (hA : ∀ K, SSet.KanComplex (A.obj K)) (n : ℕ)

include hA

/-- The cells from the underlying `N`-fold Segal space are globular in the first directions. -/
theorem range_underlyingSegalCounit_subset (K : (Fin N → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    Set.range ((((underlyingSegalCounit N).app A).app K).app L) ⊆
      Set.range ((((liftablePartι (flagDegeneracy n)).app A).app K).app L) := by
  rintro - ⟨x, rfl⟩
  refine ⟨⟨_, fun i => ?_⟩, rfl⟩
  rintro M M' f g ⟨d, -, h₀, h₁⟩
  have hM : (freezeFunctor d M.unop).obj M.unop = M.unop := funext fun e => by
    rw [freezeFunctor_obj_apply]
    split_ifs with h h'
    exacts [rfl, h' ▸ h₀.symm, rfl]
  obtain ⟨y, hy⟩ := exists_mk_map_underlyingSegalCounit hA d (eqToHom hM ≫ f.unop)
    (vertex (n := L.unop) x i)
  -- the degeneracy in all directions after `d` factors through `g`
  have key (e : Fin N) : ∃ h, g.unop e ≫ h =
      (eqToHom hM.symm ≫ (freezeFunctor d M.unop).map (toZero M.unop)) e := by
    rcases lt_or_ge e d with he | he
    · have := h₁ e (.inl he)
      exact ⟨_, IsIso.hom_inv_id_assoc _ _⟩
    · have h : (freezeFunctor d M.unop).obj (zeroIndex N) e = ⦋0⦌ := by
        rw [freezeFunctor_obj_apply, if_neg he.not_gt, ite_self]
      have (K : SimplexCategory) : Unique (K ⟶ (freezeFunctor d M.unop).obj (zeroIndex N) e) :=
        h ▸ inferInstance
      exact ⟨default, Subsingleton.elim _ _⟩
  choose h hh using key
  have e : A.map (Quiver.Hom.op h) ≫ A.map g =
      A.map ((freezeFunctor d M.unop).map (toZero M.unop)).op ≫ A.map (eqToHom hM.symm).op := by
    rw [← A.map_comp, ← A.map_comp]
    exact congrArg (fun t : M.unop ⟶ _ => A.map t.op) (funext hh)
  have hy := congrArg (mapπ₀ (A.map (eqToHom hM.symm).op)) hy
  refine ⟨π₀.mk ((A.map (Quiver.Hom.op h)).app (op ⦋0⦌) y), ?_⟩
  rw [← mapπ₀_mk, ← mapπ₀_comp_apply, e, mapπ₀_comp_apply, mapπ₀_mk, ← hy, ← mapπ₀_mk,
    ← mapπ₀_comp_apply, ← A.map_comp, ← op_comp, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact congrArg (mapπ₀ (A.map f))
    (congrArg π₀.mk (NatTrans.naturality_apply (((underlyingSegalCounit N).app A).app K)
      (SimplexCategory.const ⦋0⦌ L.unop i).op x))

/-- **The part of an `N`-uple simplicial space that is globular in the first directions has the same
underlying `N`-fold Segal space.** -/
theorem isIso_underlyingSegal_map_liftablePartι :
    IsIso ((underlyingSegal N).map ((liftablePartι (flagDegeneracy n)).app A)) :=
  isIso_underlyingSegal_map N _ (isComponentwiseMono_liftablePartι _ A)
    (range_underlyingSegalCounit_subset hA n)

end HigherCat
