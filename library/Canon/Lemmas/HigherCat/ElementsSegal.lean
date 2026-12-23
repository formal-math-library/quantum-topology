import Canon.Lemmas.HigherCat.AlgUpleElements
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.StrictSegalGlue

/-!
# Functors on the opposite of `Δ¹` as complete 2-fold Segal spaces

A functor `F` from the opposite of `Δ¹` to sets has an underlying simplicial set, and levels
`([i], [j]) ↦ F([i])` that do not depend on the second index.  When the underlying simplicial
set, with discrete levels, is a complete Segal space, the levels form a complete 2-fold Segal
space.

## Main definitions and results

* `HigherCat.isCompleteSegalSpace_comp_discrete_of_forall_δ`: a criterion for completeness.
* `HigherCat.elementsNerve F`: the underlying simplicial set.
* `HigherCat.isStrictSegal_elementsNerve`: Segal's condition on the nose makes it strict Segal.
* `HigherCat.isCompleteNFoldSegal_elementsLevels_comp_discrete`: the levels form a complete
  2-fold Segal space.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat

/-- The simplicial space with discrete levels of a strict Segal simplicial set is a complete
Segal space as soon as a `2`-simplex whose middle face is degenerate has a degenerate last
face. -/
theorem isCompleteSegalSpace_comp_discrete_of_forall_δ (X : SSet.{u}) [X.IsStrictSegal]
    (h : ∀ t : X _⦋2⦌, (∃ v, X.σ 0 v = X.δ 1 t) → ∃ v, X.σ 0 v = X.δ 2 t) :
    IsCompleteSegalSpace (X ⋙ discrete) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible X).2
    ⟨inferInstance, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct X e).1 he
    obtain ⟨v, hv⟩ := h c.simplex ⟨_, (SSet.Edge.id_edge _).symm.trans c.d₁.symm⟩
    exact ⟨v, hv.trans c.d₂⟩
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate (X := X ⋙ discrete) v

/-- A constant simplicial set is strict Segal. -/
theorem isStrictSegal_const (T : Type u) :
    SSet.IsStrictSegal ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u}) :=
  isStrictSegal_of_existsUnique_glue fun _ y _ h => ⟨y, ⟨rfl, h⟩, fun x hx => show x = y from hx.1⟩

/-- The simplicial space with discrete levels of a constant simplicial set is a complete Segal
space. -/
theorem isCompleteSegalSpace_const_comp_discrete (T : Type u) :
    IsCompleteSegalSpace (((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u}) ⋙ discrete) :=
  (isCompleteSegalSpace_const_iff (discrete.obj T)).2 (discrete_kanComplex T)

variable (F : (DeltaN.{u} 1)ᵒᵖ ⥤ Type u)

/-- The simplicial set underlying a functor on the opposite of `Δ¹`. -/
def elementsNerve : SSet.{u} :=
  ((Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory) ⋙ DeltaN.lift.{u} 1).op ⋙ F

/-- With one index, inserting a simplex at the only place gives the multi-index of that
simplex. -/
theorem sliceFunctor_zero_one (I : Fin 1 → SimplexCategory) :
    sliceFunctor (0 : Fin 1) I = Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory := by
  refine Functor.pi_ext _ _ fun j => ?_
  show (if j = 0 then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (I j)) = _
  rw [if_pos (Subsingleton.elim j 0)]
  rfl

/-- Letting the first index of the levels of `F` vary gives the simplicial set underlying
`F`. -/
theorem slice_zero_elementsLevels (k : Fin 2 → SimplexCategory) :
    (sliceFunctor (0 : Fin 2) k).op ⋙ elementsLevels F = elementsNerve F := by
  show ((sliceFunctor (0 : Fin 1).castSucc k ⋙ initFunctor 1) ⋙ DeltaN.lift 1).op ⋙ F = _
  rw [sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_zero_one]
  rfl

/-- Letting the last index of the levels of `F` vary gives a constant simplicial set. -/
theorem slice_one_elementsLevels (k : Fin 2 → SimplexCategory) :
    (sliceFunctor (1 : Fin 2) k).op ⋙ elementsLevels F =
      (Functor.const _).obj (F.obj (op (DeltaN.of ((initFunctor 1).obj k)))) := by
  show ((sliceFunctor (Fin.last 1) k ⋙ initFunctor 1) ⋙ DeltaN.lift 1).op ⋙ F = _
  rw [sliceFunctor_last_comp_initFunctor]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  exact (F.map_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- If the maps induced by the cells identify every value of `F` with a product of copies of
its value at the corolla, then the simplicial set underlying `F` is strict Segal. -/
theorem isStrictSegal_elementsNerve
    (hF : ∀ I : Fin 1 → SimplexCategory, Function.Bijective
      fun (a : F.obj (op (DeltaN.of I))) (c : DeltaN.Cell I) =>
        F.map (DeltaN.cellHom I c).op a) :
    (elementsNerve F).IsStrictSegal := by
  refine ⟨fun l => ?_⟩
  cases l with
  | zero => exact spine_zero_bijective _
  | succ l =>
    have hc : ∀ c : DeltaN.Cell (fun _ : Fin 1 => ⦋l + 1⦌), c = fun _ => c 0 := fun c =>
      funext fun j => congrArg c (Subsingleton.elim j 0)
    constructor
    · intro x y hxy
      refine (hF fun _ => ⦋l + 1⦌).1 (funext fun c => ?_)
      rw [hc c]
      exact congrArg (fun p : SSet.Path (elementsNerve F) (l + 1) => p.arrow (c 0)) hxy
    · intro p
      obtain ⟨a, ha⟩ := (hF fun _ => ⦋l + 1⦌).2 fun c => p.arrow (c 0)
      exact ⟨a, SSet.Path.ext' fun i => congrFun ha fun _ => i⟩

/-- The degeneracy maps of the levels of a functor on the opposite of `Δ¹` behind an index `0`
are bijective: the levels do not depend on the last index. -/
theorem bijective_elementsLevels_map_freezeFunctor (i : Fin 2) (k l : Fin 2 → SimplexCategory) :
    Function.Bijective ((elementsLevels F).map ((freezeFunctor i k).map (toZero l)).op) := by
  have hiso : IsIso ((initFunctor 1).map ((freezeFunctor i k).map (toZero l))) := by
    refine (isIso_pi_iff _).2 fun j => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases i
    · exact inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    · exact inferInstanceAs (IsIso (𝟙 (k 0)))
  have : IsIso ((elementsLevels F).map ((freezeFunctor i k).map (toZero l)).op) :=
    inferInstanceAs (IsIso (F.map ((DeltaN.lift 1).map
      ((initFunctor 1).map ((freezeFunctor i k).map (toZero l)))).op))
  exact (isIso_iff_bijective _).1 this

variable {F} in
/-- Let `F` be a functor on the opposite of `Δ¹` whose underlying simplicial set, with discrete
levels, is a complete Segal space.  Then the levels of `F`, with discrete spaces, form a
complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_elementsLevels_comp_discrete
    (hc : IsCompleteSegalSpace (elementsNerve F ⋙ discrete)) :
    IsCompleteNFoldSegal (elementsLevels F ⋙ discrete) := by
  have hS : (elementsNerve F).IsStrictSegal :=
    ((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).1 hc).1
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_,
    bijective_elementsLevels_map_freezeFunctor F⟩, fun k => discrete_kanComplex _,
    fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_⟩
  · fin_cases i
    · exact (slice_zero_elementsLevels F k).symm ▸ hS
    · exact (slice_one_elementsLevels F k).symm ▸ isStrictSegal_const _
  · fin_cases i
    · exact (slice_zero_elementsLevels F (zeroAfter 0 k)).symm ▸ hc
    · exact (slice_one_elementsLevels F (zeroAfter 1 k)).symm ▸
        isCompleteSegalSpace_const_comp_discrete _

end HigherCat
