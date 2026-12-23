/-
Sections and maps over a base of simplicial sets: the notion of the proofs and the official one.
-/
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.ClassifyingFibration
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted

/-!
# Maps over a base and sections

`SSet.sectionSpace_o p q` is the simplicial set of the maps from `p : S ⟶ T` to `q : X ⟶ T` over
`T`.  The official `InfinityCat.sectionSpace q` is the simplicial set of the sections of `q`, that
is, the case `S = T`, `p = 𝟙 T`.  In that case the two are equal.  In general a map over `T` is the
same thing as a section of the base change of `q` along `p`, so that `SSet.sectionSpace_o p q` is
the official space of sections of the base change.

## Main results

* `Published2.Links.Quasicategory.sectionSpace_id`: the two are equal for `p = 𝟙 T`.
* `Published2.Links.Quasicategory.isIso_sectionSpaceMap`: for every `p` and `q` composition with the
  projection of the base change is an isomorphism from the official space of sections of the base
  change to the maps over `T`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace Published2.Links.Quasicategory

variable {S T X P : SSet.{u}}

/-- The vertex of the simplicial set of maps that a map gives is the official one. -/
theorem homVertex_eq (p : S ⟶ T) : SSet.homVertex_o p = InfinityCat.homVertexEquiv S T p :=
  (InfinityCat.homVertexEquiv_eq_yonedaEquiv p).symm

/-- A simplex lies in the image of a vertex if and only if it is the value of the constant map at
that vertex. -/
theorem mem_ofSimplex_zero_iff {Y Z : SSet.{u}} (v : Y _⦋0⦌) {m : SimplexCategoryᵒᵖ} (s : Y.obj m)
    (z : Z.obj m) :
    s ∈ (SSet.Subcomplex.ofSimplex v).obj m ↔ s = (SSet.const v : Z ⟶ Y).app m z := by
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff v s).trans ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨f, rfl⟩
  exact congrArg (fun g : m.unop ⟶ ⦋0⦌ ↦ Y.map g.op v) (Subsingleton.elim _ _)

/-- The simplicial set of the sections of a map in the sense of the proofs is the official one, for
every map of simplicial sets. -/
theorem sectionSpace_id (q : X ⟶ T) :
    SSet.sectionSpace_o (𝟙 T) q = InfinityCat.sectionSpace q := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun s ↦ ?_)
  refine Iff.trans ?_ (mem_ofSimplex_zero_iff _ _ s).symm
  rw [← homVertex_eq]
  rfl

/-- Composition with `f` takes the vertex of the identity to that of `f`. -/
theorem map_app_homVertex (p : S ⟶ T) :
    ((ihom S).map p).app _ (SSet.homVertex_o (𝟙 S)) = SSet.homVertex_o p := by
  rw [SSet.homVertex_o, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.comp_id]
  rfl

/-- Composition with `p` takes the constant simplex at the vertex of the identity to the one at the
vertex of `p`. -/
theorem map_app_const_homVertex (p : S ⟶ T) {Z : SSet.{u}} {m : SimplexCategoryᵒᵖ} (z : Z.obj m) :
    ((ihom S).map p).app m ((SSet.const (SSet.homVertex_o (𝟙 S)) : Z ⟶ _).app m z) =
      (SSet.const (SSet.homVertex_o p) : Z ⟶ _).app m z := by
  rw [← map_app_homVertex p, ← SSet.const_comp]
  rfl

/-- A simplex of maps is one of sections of `a` if and only if composition with `a` takes it to the
constant simplex at the identity. -/
theorem mem_sectionSpace_iff (a : P ⟶ S) {m : SimplexCategoryᵒᵖ} (s : ((ihom S).obj P).obj m) :
    s ∈ (InfinityCat.sectionSpace a).obj m ↔
      ((ihom S).map a).app m s = (SSet.const (SSet.homVertex_o (𝟙 S))).app m s := by
  rw [← sectionSpace_id]
  rfl

/-- Composition with a map of the total spaces takes the sections of `a : P ⟶ S` to maps over `T`
from `p : S ⟶ T` to `q : X ⟶ T`. -/
noncomputable def sectionSpaceMap {a : P ⟶ S} {b : P ⟶ X} {p : S ⟶ T} {q : X ⟶ T}
    (sq : CommSq a b p q) :
    (InfinityCat.sectionSpace a : SSet.{u}) ⟶ (SSet.sectionSpace_o p q : SSet.{u}) :=
  SSet.Subcomplex.lift ((InfinityCat.sectionSpace a).ι ≫ (ihom S).map b) (by
    rintro m - ⟨⟨s, hs⟩, rfl⟩
    change ((ihom S).map b ≫ (ihom S).map q).app m s = _
    rw [← Functor.map_comp, ← sq.w, Functor.map_comp]
    exact (congrArg (((ihom S).map p).app m) ((mem_sectionSpace_iff a s).1 hs)).trans
      (map_app_const_homVertex p s))

/-- If `a : P ⟶ S` is the base change of `q : X ⟶ T` along `p : S ⟶ T`, then the maps over `T` from
`p` to `q`, in the sense of the proofs, are the official sections of `a`: composition with the map
`P ⟶ X` is an isomorphism of simplicial sets. -/
theorem isIso_sectionSpaceMap {a : P ⟶ S} {b : P ⟶ X} {p : S ⟶ T} {q : X ⟶ T}
    (sq : IsPullback a b p q) : IsIso (sectionSpaceMap sq.toCommSq) := by
  have (m : SimplexCategoryᵒᵖ) : IsIso ((sectionSpaceMap sq.toCommSq).app m) := by
    obtain ⟨-, h₂, h₃⟩ := (Types.isPullback_iff _ _ _ _).1
      ((sq.map (ihom S)).map ((CategoryTheory.evaluation _ _).obj m))
    refine (isIso_iff_bijective _).2 ⟨fun s s' h ↦ Subtype.ext (h₂ _ _ ⟨?_, ?_⟩), fun t ↦ ?_⟩
    · exact ((mem_sectionSpace_iff a _).1 s.2).trans ((mem_sectionSpace_iff a _).1 s'.2).symm
    · exact congrArg Subtype.val h
    · obtain ⟨s, hs, hs'⟩ := h₃ ((SSet.const (SSet.homVertex_o (𝟙 S))).app m t.1) t.1
        ((map_app_const_homVertex p t.1).trans t.2.symm)
      exact ⟨⟨s, (mem_sectionSpace_iff a s).2 hs⟩, Subtype.ext hs'⟩
  exact NatIso.isIso_of_isIso_app _

end Published2.Links.Quasicategory
