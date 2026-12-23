import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Families on correspondences over tuples without positions

Over a tuple without positions a chain has no parts, so the fibre of a family on correspondences
there is a point.

## Main results

* `LanglandsTheory.subsingleton_fibre_correspondenceFamily`
* `LanglandsTheory.nonempty_fibre_correspondenceFamily`
* `LanglandsTheory.hom_ext_of_card_eq_zero`, `LanglandsTheory.exists_proj_eq_of_card_eq_zero`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- A chain of tuples without positions has no parts. -/
theorem isEmpty_partPoints {n : ℕ} {σ : ComposableArrows O n}
    (h : ∀ i, (π.obj (σ.obj i)).card = 0) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((partPoints ω σ).obj d) := by
  refine ⟨fun a => ?_⟩
  let x : SubOperation π σ :=
    ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d a).obj 0
  exact Fin.elim0 (Fin.cast (h x.last) x.root)

/-- Over a tuple without positions the fibre has at most one simplex of each degree. -/
theorem subsingleton_fibre_correspondenceFamily {X : O} (hX : (π.obj X).card = 0)
    (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X) :
      SSet.{w}).obj d) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
  obtain rfl : f = g := Subsingleton.elim _ _
  have hfst : x.1 = y.1 := hf.symm.trans hg
  have he : ∀ i, (π.obj (x.1.obj i)).card = 0 := fun i => by
    rw [show x.1 = (nerve O).map f.op (nerveEquiv.symm X) from hf.symm]
    exact hX
  refine CorrespondenceSimplex.ext ω β p hfst ?_
  ext d' a
  exact ((isEmpty_partPoints ω he d').false a).elim

/-- Over a tuple without positions the fibre has a simplex of each degree. -/
theorem nonempty_fibre_correspondenceFamily {X : O} (hX : (π.obj X).card = 0)
    (d : SimplexCategoryᵒᵖ) :
    Nonempty ((fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X) :
      SSet.{w}).obj d) := by
  have h : ∀ i, (π.obj ((nerveEquiv.symm X : ComposableArrows O 0).obj i)).card = 0 := fun _ => hX
  let s : partPoints ω (nerveEquiv.symm X : ComposableArrows O 0) ⟶ E :=
    { app := fun d => ↾fun a => ((isEmpty_partPoints ω h d).false a).elim
      naturality := fun d _ _ =>
        ConcreteCategory.hom_ext _ _ fun a => ((isEmpty_partPoints ω h d).false a).elim }
  have hs : IsCorrespondenceSection ω β p (nerveEquiv.symm X) s := by
    refine ⟨?_, fun a => ((isEmpty_partPoints ω h _).false a).elim⟩
    ext d' a <;> exact ((isEmpty_partPoints ω h d').false a).elim
  let v : (fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X) : SSet.{w}) _⦋0⦌ :=
    ⟨⟨nerveEquiv.symm X, s, hs⟩, mem_fibre_of_app_eq (𝟙 _) (by simp; rfl)⟩
  exact ⟨(fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X) : SSet.{w}).map
    ((SimplexCategory.isTerminalZero.from d.unop).op) v⟩

/-- Maps to the family over a tuple without positions are equal. -/
theorem hom_ext_of_card_eq_zero {K : SSet.{w}} {X : O} (hX : (π.obj X).card = 0)
    {f g : K ⟶ correspondenceFamily ω β p}
    (hf : f ≫ correspondenceFamily.proj ω β p = SSet.const (ComposableArrows.mk₀ X))
    (hg : g ≫ correspondenceFamily.proj ω β p = SSet.const (ComposableArrows.mk₀ X)) : f = g := by
  ext d z
  exact congrArg Subtype.val ((subsingleton_fibre_correspondenceFamily ω β p hX d).elim
    ⟨_, range_le_fibre _ _ _ hf d ⟨z, rfl⟩⟩ ⟨_, range_le_fibre _ _ _ hg d ⟨z, rfl⟩⟩)

/-- The family has a vertex over a tuple without positions. -/
theorem exists_proj_eq_of_card_eq_zero {X : O} (hX : (π.obj X).card = 0) :
    ∃ v : (correspondenceFamily ω β p) _⦋0⦌,
      (correspondenceFamily.proj ω β p).app _ v = ComposableArrows.mk₀ X :=
  let ⟨x⟩ := nonempty_fibre_correspondenceFamily ω β p hX (op ⦋0⦌)
  ⟨x.1, (vertex_mem_fibre_iff _ _ _).1 x.2⟩

end LanglandsTheory

end
