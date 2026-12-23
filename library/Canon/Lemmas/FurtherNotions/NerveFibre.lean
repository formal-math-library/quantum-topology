import Canon.InfinityCat.CoCartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Fibres of maps of nerves

The simplices of the nerve of a category `T` over an object `s` of the base form the nerve of the
fibre category.  So an edge lies over `s` only if it lies over the identity of `s`.

## Main results

* `FurtherNotions.NerveFibre.mem_fibre_iff`: a chain lies over `s` if its image is constant.
* `FurtherNotions.NerveFibre.exists_iso_fibre`: the fibre is the nerve of the fibre category.
* `FurtherNotions.NerveFibre.edge_mem_fibre_iff`: the edges of the fibre.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace FurtherNotions.NerveFibre

variable {T S : Type u} [Category.{v} T] [Category.{v} S]

/-- A degenerate simplex of a nerve is a constant chain. -/
theorem nerve_map_vertex (s : S) {n : ℕ} (φ : ⦋n⦌ ⟶ ⦋0⦌) :
    (nerve S).map φ.op (nerveEquiv.symm s) = ((Functor.const _).obj s : ComposableArrows S n) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

variable (p : T ⥤ S) (s : S)

/-- A chain lies in the fibre over `s` exactly when its image is constant at `s`. -/
theorem mem_fibre_iff {n : ℕ} (F : ComposableArrows T n) :
    F ∈ (fibre (nerveMap p) (nerveEquiv.symm s)).obj (op ⦋n⦌) ↔
      F ⋙ p = (Functor.const _).obj s := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans ⟨fun ⟨φ, hφ⟩ => ?_, fun h => ?_⟩
  · exact hφ.symm.trans (nerve_map_vertex _ φ)
  · exact ⟨SimplexCategory.const _ _ 0, (nerve_map_vertex _ _).trans h.symm⟩

/-- The simplices over `s` form the nerve of the fibre category over `s`. -/
theorem exists_iso_fibre : ∃ e : nerve (Functor.Fiber p s) ≅
    (fibre (nerveMap p) (nerveEquiv.symm s) : SSet.{max u v}),
      e.hom ≫ (fibre (nerveMap p) (nerveEquiv.symm s)).ι =
        nerveMap Functor.Fiber.fiberInclusion := by
  let i : Functor.Fiber p s ⥤ T := Functor.Fiber.fiberInclusion
  let φ : nerve (Functor.Fiber p s) ⟶
      (fibre (nerveMap p) (nerveEquiv.symm s) : SSet.{max u v}) :=
    Subcomplex.lift (nerveMap i) (by
      rintro ⟨n⟩ _ ⟨F, rfl⟩
      exact (mem_fibre_iff p s (n := n.len) _).2
        (congrArg (show ComposableArrows _ n.len from F).comp
          Functor.Fiber.fiberInclusion_comp_eq_const))
  have : IsIso φ := by
    refine (NatTrans.isIso_iff_isIso_app φ).2 fun ⟨n⟩ => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro F G h
      have h' : F ⋙ i = G ⋙ i := congrArg Subtype.val h
      refine CategoryTheory.Functor.ext
        (fun j => Functor.Fiber.fiberInclusion_obj_inj (Functor.congr_obj h' j))
        fun j l f => Functor.Fiber.hom_ext ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h' f
    · rintro ⟨F, hF⟩
      exact ⟨Functor.Fiber.inducedFunctor ((mem_fibre_iff p s (n := n.len) F).1 hF),
        Subtype.ext rfl⟩
  exact ⟨asIso φ, rfl⟩

/-- A map of `T` is an edge of the fibre over `s` exactly when it lies over the identity of `s`. -/
theorem edge_mem_fibre_iff {A B : T} (f : A ⟶ B) :
    ComposableArrows.mk₁ f ∈ (fibre (nerveMap p) (nerveEquiv.symm s)).obj (op ⦋1⦌) ↔
      p.IsHomLift (𝟙 s) f := by
  refine (mem_fibre_iff p s _).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact IsHomLift.of_fac' p (𝟙 s) f (Functor.congr_obj h 0) (Functor.congr_obj h 1)
      (Functor.congr_hom h (homOfLE (zero_le_one' (Fin 2))))
  · have hA := IsHomLift.domain_eq p (𝟙 s) f
    have hB := IsHomLift.codomain_eq p (𝟙 s) f
    have hf := IsHomLift.fac' p (𝟙 s) f
    exact ComposableArrows.ext₁ hA hB hf

end FurtherNotions.NerveFibre
