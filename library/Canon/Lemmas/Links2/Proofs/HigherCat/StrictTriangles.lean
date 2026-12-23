/-
Strict triangles of a multi-simplicial space as chains through three objects.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace

/-!
# Strict triangles with given vertices

The space `HigherCat.triSpace x y z` of the triangles whose faces are morphisms between `x`, `y` and
`z` is the official space `Published3.SegalSpace.chainSpace X ![x, y, z]` of the chains through `x`,
`y` and `z` (`mem_triSubcomplex_iff`, `triSpaceIso`).  The isomorphism takes the three faces of a
triangle to the official restrictions (`triFace₂_homIso`, `triFace₀_homIso`, `triFace₁_homIso`).
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open Canon.MultiSimplicialSpace (slice homSubcomplex homι faceMap)

namespace Published2.Links.HigherCat

open Published3 Published3.Links.MappingSpace SegalSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The vertices of a face of a triangle, in the official slice. -/
theorem vertex_face (i : Fin 3) (l : Fin 2) {k : (Fin n → SimplexCategory)ᵒᵖ}
    {m : SimplexCategoryᵒᵖ} (σ : (((slice X).obj (op ⦋2⦌)).obj k).obj m) :
    ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op).app k).app m
        ((((sliceIso X).hom.app (op ⦋1⦌)).app k).app m (((faceMap X i).app k).app m σ)) =
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove l)).op).app k).app m
        ((((sliceIso X).hom.app (op ⦋2⦌)).app k).app m σ) := by
  have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove l) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ l ≫ SimplexCategory.δ i := by
    rw [SimplexCategory.const_comp]
    rfl
  rw [e, op_comp, X.curry.map_comp]
  exact congrArg (fun t => ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op).app k).app m
    ((t.app k).app m σ)) ((sliceIso X).hom.naturality (SimplexCategory.δ i).op)

/-- **A triangle has faces between `x`, `y` and `z` exactly if it is a chain through `x`, `y` and
`z`.** -/
theorem mem_triSubcomplex_iff (x y z : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {m : SimplexCategoryᵒᵖ} (σ : (((slice X).obj (op ⦋2⦌)).obj k).obj m) :
    σ ∈ (triSubcomplex x y z k.unop).obj m ↔
      (((sliceIso X).hom.app (op ⦋2⦌)).app k).app m σ ∈
        (chainSpace.level X ![x, y, z] k).obj m := by
  have h : σ ∈ (triSubcomplex x y z k.unop).obj m ↔
      ((faceMap X 2).app k).app m σ ∈ (homSubcomplex x y k.unop).obj m ∧
        ((faceMap X 0).app k).app m σ ∈ (homSubcomplex y z k.unop).obj m ∧
          ((faceMap X 1).app k).app m σ ∈ (homSubcomplex x z k.unop).obj m := Iff.rfl
  rw [h, mem_homSubcomplex_iff, mem_homSubcomplex_iff, mem_homSubcomplex_iff, mem_level_iff,
    mem_level_iff, mem_level_iff, mem_level_iff]
  simp only [vertex_face]
  refine ⟨fun ⟨h₂, h₀, _⟩ i => ?_, fun H => ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩⟩
  · fin_cases i
    exacts [h₂ 0, h₂ 1, h₀ 1]
  · fin_cases i
    exacts [H 0, H 1]
  · fin_cases i
    exacts [H 1, H 2]
  · fin_cases i
    exacts [H 0, H 2]

/-- **The space of the triangles whose faces are morphisms between `x`, `y` and `z` is the official
space of the chains through `x`, `y` and `z`.** -/
def triSpaceIso (x y z : X.Obj) : triSpace x y z ≅ chainSpace X ![x, y, z] :=
  NatIso.ofComponents (fun k =>
    { hom := SSet.Subcomplex.lift ((triSubcomplex x y z k.unop).ι ≫
        ((sliceIso X).hom.app (op ⦋2⦌)).app k) (by
          rintro m _ ⟨σ, rfl⟩
          exact (mem_triSubcomplex_iff x y z k σ.1).1 σ.2)
      inv := SSet.Subcomplex.lift ((chainSpace.level X ![x, y, z] k).ι ≫
        ((sliceIso X).inv.app (op ⦋2⦌)).app k) (by
          rintro m _ ⟨σ, rfl⟩
          refine (mem_triSubcomplex_iff x y z k _).2 ?_
          exact (congrArg (· ∈ (chainSpace.level X ![x, y, z] k).obj m)
            (sliceIso_inv_hom_apply (op ⦋2⦌) k σ.1)).mpr σ.2)
      hom_inv_id := by
        ext m σ
        exact Subtype.ext (sliceIso_hom_inv_apply (op ⦋2⦌) k σ.1)
      inv_hom_id := by
        ext m σ
        exact Subtype.ext (sliceIso_inv_hom_apply (op ⦋2⦌) k σ.1) })
    fun f => by
      ext m σ
      exact Subtype.ext (congrArg (fun t => t.app m σ.1)
        (((sliceIso X).hom.app (op ⦋2⦌)).naturality f))

/-- The isomorphisms take a face of a triangle to the official restriction. -/
private theorem face_homIso {x y z a b : X.Obj} {i : Fin 3}
    (φ : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b)
    (hφ : φ ≫ homι a b = triι x y z ≫ faceMap X i)
    (h : ∀ l, ![x, y, z] ((SimplexCategory.δ i).toOrderHom l) = ![a, b] l) :
    (triSpaceIso x y z).hom ≫ chainSpace.restrict (SimplexCategory.δ i) h =
      φ ≫ (homIso a b).hom := by
  ext k m σ
  exact Subtype.ext (congrArg (fun t => (t.app k).app m σ) (triι_sliceIso_δ i a b (triι x y z) φ hφ))

/-- **The face of a triangle from its first vertex to its second is the official face `d₂`.** -/
theorem triFace₂_homIso (x y z : X.Obj) :
    (triSpaceIso x y z).hom ≫ chainSpace.restrict (y := ![x, y]) (SimplexCategory.δ 2)
        (fun l => by fin_cases l <;> rfl) =
      triFace₂ x y z ≫ (homIso x y).hom :=
  face_homIso _ rfl _

/-- **The face of a triangle from its second vertex to its third is the official face `d₀`.** -/
theorem triFace₀_homIso (x y z : X.Obj) :
    (triSpaceIso x y z).hom ≫ chainSpace.restrict (y := ![y, z]) (SimplexCategory.δ 0)
        (fun l => by fin_cases l <;> rfl) =
      triFace₀ x y z ≫ (homIso y z).hom :=
  face_homIso _ rfl _

/-- **The face of a triangle from its first vertex to its third is the official face `d₁`.** -/
theorem triFace₁_homIso (x y z : X.Obj) :
    (triSpaceIso x y z).hom ≫ chainSpace.restrict (y := ![x, z]) (SimplexCategory.δ 1)
        (fun l => by fin_cases l <;> rfl) =
      triFace₁ x y z ≫ (homIso x z).hom :=
  face_homIso _ rfl _

end Published2.Links.HigherCat
