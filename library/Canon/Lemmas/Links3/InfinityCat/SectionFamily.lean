/-
Families of sections of a map of simplicial sets.
-/
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Families of sections

A map `H : K ⊗ T ⟶ X` over the projection to `K` is a family of sections of `q : X ⟶ K` with the
parameters `T`, that is a map from `T` to the simplicial set of sections.

* `Published3.sectionFamily H h`, `Published3.sectionFamily_eval`: the map, and its values at a
  vertex of `K`.
* `Published3.sectionVertex hs`: a section as a vertex of this simplicial set.
* `Published3.arrow_notMem_core`: the edge of the nerve of `{0 < 1}` is not invertible.
-/

noncomputable section

namespace Published3

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (curry uncurry)

variable {K T X : SSet.{u}} {q : X ⟶ K}

/-- A map over the projection to `K` consists of sections. -/
theorem range_curry_le_sectionSpace {H : K ⊗ T ⟶ X} (h : H ≫ q = fst K T) :
    Subcomplex.range (curry H) ≤ sectionSpace q := by
  rintro d _ ⟨t, rfl⟩
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨d.unop.const ⦋0⦌ 0, ?_⟩
  have e : curry H ≫ (ihom K).map q = SSet.const (homVertexEquiv K K (𝟙 K)) := by
    rw [← MonoidalClosed.curry_natural_right, h, CatTransfer.curry_fst_eq_const]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d) t).symm

/-- The family of sections of a map over the projection to `K`. -/
def sectionFamily (H : K ⊗ T ⟶ X) (h : H ≫ q = fst K T) : T ⟶ (sectionSpace q : SSet.{u}) :=
  Subcomplex.lift (curry H) (range_curry_le_sectionSpace h)

/-- The values of a family of sections at a vertex of `K`. -/
theorem sectionFamily_eval (H : K ⊗ T ⟶ X) (h : H ≫ q = fst K T) (k : K _⦋0⦌) :
    sectionFamily H h ≫ sectionSpace.eval q k = lift (SSet.const k) (𝟙 T) ≫ H := by
  rw [sectionSpace.eval, sectionFamily, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show uncurry (sectionSpace q).ι = K ◁ (sectionSpace q).ι ≫ uncurry (𝟙 _) from by
      rw [← MonoidalClosed.uncurry_natural_left, Category.comp_id],
    lift_whiskerLeft_assoc, Subcomplex.lift_ι,
    show lift (SSet.const k) (curry H) = lift (SSet.const k) (𝟙 T) ≫ K ◁ curry H from by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
    MonoidalClosed.uncurry_curry]

/-- A section as a vertex of the simplicial set of sections. -/
theorem homVertexEquiv_mem_sectionSpace {s : K ⟶ X} (hs : s ≫ q = 𝟙 K) :
    homVertexEquiv K X s ∈ (sectionSpace q).obj (op ⦋0⦌) := by
  show homVertexEquiv K K (s ≫ q) ∈ (Subcomplex.ofSimplex _).obj _
  rw [hs]
  exact Subcomplex.mem_ofSimplex_obj _

/-- A section is a vertex of the simplicial set of sections. -/
def sectionVertex {s : K ⟶ X} (hs : s ≫ q = 𝟙 K) : (sectionSpace q : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv K X s, homVertexEquiv_mem_sectionSpace hs⟩

/-- The edge from `0` to `1` in the nerve of the ordered set `{0 < 1}`. -/
def arrow : (nerve (Fin 2)) _⦋1⦌ :=
  (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge

/-- This edge is not in the core. -/
theorem arrow_notMem_core : arrow ∉ (core (nerve (Fin 2))).obj (op ⦋1⦌) := by
  intro h
  have h1 : IsInvertibleEdge (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) :=
    isInvertibleEdge_of_edge_eq (by rw [Edge.mk'_edge, op_id, Functor.map_id_apply]; rfl)
      (h (𝟙 ⦋1⦌))
  obtain ⟨g, -⟩ := h1
  obtain ⟨g', -⟩ := nerve.edgeMk_surjective g
  exact absurd (leOfHom g') (by decide)

/-- The vertices `0` and `1` as a family of sections of the map to the point. -/
def arrowFamily : nerve (Fin 2) ⟶ (sectionSpace (toUnit (nerve (Fin 2))) : SSet.{0}) :=
  sectionFamily (snd (𝟙_ SSet.{0}) (nerve (Fin 2))) (toUnit_unique _ _)

/-- Its values at the point are the vertices themselves. -/
theorem arrowFamily_eval (k : (𝟙_ SSet.{0}) _⦋0⦌) :
    arrowFamily ≫ sectionSpace.eval (toUnit (nerve (Fin 2))) k = 𝟙 _ := by
  rw [arrowFamily, sectionFamily_eval, lift_snd]

end Published3

end
