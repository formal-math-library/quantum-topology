import Canon.Lemmas.InfinityCat.NerveSlice
import Mathlib.CategoryTheory.Groupoid

/-!
# Colimit cocones with invertible legs in the nerve of a category

In the nerve of a category, a cocone all of whose legs are isomorphisms, on a diagram indexed
by a simplicial set with a vertex from which every vertex receives an edge, is a colimit
cocone: a compatible family of morphisms out of the diagram is determined by its member at
that vertex.  In the nerve of a groupoid this applies to every cocone.

* `InfinityCat.isColimitCocone_nerve_of_isIso_legs`: the statement for a cocone with
  invertible legs.
* `InfinityCat.isColimitCocone_nerve_of_isGroupoid`: the statement for the nerve of a
  groupoid.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- In the nerve of a category, a cocone all of whose legs are isomorphisms, on a diagram
indexed by a simplicial set `K` with a vertex `k₀` from which every vertex of `K` receives an
edge, is a colimit cocone. -/
theorem isColimitCocone_nerve_of_isIso_legs {D : Type (max u v)} [Category.{v} D]
    {K : SSet.{max u v}} {p : K ⟶ nerve D} (h : K ⊗ Δ[1] ⟶ nerve D) (hp : ι₀ ≫ h = p) {a : D}
    (hx : ι₁ ≫ h = const (nerveEquiv.symm a)) {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a}
    (hα : ∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
      (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k))
    (hiso : ∀ k, IsIso (α k)) (k₀ : K _⦋0⦌) (hk : ∀ k : K _⦋0⦌, Nonempty (Edge k₀ k)) :
    IsColimitCocone h (nerveEquiv.symm a) := by
  have hcomp : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k := by
    obtain ⟨a', α', ha', hα', hcomp'⟩ := exists_legs_of_cocone h hp _ hx
    obtain rfl : a = a' := nerveEquiv.symm.injective ha'
    obtain rfl : α = α' := funext fun k => mk₁_injective ((hα k).symm.trans (hα' k))
    exact fun e => hcomp' e
  refine (isColimitCocone_nerve_iff_of_legs h hp hx hα).2 fun b β hβ => ?_
  have := hiso k₀
  refine ⟨inv (α k₀) ≫ β k₀, fun k => ?_, fun f hf => ?_⟩
  · obtain ⟨e⟩ := hk k
    have := hiso k
    have h1 : nerve.homEquiv (e.map p) = α k₀ ≫ inv (α k) := by
      rw [← hcomp e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← hβ e, h1, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
  · rw [← hf k₀, IsIso.inv_hom_id_assoc]

/-- In the nerve of a groupoid, every cocone on a diagram indexed by a simplicial set `K` with
a vertex `k₀` from which every vertex of `K` receives an edge is a colimit cocone. -/
theorem isColimitCocone_nerve_of_isGroupoid {D : Type (max u v)} [Category.{v} D]
    [IsGroupoid D] {K : SSet.{max u v}} (h : K ⊗ Δ[1] ⟶ nerve D) (x : (nerve D) _⦋0⦌)
    (hx : ι₁ ≫ h = const x) (k₀ : K _⦋0⦌) (hk : ∀ k : K _⦋0⦌, Nonempty (Edge k₀ k)) :
    IsColimitCocone h x := by
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone h rfl x hx
  subst ha
  exact isColimitCocone_nerve_of_isIso_legs h rfl hx hα (fun _ => inferInstance) k₀ hk

end InfinityCat
