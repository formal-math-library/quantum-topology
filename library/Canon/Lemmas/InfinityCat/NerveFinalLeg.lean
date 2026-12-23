import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveSlice

/-!
# Colimit cocones on a diagram with a last vertex, in the nerve of a category

In the nerve of a category, a cocone on a diagram indexed by a simplicial set with a vertex to
which every vertex has an edge is a colimit cocone as soon as its leg at that vertex is an
isomorphism: a compatible family of morphisms out of the diagram is determined by its member
at that vertex.

* `InfinityCat.isColimitCocone_nerve_of_isIso_leg`: the statement.
* `InfinityCat.isIso_of_mk₁_eq_σ_zero`: a morphism whose edge of the nerve is degenerate is an
  isomorphism.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- In the nerve of a category, a cocone whose leg at a vertex `k₀` is an isomorphism, on a
diagram indexed by a simplicial set `K` every vertex of which has an edge to `k₀`, is a colimit
cocone. -/
theorem isColimitCocone_nerve_of_isIso_leg {D : Type (max u v)} [Category.{v} D]
    {K : SSet.{max u v}} {p : K ⟶ nerve D} (h : K ⊗ Δ[1] ⟶ nerve D) (hp : ι₀ ≫ h = p) {a : D}
    (hx : ι₁ ≫ h = const (nerveEquiv.symm a)) {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a}
    (hα : ∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
      (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k))
    (k₀ : K _⦋0⦌) (hiso : IsIso (α k₀)) (hk : ∀ k : K _⦋0⦌, Nonempty (Edge k k₀)) :
    IsColimitCocone h (nerveEquiv.symm a) := by
  have hcomp : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k := by
    obtain ⟨a', α', ha', hα', hcomp'⟩ := exists_legs_of_cocone h hp _ hx
    obtain rfl : a = a' := nerveEquiv.symm.injective ha'
    obtain rfl : α = α' := funext fun k => mk₁_injective ((hα k).symm.trans (hα' k))
    exact fun e => hcomp' e
  refine (isColimitCocone_nerve_iff_of_legs h hp hx hα).2 fun b β hβ => ?_
  refine ⟨inv (α k₀) ≫ β k₀, fun k => ?_, fun f hf => ?_⟩
  · obtain ⟨e⟩ := hk k
    rw [← hcomp e, Category.assoc, IsIso.hom_inv_id_assoc, hβ e]
  · rw [← hf k₀, IsIso.inv_hom_id_assoc]

/-- A morphism of a category whose edge of the nerve is degenerate is an isomorphism. -/
theorem isIso_of_mk₁_eq_σ_zero {D : Type u} [Category.{v} D] {a b : D} (f : a ⟶ b)
    (w : (nerve D) _⦋0⦌) (h : ComposableArrows.mk₁ f = (nerve D).σ 0 w) : IsIso f := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective w
  rw [σ_zero_nerveEquiv_symm] at h
  obtain ⟨rfl, rfl, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  rw [h3]
  infer_instance

end InfinityCat
