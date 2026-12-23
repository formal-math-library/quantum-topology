import Canon.DefectTQFT.FusionStateSum

/-!
# The labels of a coloured complex are flat

In the state sum of a graded fusion category every edge has a label, and it is coloured by a simple
object of this degree.  There are colourings only for flat labels, and a colouring restricts to one
of a subcomplex only if the labels do.

* `FurtherNotions.label_mul_of_colouring`, `FurtherNotions.label_eq_of_restricts`
-/

open CategoryTheory MonoidalCategory DefectTQFT
open FurtherTheory (IsGradedColours)

universe u v u₁ v' w'

namespace FurtherNotions

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {G : Type v'} [Group G] {J : Type w'} {S : J → {X : C // IsSimpleObject k X}}
  {I : G → Finset J} {V U : Type} [LinearOrder V] [LinearOrder U]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U} {ℓ : K.OrdEdge → G}
  {ℓ' : L.OrdEdge → G}

/-- A colouring has flat labels: on a triangle `i < j < l` the label of `il` is that of `jl` times
that of `ij`. -/
theorem label_mul_of_colouring (h : IsGradedColours k S I)
    (c : Colouring k S K fun e => I (ℓ e)) (t : K.OrdTriangle) :
    ℓ t.edge1 = ℓ t.edge0 * ℓ t.edge2 := by
  obtain ⟨-, -, γ, hγ⟩ := h
  by_contra hne
  have hdeg : ∀ e, γ.component (ℓ e) (S (c.1 e).1) := fun e => (hγ _ _).1 (c.1 e).2
  have : Subsingleton ((StateSum.categoryModel k C).H (S (c.1 t.edge0).1) (S (c.1 t.edge1).1)
      (S (c.1 t.edge2).1)) := subsingleton_of_forall_eq 0
    (γ.eq_zero_of_ne hne (hdeg _) (γ.tensor_mem (hdeg _) (hdeg _)))
  exact (Fin.pos (c.2 t)).ne' Module.finrank_zero_of_subsingleton

/-- A colouring and its restriction have the same labels. -/
theorem label_eq_of_restricts (h : IsGradedColours k S I) {ι : U → V}
    {c : Colouring k S K fun e => I (ℓ e)} {c' : Colouring k S L fun e => I (ℓ' e)}
    (hc : Restricts ι c c') {e : L.OrdEdge} {d : K.OrdEdge} (hd : d.1 = (ι e.1.1, ι e.1.2)) :
    ℓ d = ℓ' e := by
  obtain ⟨-, -, γ, hγ⟩ := h
  by_contra hne
  have h1 : 𝟙 (S (c.1 d).1 : C) = 0 := γ.eq_zero_of_ne hne ((hγ _ _).1 (c.1 d).2)
    ((hγ _ _).1 (by rw [hc.1 e d hd]; exact (c'.1 e).2)) _
  exact one_ne_zero ((S (c.1 d).1).2.1 (by
    rw [map_one, map_zero]
    exact h1) : (1 : k) = 0)

end FurtherNotions
