import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Contraction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Gluing

/-!
# The nerve of the 2-groupoid of braided fusion categories over super vector spaces

The nerve of the category of nondegenerate braided fusion categories over `sVect` and compatible
equivalences maps to the nerve of the 2-groupoid which also has the compatible isomorphisms.  This
map is a weak homotopy equivalence.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_ofStrings`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherFusion HigherFusion.SVectNondegenerate

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {q : SimplexCategoryᵒᵖ}
  (σ : PseudoSimplex k (Fin (q.unop.len + 1)))

/-- The strings of cones over a simplex are the strings joined to it. -/
def coneSlice : nerve (Cone σ) ⟶ slice (pseudoSimplices k) (ofStrings k) σ where
  app _ := ↾fun x => ⟨⟨(x ⋙ apex σ, (Gluing.ofCones x).join), rfl⟩, rfl⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    exact Gluing.join_ofJoin ((Gluing.ofCones x).join.reindex
      (Join.map θ.unop.toOrderHom (𝟙 q : q ⟶ q).unop.toOrderHom))

theorem bijective_coneSlice (p : SimplexCategoryᵒᵖ) : Function.Bijective ((coneSlice σ).app p) := by
  constructor
  · intro x x' h
    have key {c c' : Fin (p.unop.len + 1) ⥤ SVectNondegenerate k}
        (G : Gluing (PseudoSimplex.ofFunctor c) σ) (G' : Gluing (PseudoSimplex.ofFunctor c') σ)
        (hc : c = c') (hG : G.join = G'.join) : G.toCones = G'.toCones := by
      subst hc
      rw [Gluing.join_injective hG]
    exact key (Gluing.ofCones x) (Gluing.ofCones x') (congrArg (fun z => z.1.1.1) h)
      (congrArg (fun z => z.1.1.2) h)
  · rintro ⟨⟨⟨c, τ⟩, h⟩, h'⟩
    have key {α : PseudoSimplex k (Fin (p.unop.len + 1))}
        {β : PseudoSimplex k (Fin (q.unop.len + 1))} (G : Gluing α β)
        (hα : α = PseudoSimplex.ofFunctor c) (hβ : β = σ) :
        ∃ x : Fin (p.unop.len + 1) ⥤ Cone σ, x ⋙ apex σ = c ∧
          (Gluing.ofCones x).join = G.join := by
      subst hα hβ
      exact ⟨G.toCones, rfl, rfl⟩
    obtain ⟨x, hx, hx'⟩ := key (Gluing.ofJoin τ) h h'
    exact ⟨x, Subtype.ext (Subtype.ext (Prod.ext hx (hx'.trans (Gluing.join_ofJoin τ))))⟩

theorem isIso_coneSlice : IsIso (coneSlice σ) := by
  have (p : SimplexCategoryᵒᵖ) : IsIso ((coneSlice σ).app p) :=
    (isIso_iff_bijective _).2 (bijective_coneSlice σ p)
  exact NatIso.isIso_of_isIso_app _

variable (k) in
/-- The nerve of the category of nondegenerate braided fusion categories over `sVect` is weakly
equivalent to that of the 2-groupoid. -/
theorem isWeakEquivalence_ofStrings : IsWeakEquivalence (ofStrings k) :=
  isWeakEquivalence_of_join _ _ fun _ σ =>
    have := isIso_coneSlice σ
    (isWeakEquivalence_of_isIso (coneSlice σ)).of_comp_left
      (isWeakEquivalence_toUnit_nerve_cone Fin.zero_le)

end FurtherProofs.MultifusionClassification
