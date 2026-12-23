import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.Filtered.FunctorCommaColimit
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# The elements of an Ind-object are cofiltered

A representable presheaf has elements with an initial object, so every finite diagram in them has
a cone. The presheaves whose elements have filtered opposite are closed under small filtered
colimits, so they contain the Ind-category.

The colimits in the spaces enter through two hypotheses: small shapes have colimits in the spaces,
and the arrows from the point to the stages of a colimit cocone on a filtered shape account up
to weak equivalence for those to the apex, the point being compact.

See more: Lurie, *Higher topos theory*, Corollary 5.3.5.4.

## Main results

* `SSet.isCardinalFiltered_op_of_isHomInitial`: initial objects give filtered opposites.
* `SSet.presheaves.isCardinalFiltered_elements_op_of_mem_indCategory`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

/-- The opposite of a quasicategory with an initial object is filtered. -/
theorem isCardinalFiltered_op_of_isHomInitial {L : SSet.{u}} [Quasicategory L] {v : L _⦋0⦌}
    (hv : IsHomInitial L v) : IsCardinalFiltered.{w} Cardinal.aleph0 L.op := by
  obtain ⟨H, hH₀, hH₁, -⟩ :=
    (InfinityCat.isStronglyInitial_of_isHomInitial hv).exists_contraction
  refine isCardinalFiltered_op_of_cones fun N _ f => ⟨v, f ▷ Δ[1] ≫ H, ?_, ?_⟩
  · rw [← Category.assoc, ι₀_comp, Category.assoc, hH₀, comp_const]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, hH₁, Category.comp_id]

/-- The elements of a presheaf on a quasicategory form a quasicategory. -/
theorem presheaves.quasicategory_elements {C : SSet.{u + 1}} [Quasicategory C]
    (F : (presheaves.{u} C) _⦋0⦌) : Quasicategory (presheaves.elements F) := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have := (leftFibrations_comma_const_snd kanComplexNerve.point.{u}
    (homOfVertex F)).innerFibration
  exact quasicategory_of_innerFibration (comma.toProd (const kanComplexNerve.point.{u})
    (homOfVertex F) ≫ snd _ _)

/-- **The elements of an Ind-object are cofiltered**, given colimits in the spaces. -/
theorem presheaves.isCardinalFiltered_elements_op_of_mem_indCategory {C : SSet.{u + 1}}
    [Quasicategory C]
    (hS : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
      InfinityCat.HasColimitsOfShape K kanComplexNerve.{u})
    (hpt : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (_ : IsCardinalFiltered.{u} Cardinal.aleph0 K)
      (h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (a : kanComplexNerve.{u} _⦋0⦌),
      InfinityCat.IsColimitCocone h a → HigherCat.IsWeakEquivalence (pullback.fst
        (comma.toProd (const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) h ≫
          snd _ _) ι₀))
    {hκ : (Cardinal.aleph0.{u}).IsRegular} {F : (presheaves.{u} C) _⦋0⦌}
    (hF : F ∈ (indCategory C Cardinal.aleph0 hκ).obj (op ⦋0⦌)) :
    IsCardinalFiltered.{u} Cardinal.aleph0 (presheaves.elements F).op := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have hP := hF (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hP
  refine hP (fun G => IsCardinalFiltered.{u} Cardinal.aleph0 (presheaves.elements G).op)
    (fun G ⟨v, hv⟩ => ?_) (fun K hK p c hf hc hp => ?_)
  · have := presheaves.quasicategory_elements G
    exact isCardinalFiltered_op_of_isHomInitial hv
  · refine isCardinalFiltered_comma_op_of_isColimitCocone _ (hS K hK) (hpt K hK hf) hf
      (InfinityCat.isColimitCocone_of_sset hc) fun k => ?_
    rw [ι₀_coconeCylinder]
    exact hp k

end SSet
