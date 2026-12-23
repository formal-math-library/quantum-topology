import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# The unit and the tensor product of the truth values

In the symmetric monoidal infinity-category of truth values, with disjunction as tensor
product, the functors associated to the edges of the nerve of pointed finite sets are the
pushforwards of families.  So a functor associated to the edge from `{*}` to `{*, 1}` takes
the false proposition as its only value, and a functor associated to the edge that sends the
points `1` and `2` of `{*, 1, 2}` to `1` takes at a family of two propositions their
disjunction.

## Main results

* `InfinityCat.PropFam.not_val_app_of_isAssociatedFunctor_fold_zero`,
  `InfinityCat.PropFam.exists_isAssociatedFunctor_fold_zero_app_eq`: the values of the
  functors associated to the edge from `{*}` are the false objects.
* `InfinityCat.PropFam.areNaturallyEquivalent_lift_comp_iff`: a map of two variables is the
  functor associated to the edge from `{*, 1, 2}`, transported to the product, exactly when it
  is the disjunction.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace PropFam

/-- Every family of `n` propositions is an object of the fibre over `{*, 1, …, n}`. -/
theorem exists_vertex_nerveEquiv_eq {n : ℕ} (q : Fin n → Prop) :
    ∃ z : (fibre proj.{w} (NFin.pt n) : SSet.{w}) _⦋0⦌, nerveEquiv z.1 = PropFam.of q :=
  ⟨(fibreIso n).hom.app _ (nerveEquiv.symm ⟨q⟩), nerveEquiv_fibreIso_hom_app _⟩

/-- A functor associated to the edge from `{*}` to `{*, 1}` takes only false values. -/
theorem not_val_app_of_isAssociatedFunctor_fold_zero
    {F : (fibre proj.{w} (NFin.pt 0) : SSet.{w}) ⟶ (underlying proj.{w} : SSet.{w})}
    (hF : IsAssociatedFunctor proj.{w} (NFin.fold 0) F)
    (z : (fibre proj.{w} (NFin.pt 0) : SSet.{w}) _⦋0⦌) : ¬ val (F.app _ z) := by
  obtain ⟨q, hq⟩ := exists_nerveEquiv_eq_of z
  rw [val_iff_of_nerveEquiv_eq (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.fold 0) hF z hq)]
  rintro ⟨a, -⟩
  exact a.elim0

/-- Every false object of the truth values is the value of a functor associated to the edge
from `{*}` to `{*, 1}`. -/
theorem exists_isAssociatedFunctor_fold_zero_app_eq
    {x : (underlying proj.{w} : SSet.{w}) _⦋0⦌} (hx : ¬ val x) :
    ∃ (F : (fibre proj.{w} (NFin.pt 0) : SSet.{w}) ⟶ (underlying proj.{w} : SSet.{w}))
      (z : (fibre proj.{w} (NFin.pt 0) : SSet.{w}) _⦋0⦌),
      IsAssociatedFunctor proj.{w} (NFin.fold 0) F ∧ F.app _ z = x := by
  obtain ⟨z, -⟩ := exists_vertex_nerveEquiv_eq.{w} (fun a : Fin 0 => a.elim0)
  have hF := isAssociatedFunctor_pushMap.{w} (FinPtd.fold 0)
  exact ⟨_, z, hF, vertex_ext
    ⟨fun h => absurd h (not_val_app_of_isAssociatedFunctor_fold_zero hF z), fun h => absurd h hx⟩⟩

section Tensor

variable {F : (fibre proj.{w} (NFin.pt 2) : SSet.{w}) ⟶ (underlying proj.{w} : SSet.{w})}
  {G : Fin 2 → ((fibre proj.{w} (NFin.pt 2) : SSet.{w}) ⟶ (underlying proj.{w} : SSet.{w}))}

/-- The value at a family of two propositions of a functor associated to the edge that sends
`1` and `2` to `1` is the disjunction of the values of functors associated to the edges `ρ^1`
and `ρ^2`, the members of the family. -/
theorem val_app_fold_two_iff (hF : IsAssociatedFunctor proj.{w} (NFin.fold 2) F)
    (hG : ∀ i, IsAssociatedFunctor proj.{w} (NFin.rho 2 i) (G i))
    (z : (fibre proj.{w} (NFin.pt 2) : SSet.{w}) _⦋0⦌) :
    val (F.app _ z) ↔ val ((G 0).app _ z) ∨ val ((G 1).app _ z) := by
  obtain ⟨q, hq⟩ := exists_nerveEquiv_eq_of z
  rw [val_iff_of_nerveEquiv_eq (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.fold 2) hF z hq),
    val_iff_of_nerveEquiv_eq
      (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.rho 2 0) (hG 0) z hq),
    val_iff_of_nerveEquiv_eq
      (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.rho 2 1) (hG 1) z hq),
    push_rho, push_rho]
  constructor
  · rintro ⟨a, -, ha⟩
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (h | h)
    · exact ⟨0, rfl, h⟩
    · exact ⟨1, rfl, h⟩

/-- Every pair of objects of the truth values is the pair of the members of a family of two
propositions. -/
theorem exists_app_eq_and_app_eq (hG : ∀ i, IsAssociatedFunctor proj.{w} (NFin.rho 2 i) (G i))
    (x y : (underlying proj.{w} : SSet.{w}) _⦋0⦌) :
    ∃ z : (fibre proj.{w} (NFin.pt 2) : SSet.{w}) _⦋0⦌,
      (G 0).app _ z = x ∧ (G 1).app _ z = y := by
  obtain ⟨z, hz⟩ := exists_vertex_nerveEquiv_eq.{w} ![val x, val y]
  refine ⟨z, vertex_ext ?_, vertex_ext ?_⟩
  · rw [val_iff_of_nerveEquiv_eq
      (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.rho 2 0) (hG 0) z hz), push_rho]
    rfl
  · rw [val_iff_of_nerveEquiv_eq
      (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.rho 2 1) (hG 1) z hz), push_rho]
    rfl

/-- A map `T` of two variables on the truth values is, after the identification of the fibre
over `{*, 1, 2}` with the product, naturally equivalent to a functor associated to the edge
that sends `1` and `2` to `1` exactly when it is the disjunction. -/
theorem areNaturallyEquivalent_lift_comp_iff
    (hF : IsAssociatedFunctor proj.{w} (NFin.fold 2) F)
    (hG : ∀ i, IsAssociatedFunctor proj.{w} (NFin.rho 2 i) (G i))
    (T : (underlying proj.{w} : SSet.{w}) ⊗ (underlying proj.{w} : SSet.{w}) ⟶
      (underlying proj.{w} : SSet.{w})) :
    AreNaturallyEquivalent F (CartesianMonoidalCategory.lift (G 0) (G 1) ≫ T) ↔
      ∀ x y : (underlying proj.{w} : SSet.{w}) _⦋0⦌,
        val (T.app _ (x, y)) ↔ val x ∨ val y := by
  constructor
  · intro h x y
    have heq := eq_of_areNaturallyEquivalent h
    obtain ⟨z, rfl, rfl⟩ := exists_app_eq_and_app_eq hG x y
    rw [← val_app_fold_two_iff hF hG z, heq]
    rfl
  · intro h
    have heq : F = CartesianMonoidalCategory.lift (G 0) (G 1) ≫ T := hom_ext fun z => by
      rw [val_app_fold_two_iff hF hG z]
      exact (h _ _).symm
    rw [← heq]
    exact areNaturallyEquivalent_refl F

end Tensor

end PropFam

end InfinityCat
