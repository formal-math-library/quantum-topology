/-
Rigidified glued families from rigidified local systems.
-/
import Canon.Lemmas.DerivedGeometry.Postnikov.ClassicalContractible
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# Rigidified glued families over discrete algebras

Local systems on a scheme covered by two opens are glued pairs of local systems on the opens, and
evaluation at a point of the first open is evaluation of the first component.  So rigidified glued
families have contractible fibres over discrete algebras once rigidified local systems have them
over ordinary algebras.

## Main results

* `LanglandsStatement.isWeakEquivalence_toUnit_algebraFibre_rigidified_glued`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat Opposite

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X U U₁ U₂ : Over (Spec (CommRingCat.of k))}

/-- Evaluation at the image of a point of an open is evaluation after restriction to the open. -/
theorem precomp_evalSection_pointSection (c : U₁ ⟶ X)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U₁)
    (W : Over (animatedAlgebras k : SSet.{u + 1})) :
    mappingFibration.precomp (chartDeRhamMap c) W ≫
        mappingFibration.evalSection (pointSection p) W =
      mappingFibration.evalSection (pointSection (p ≫ c)) W := by
  refine Over.OverMorphism.ext ?_
  rw [← pointSection_comp]
  have h := mappingFibration.comp_evalSection_precomp (chartDeRhamMap c) (pointSection p)
    (𝟙 (mappingFibration (schemeDeRham X).obj W))
  rw [Category.id_comp, Category.id_comp] at h
  exact h.symm

variable [Algebra ℚ k]

/-- **Rigidified glued families over discrete algebras are contractible** once rigidified local
systems over ordinary algebras are. -/
theorem isWeakEquivalence_toUnit_algebraFibre_rigidified_glued
    {a : U ⟶ U₁} {b : U ⟶ U₂} {c : U₁ ⟶ X} {d : U₂ ⟶ X}
    [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ) (Z : Prestack k)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U₁)
    {T : Over (animatedAlgebras k : SSet.{u + 1})} (hT : SSet.leftFibrations T.hom) (π : T ⟶ Z.obj)
    (h : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (toUnit (pullback
      (pathFibreProduct (mappingFibration.evalSection (pointSection (p ≫ c)) Z.obj) π).hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm R))))))
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct
      (pathFibreProduct.fst (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
          (mappingFibration.precomp (chartDeRhamMap b) Z.obj) ≫
        mappingFibration.evalSection (pointSection p) Z.obj) π) B)) := by
  have := animatedAlgebras.quasicategory k
  let pa := mappingFibration.precomp (chartDeRhamMap a) Z.obj
  let pb := mappingFibration.precomp (chartDeRhamMap b) Z.obj
  let ev := pathFibreProduct.fst pa pb ≫ mappingFibration.evalSection (pointSection p) Z.obj
  have hM : ∀ N : Over (animatedAlgebras k : SSet.{u + 1}),
      SSet.leftFibrations (mappingFibration N Z.obj).hom := fun N =>
    mappingFibration.leftFibrations_hom Z.property
  have hP := pathFibreProduct.leftFibrations_hom pa pb (hM _) (hM _) (hM _)
  have hY := pathFibreProduct.leftFibrations_hom ev π hP hT Z.property
  refine isWeakEquivalence_toUnit_algebraFibre_of_ordinary hY (fun R => ?_) hB
  have hcd : mappingFibration.precomp (chartDeRhamMap c) Z.obj ≫ pa =
      mappingFibration.precomp (chartDeRhamMap d) Z.obj ≫ pb := by
    rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp', ← chartDeRhamMap_comp,
      ← chartDeRhamMap_comp, hab.w]
  let Γ : mappingFibration (schemeDeRham X).obj Z.obj ⟶ pathFibreProduct pa pb :=
    pathFibreProduct.lift _ _ hcd
  have hΓ : Γ ≫ ev = mappingFibration.evalSection (pointSection (p ≫ c)) Z.obj := by
    rw [← precomp_evalSection_pointSection c p, ← Category.assoc,
      show Γ ≫ pathFibreProduct.fst pa pb = mappingFibration.precomp (chartDeRhamMap c) Z.obj from
        Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ hcd).1]
  rw [← hΓ] at h
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := pathFibreProduct.exists_map_fst Γ ev π
  obtain ⟨hmw, m', hm', h₁, h₂⟩ := pathFibreProduct.isEquivalenceOver_map_fst (hM _) hP hT
    Z.property Γ ev π m hm₁ hm₂ hm₃ (isEquivalenceOver_chartGluing hab hcov Z.property hbasic)
  obtain ⟨-, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := h₁
  obtain ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩ :=
    CatTransfer.areNaturallyEquivalentOver_symm (SSet.leftFibrations.isCoCartesianFibration hY) h₂
  rw [Category.id_comp] at hΦ hΨ
  exact HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_fibre_of_homotopyInverse m.left hmw m' hm' Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ _)
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp (h R))

end LanglandsStatement

end
