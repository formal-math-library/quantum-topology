/-
The classical rings are determined by the eigenvalues.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalExist
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleEven

/-!
# Determination for the classical rings

* `TubaWenzl.exists_determined_labelling_orthogonal`,
  `TubaWenzl.exists_determined_labelling_symplectic`: the categorifications of the rings of the
  orthogonal and symplectic groups have labellings that the eigenvalues determine.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe v u

/-- A categorification of the ring of an orthogonal group has a labelling determined by the
eigenvalues, with a given object of the class of the vector representation at one box. -/
theorem exists_determined_labelling_orthogonal {N : ℕ} (hN : 3 ≤ N) :
    let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    ∀ (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ
        (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)) (X : 𝒞.C),
      𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X →
      ∃ L : YoungDiagram → 𝒞.C, IsBoxRuleLabelling (permissibleOrthogonal N) L ∧
        Nonempty (L oneBox ≅ X) ∧
        ∀ L' : YoungDiagram → 𝒞'.C, IsBoxRuleLabelling (permissibleOrthogonal N) L' →
          (∀ μ ∈ permissibleOrthogonal N, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L μ))) =
            GrothendieckRing.mk (L' μ)) →
          ∀ a b c : ℂ, HasEigenvalues (L oneBox) (L twoRow) (L twoCol) a b c →
            HasEigenvalues (L' oneBox) (L' twoRow) (L' twoCol) a b c →
            ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
              IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (L oneBox) ≅ L' oneBox) := by
  intro ι V 𝒞 𝒞' X hX
  have h2 := two_mem_permissibleOrthogonal (N := N) (by omega)
  let E : (FDRep.IsPolynomial ι).FullSubcategory :=
    ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
  let x := (GrothendieckRing.mk V,
    GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1,
    GrothendieckRing.mk E)
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_orthogonal.{v, u} hN
    (fun t => isRegular_permissibleOrthogonal (by omega) _ (ParamFamily.goodParameter_cases t)) 1
    (Or.inl Units.val_one)
  exact BraidedCategorification.exists_labelling_of_classified h2.1 h2.2
    (x := x) 𝒞₀ h₀ hx₀
    (classical_classification (x := x) (n := N - 1) (ε := (1 : ℂ))
      one_ne_zero mem_permissibleOrthogonal_of_le h2.1 h2.2
      (exists_marked_orthogonal.{v, u} hN fun t =>
        isRegular_permissibleOrthogonal (by omega) _ (ParamFamily.goodParameter_cases t))
      (exists_hasFamilyData_permissibleOrthogonal hN)
      (fun 𝒞 𝒞' X X' h h' q γ hq hγ he he' => classical_equivalence.{1}
        mem_permissibleOrthogonal_of_le h2.1 h2.2 (exists_reference_orthogonal.{1} hN)
        𝒞 𝒞' X X' h h' q γ hq hγ he he')).2.2 𝒞 𝒞' hX

/-- A categorification of the ring of a symplectic group has a labelling determined by the
eigenvalues, with a given object of the class of the vector representation at one box. -/
theorem exists_determined_labelling_symplectic {N : ℕ} (hN : 2 ≤ N) :
    let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    ∀ (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ
        (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)) (X : 𝒞.C),
      𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X →
      ∃ L : YoungDiagram → 𝒞.C, IsBoxRuleLabelling (permissibleSymplectic N) L ∧
        Nonempty (L oneBox ≅ X) ∧
        ∀ L' : YoungDiagram → 𝒞'.C, IsBoxRuleLabelling (permissibleSymplectic N) L' →
          (∀ μ ∈ permissibleSymplectic N, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L μ))) =
            GrothendieckRing.mk (L' μ)) →
          ∀ a b c : ℂ, HasEigenvalues (L oneBox) (L twoRow) (L twoCol) a b c →
            HasEigenvalues (L' oneBox) (L' twoRow) (L' twoCol) a b c →
            ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
              IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (L oneBox) ≅ L' oneBox) := by
  intro ι V 𝒞 𝒞' X hX
  have h2 := two_mem_permissibleSymplectic hN
  let E : (FDRep.IsPolynomial ι).FullSubcategory :=
    ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
  let x := (GrothendieckRing.mk V,
    GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
    GrothendieckRing.mk E - 1)
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
  exact BraidedCategorification.exists_labelling_of_classified h2.1 h2.2
    (x := x) 𝒞₀ h₀ hx₀
    (classical_classification (x := x) (n := 2 * N + 1) (ε := (-1 : ℂ))
      (neg_ne_zero.2 one_ne_zero) mem_permissibleSymplectic_of_le h2.1 h2.2
      (exists_marked_symplectic.{v, u} hN)
      (exists_hasFamilyData_permissibleSymplectic hN)
      (fun 𝒞 𝒞' X X' h h' q γ hq hγ he he' => classical_equivalence.{1}
        mem_permissibleSymplectic_of_le h2.1 h2.2 (exists_reference_symplectic.{1} hN)
        𝒞 𝒞' X X' h h' q γ hq hγ he he')).2.2 𝒞 𝒞' hX

end TubaWenzl
