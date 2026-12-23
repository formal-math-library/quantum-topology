import Canon.Lemmas.LanglandsTheory.SegalLocal.GluingSquare
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Morphisms of chains with roots glue along squares of operations

Over a square of operations along which chains glue, compatible morphisms into the two parts of a
chain with roots come from a unique morphism into it.

## Main results

* `LanglandsTheory.existsUnique_hom_of_square`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Transport

universe w

variable {ρ ρU ρY ρV ρ' ρU' ρY' ρV' : FactorisationOperation.{w}} {ou : ρ ⟶ ρU} {ov : ρ ⟶ ρY}
  {opu : ρU ⟶ ρV} {opy : ρY ⟶ ρV}

/-- Squares named by equal operations glue alike. -/
theorem IsGluingSquare.of_eq (h : IsGluingSquare ou ov opu opy) (e : ρ' = ρ) (eU : ρU' = ρU)
    (eY : ρY' = ρY) (eV : ρV' = ρV) {ou' : ρ' ⟶ ρU'} {ov' : ρ' ⟶ ρY'} {opu' : ρU' ⟶ ρV'}
    {opy' : ρY' ⟶ ρV'} (hu : ou' = eqToHom e ≫ ou ≫ eqToHom eU.symm)
    (hv : ov' = eqToHom e ≫ ov ≫ eqToHom eY.symm)
    (hpu : opu' = eqToHom eU ≫ opu ≫ eqToHom eV.symm)
    (hpy : opy' = eqToHom eY ≫ opy ≫ eqToHom eV.symm) : IsGluingSquare ou' ov' opu' opy' := by
  subst e eU eY eV
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu hv hpu hpy
  subst hu hv hpu hpy
  exact h

end Transport

section Lifts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : RootedChainPoint.{u, u + 1} k H X} {σ τ : FactorisationOperation.{u + 1}}
  {R : CommAlgCat.{u} k}

/-- The operations and maps of a lift that is constant in the algebra. -/
theorem exists_eq_of_isHomLift {g : σ ⟶ τ} {φ : A ⟶ B}
    (h : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom g (𝟙 R)) φ) :
    ∃ (e₁ : A.chain.operation = σ) (e₂ : B.chain.operation = τ) (a₁ : A.chain.algebra = R)
      (a₂ : B.chain.algebra = R),
      (RootedChainPoint.Hom.chain φ).operation = eqToHom e₁ ≫ g ≫ eqToHom e₂.symm ∧
        (RootedChainPoint.Hom.chain φ).map = eqToHom (a₁.trans a₂.symm) := by
  have h₁ := IsHomLift.domain_eq (RootedChainPoint.toBase k H X) (Prod.mkHom g (𝟙 R)) φ
  have h₂ := IsHomLift.codomain_eq (RootedChainPoint.toBase k H X) (Prod.mkHom g (𝟙 R)) φ
  have h₃ := IsHomLift.fac' (RootedChainPoint.toBase k H X) (Prod.mkHom g (𝟙 R)) φ
  refine ⟨congrArg Prod.fst h₁, congrArg Prod.fst h₂, congrArg Prod.snd h₁, congrArg Prod.snd h₂,
    (congrArg Prod.fst h₃).trans ?_, (congrArg Prod.snd h₃).trans ?_⟩ <;> simp

/-- A morphism with these operations and maps lifts. -/
theorem isHomLift_of_eq {g : σ ⟶ τ} {φ : A ⟶ B} (e₁ : A.chain.operation = σ)
    (e₂ : B.chain.operation = τ) (a₁ : A.chain.algebra = R) (a₂ : B.chain.algebra = R)
    (ho : (RootedChainPoint.Hom.chain φ).operation = eqToHom e₁ ≫ g ≫ eqToHom e₂.symm)
    (hm : (RootedChainPoint.Hom.chain φ).map = eqToHom (a₁.trans a₂.symm)) :
    (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom g (𝟙 R)) φ :=
  IsHomLift.of_fac' _ _ _ (Prod.ext e₁ a₁) (Prod.ext e₂ a₂)
    (Prod.ext (ho.trans (by simp)) (hm.trans (by simp)))

end Lifts

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hinv hpush hmul hcomp in
/-- **Compatible morphisms into the parts of a chain with roots glue uniquely.** -/
theorem existsUnique_hom_of_square {ρ ρU ρY ρV : FactorisationOperation.{u + 1}} {ou : ρ ⟶ ρU}
    {ov : ρ ⟶ ρY} {opu : ρU ⟶ ρV} {opy : ρY ⟶ ρV} (hG : IsGluingSquare ou ov opu opy)
    {R : CommAlgCat.{u} k} {A B U Y V : RootedChainPoint.{u, u + 1} k H X} (φu : B ⟶ U)
    (φy : B ⟶ Y) (ψu : U ⟶ V) (ψy : Y ⟶ V) (m : A ⟶ U) (n : A ⟶ Y)
    (hu : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom ou (𝟙 R)) φu)
    (hv : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom ov (𝟙 R)) φy)
    (hpu : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom opu (𝟙 R)) ψu)
    (hpy : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom opy (𝟙 R)) ψy)
    (hw : φu ≫ ψu = φy ≫ ψy)
    (hm : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom ou (𝟙 R)) m)
    (hn : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom ov (𝟙 R)) n)
    (hmn : m ≫ ψu = n ≫ ψy) :
    ∃! χ : A ⟶ B, (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom (𝟙 ρ) (𝟙 R)) χ ∧
      χ ≫ φu = m ∧ χ ≫ φy = n := by
  obtain ⟨eB, eU, aB, aU, ou₀, mu₀⟩ := exists_eq_of_isHomLift hu
  obtain ⟨_, eY, _, aY, ov₀, mv₀⟩ := exists_eq_of_isHomLift hv
  obtain ⟨_, eV, _, aV, opu₀, mpu₀⟩ := exists_eq_of_isHomLift hpu
  obtain ⟨_, _, _, _, opy₀, mpy₀⟩ := exists_eq_of_isHomLift hpy
  obtain ⟨eA, _, aA, _, om₀, mm₀⟩ := exists_eq_of_isHomLift hm
  obtain ⟨_, _, _, _, on₀, mn₀⟩ := exists_eq_of_isHomLift hn
  let cu := RootedChainPoint.Hom.chain φu
  let cv := RootedChainPoint.Hom.chain φy
  have hG' := hG.of_eq eB eU eY eV (ou' := cu.operation) (ov' := cv.operation)
    (opu' := (RootedChainPoint.Hom.chain ψu).operation)
    (opy' := (RootedChainPoint.Hom.chain ψy).operation) ou₀ ov₀ opu₀ opy₀
  have : IsIso cu.map := by simp only [cu, mu₀]; infer_instance
  have : IsIso cv.map := by simp only [cv, mv₀]; infer_instance
  have : IsIso (RootedChainPoint.Hom.chain ψu).map := by rw [mpu₀]; infer_instance
  have : IsIso (RootedChainPoint.Hom.chain ψy).map := by rw [mpy₀]; infer_instance
  let o : A.chain.operation ⟶ B.chain.operation := eqToHom (eA.trans eB.symm)
  let φ : A.chain.algebra ⟶ B.chain.algebra := eqToHom (aA.trans aB.symm)
  have hou : o ≫ cu.operation = (RootedChainPoint.Hom.chain m).operation := by
    simp [o, cu, ou₀, om₀]
  have hov : o ≫ cv.operation = (RootedChainPoint.Hom.chain n).operation := by
    simp [o, cv, ov₀, on₀]
  have hmu : φ ≫ cu.map = (RootedChainPoint.Hom.chain m).map := by simp [φ, cu, mu₀, mm₀]
  have hmv : φ ≫ cv.map = (RootedChainPoint.Hom.chain n).map := by simp [φ, cv, mv₀, mn₀]
  have hp : ∀ i, B.chain.points i = testHom φ ≫ A.chain.points (labelMap o i) := by
    intro i
    obtain ⟨j, rfl⟩ := hG'.surjective_after i
    refine (cancel_epi (testHom cv.map)).1 ?_
    rw [← cv.points_eq j, (RootedChainPoint.Hom.chain n).points_eq j, ← hmv, ← hov,
      labelMap_comp, PuncturedDiscData.testHom_comp, Category.assoc]
  let F := RootedChainPoint.toChain k H X
  have hsq : F.map φu ≫ F.map ψu = F.map φy ≫ F.map ψy := by
    rw [← F.map_comp, hw, F.map_comp]
  have hsq' : F.map m ≫ F.map ψu = F.map n ≫ F.map ψy := by
    rw [← F.map_comp, hmn, F.map_comp]
  obtain ⟨χ, hχo, hχm, hχu, hχv⟩ : ∃ χ : A.chain ⟶ B.chain, ChainPoint.Hom.operation χ = o ∧
      ChainPoint.Hom.map χ = φ ∧ χ ≫ cu = RootedChainPoint.Hom.chain m ∧
        χ ≫ cv = RootedChainPoint.Hom.chain n := by
    by_cases hB : (colour B.chain.operation).isHecke = true
    · exact exists_chainHom_of_parts (A := A.chain) (B := B.chain) (u := cu) (v := cv)
        (pu := RootedChainPoint.Hom.chain ψu) (py := RootedChainPoint.Hom.chain ψy) hsq hB
        (hG'.isHecke_after.trans hB) (fun h => hG'.isHecke_over.trans h) hG'.surjective_after
        hG'.surjective_over hG'.cover o φ hp hou hov hmu hmv hsq'
    · refine ⟨⟨o, φ, hp, fun N => absurd N.isHecke hB, fun {N _} _ => absurd N.isHecke hB⟩,
        rfl, rfl, ChainPoint.Hom.ext' hou hmu fun N => absurd N.isHecke fun h =>
          hB (hG'.isHecke_of_over h), ChainPoint.Hom.ext' hov hmv fun N => absurd N.isHecke
          fun h => hB (hG'.isHecke_after.symm.trans h)⟩
  obtain ⟨g, hg, hgu, hgv⟩ := exists_rootedHom_of_parts (u := φu) (v := φy) (pu := ψu) (py := ψy)
    hG'.exists_run hw hG'.overRun hG'.afterRun hinv hpush hmul hcomp χ hχu hχv hmn
  refine ⟨g, ⟨isHomLift_of_eq eA eB aA aB ?_ ?_, hgu, hgv⟩, ?_⟩
  · rw [hg]
    exact hχo.trans (by simp [o])
  · rw [hg]
    exact hχm
  rintro g' ⟨hg', hgu', hgv'⟩
  obtain ⟨_, _, _, _, og', mg'⟩ := exists_eq_of_isHomLift hg'
  refine rootedHom_eq_of_parts φu φy hG'.exists_run ?_ (hgu'.trans hgu.symm) (hgv'.trans hgv.symm)
  rw [hg]
  have ho : (RootedChainPoint.Hom.chain g').operation = ChainPoint.Hom.operation χ := by
    rw [og', hχo]
    simp [o]
  have hm' : (RootedChainPoint.Hom.chain g').map = ChainPoint.Hom.map χ := mg'.trans hχm.symm
  by_cases hB : (colour B.chain.operation).isHecke = true
  · exact chainHom_eq_of_comp_eq cv hB (hG'.isHecke_after.trans hB) hG'.surjective_after ho hm'
      ((congrArg RootedChainPoint.Hom.chain hgv').trans hχv.symm)
  · exact ChainPoint.Hom.ext' ho hm' fun N => absurd N.isHecke hB

end LanglandsTheory

end
