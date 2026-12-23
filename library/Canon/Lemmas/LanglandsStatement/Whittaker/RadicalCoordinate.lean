import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The coordinate of a simple root on the unipotent radical

On the unipotent radical of the Borel subgroup the character `ξ` of a simple root is trivial and the
coordinate `a` is homogeneous of the weight of the root, with value one at the root vector.  At the
product of a point `n` of the radical and a point `t` of the torus they are `α (t)` and `a (n)`.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.radicalRestriction_character`,
  `LanglandsStatement.IsSimpleRootCoordinate.radicalRestriction_mem_grading`,
  `LanglandsStatement.IsSimpleRootCoordinate.exists_toForm_eq_one`: the restrictions.
* `LanglandsStatement.IsSimpleRootCoordinate.exists_mul_point`: the values at a product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open BunUnipotent Coalgebra WithConv

namespace LanglandsStatement.IsSimpleRootCoordinate

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {α : X} {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)
include h

/-- The coordinate of a product of points. -/
theorem mul_coordinate {A : Type u} [CommRing A] [Algebra k A] (f g : H ⧸ P.borel →ₐ[k] A) :
    (toConv f * toConv g).ofConv a = f ξ * g a + f a := by
  rw [AlgHom.convMul_apply, h.comul_coordinate]
  simp

/-- The character of a product of points. -/
theorem mul_character {A : Type u} [CommRing A] [Algebra k A] (f g : H ⧸ P.borel →ₐ[k] A) :
    (toConv f * toConv g).ofConv ξ = f ξ * g ξ := by
  rw [AlgHom.convMul_apply, h.comul_character]
  simp

/-- The character on the torus. -/
theorem torusRestriction_character : P.toBorelTorus.torusRestriction ξ = .single α 1 :=
  h.character_torus

/-- The coordinate on the torus. -/
theorem torusRestriction_coordinate : P.toBorelTorus.torusRestriction a = 0 :=
  h.coordinate_torus

open scoped MonObj in
/-- The values of the two functions at the product of a point of the radical, on which the character
is trivial, and a point of the torus. -/
theorem exists_mul_point (hξ : P.toBorelTorus.radicalRestriction ξ = 1) {S : CommAlgCat.{u} k}
    (g : Points k (H ⧸ P.radical) S) (t : Multiplicative X →* S) :
    ∃ β : H ⧸ P.borel →ₐ[k] S,
      algHomEquivSpec β = (radicalPoint S g ≫ P.toBorelTorus.radicalInclusion) *
        (charPoint t ≫ P.toBorelTorus.torusInclusion) ∧
      β ξ = t (Multiplicative.ofAdd α) ∧
        β a = pointHom g (P.toBorelTorus.radicalRestriction a) := by
  let ν := (pointHom g).comp (P.toBorelTorus.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)
  let τ := (AddMonoidAlgebra.lift k S X t).comp
    (P.toBorelTorus.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)
  have hτa : τ a = 0 :=
    (congrArg (AddMonoidAlgebra.lift k S X t) h.torusRestriction_coordinate).trans (map_zero _)
  have hτξ : τ ξ = t (Multiplicative.ofAdd α) :=
    (congrArg (AddMonoidAlgebra.lift k S X t) h.torusRestriction_character).trans
      ((AddMonoidAlgebra.lift_single ..).trans (one_smul _ _))
  have hνξ : ν ξ = 1 := (congrArg (pointHom g) hξ).trans (map_one _)
  refine ⟨(toConv ν * toConv τ).ofConv, ?_, ?_, ?_⟩
  · exact (algHomEquivSpec_mul _ _).trans
      (congrArg₂ (· * ·) (algHomEquivSpec_comp _ _) (algHomEquivSpec_comp _ _))
  · exact (h.mul_character ν τ).trans (by rw [hνξ, hτξ, one_mul])
  · exact (h.mul_coordinate ν τ).trans (by rw [hτa, mul_zero, zero_add]; rfl)

open scoped MonObj in
/-- The coordinate has the weight of the root. -/
theorem radicalRestriction_mem_grading : P.toBorelTorus.radicalRestriction a ∈
    (CharacterAction.conjugation P.isNormalised_radical).grading α := by
  let T := CharacterAction.conjugation P.isNormalised_radical
  let A : CommAlgCat.{u} k := .of k (AddMonoidAlgebra (H ⧸ P.radical) X)
  let t : Multiplicative X →* A := AddMonoidAlgebra.of (H ⧸ P.radical) X
  let ν (g : Points k (H ⧸ P.radical) A) :=
    (pointHom g).comp (P.toBorelTorus.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)
  let τ := (AddMonoidAlgebra.lift k A X t).comp
    (P.toBorelTorus.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)
  have h1 : (toConv (ν (T.act t CharacterAction.genericPoint)) * toConv τ).ofConv =
      (toConv τ * toConv (ν CharacterAction.genericPoint)).ofConv :=
    algHomEquivSpec.injective <| (algHomEquivSpec_mul _ _).trans <|
      (congrArg₂ (· * ·) (algHomEquivSpec_comp _ _) (algHomEquivSpec_comp _ _)).trans <|
        (radicalPoint_act (P := P.toBorelTorus) t CharacterAction.genericPoint).trans <|
          ((algHomEquivSpec_mul _ _).trans
            (congrArg₂ (· * ·) (algHomEquivSpec_comp _ _) (algHomEquivSpec_comp _ _))).symm
  have h4 := DFunLike.congr_fun h1 a
  rw [h.mul_coordinate, h.mul_coordinate] at h4
  have h5 : τ a = 0 :=
    (congrArg (AddMonoidAlgebra.lift k A X t) h.torusRestriction_coordinate).trans (map_zero _)
  have h6 : τ ξ = AddMonoidAlgebra.single α 1 :=
    (congrArg (AddMonoidAlgebra.lift k A X t) h.torusRestriction_character).trans
      ((AddMonoidAlgebra.lift_single ..).trans (one_smul _ _))
  rw [h5, h6, mul_zero, zero_add, add_zero] at h4
  refine h4.trans ((AddMonoidAlgebra.single_mul_single ..).trans ?_)
  rw [add_zero, one_mul]
  rfl

variable [CharZero k]

/-- The character is trivial on the unipotent radical. -/
theorem radicalRestriction_character [DecidableEq X] {deg : X →+ ℤ}
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading) :
    P.toBorelTorus.radicalRestriction ξ = 1 := by
  obtain ⟨I, ⟨G⟩⟩ :=
    exists_generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading
  let x := P.toBorelTorus.radicalRestriction ξ
  have h1 : counit (R := k) x = 1 := by
    refine (CoalgHomClass.counit_comp_apply _ _).trans
      ((CoalgHomClass.counit_comp_apply P.toBorelTorus.torusRestriction ξ).symm.trans ?_)
    rw [h.torusRestriction_character]
    simp
  have h2 : comul (R := k) x = x ⊗ₜ x := by
    refine (CoalgHomClass.map_comp_comul_apply P.toBorelTorus.radicalRestriction ξ).symm.trans ?_
    rw [h.comul_character]
    rfl
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 ((IsUnit.of_mul_eq_one _
    ((isGroupLikeElem_iff k x).2 ⟨h1, h2⟩).mul_antipode_cancel).map (G.aevalEquiv hA).symm)
  have h3 : x = algebraMap k _ c :=
    ((AlgEquiv.symm_apply_eq _).1 hc).trans ((G.aevalEquiv hA).commutes c)
  rw [h3, Bialgebra.counit_algebraMap] at h1
  exact h3.trans (by rw [h1, map_one])

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The root vector takes the value one at the coordinate. -/
theorem exists_toForm_eq_one (hG : IsReductive k H) (hα : α ∈ P.simpleRoots) :
    ∃ v : PointDerivation k (H ⧸ P.radical),
      PointDerivation.toForm k _ v (P.toBorelTorus.radicalRestriction a) = 1 := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  obtain ⟨i, hi, rfl⟩ := F.simpleRoots_eq hb ▸ hα
  obtain ⟨v, hv⟩ : P.rootVector (R.root i) ∈ LinearMap.range P.radicalTangent := by
    rw [P.range_radicalTangent F hb]
    by_cases h0 : P.rootVector (R.root i) = 0
    · rw [h0]; exact zero_mem _
    rcases F.eigen_cases h0 (P.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem _)) with
      ⟨h, -⟩ | ⟨j, hj, hmem⟩
    · exact absurd h (R.ne_zero i)
    rw [R.root.injective hj] at hmem
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (F.rootVec_mem_rootSpan (RootPairing.Base.isPos_of_mem_support hi)) hmem
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨v, (congrArg (PointDerivation.toForm k H · c) hv).trans (h.coordinate_rootVector c rfl)⟩

end LanglandsStatement.IsSimpleRootCoordinate
