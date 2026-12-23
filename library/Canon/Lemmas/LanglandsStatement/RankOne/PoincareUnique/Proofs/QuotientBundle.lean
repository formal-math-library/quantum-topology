import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.TwistInstance
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasWeight

/-!
# The quotient of two Poincaré bundles

Two Poincaré bundles differ by a multiplicative line bundle that is trivial along the curve.  On
each degree it is trivial at the points of the models of the local systems, so over an atlas it is
pulled back from the product of the two models other than the classifying stack.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.exists_quotientBundle`: the quotient.
* `LanglandsSpectral.RK1.pullbackClass_quotient_eq_one`: its independence of the torsor.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
open SatakeTheory.RankOne.DerivedGeometry.Prestack
open ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P P' : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
    (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}

/-- **The quotient of two Poincaré bundles** is a multiplicative line bundle, trivial along the
curve. -/
theorem exists_quotientBundle (hP : HasPoincareLaws L a m P) (hP' : HasPoincareLaws L a m P') :
    ∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
      pullbackClass (Prestack.prod.map (𝟙 (LanglandsStatement.localSystems X Z))
        (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass T) = 1 ∧
      sheafClass P * sheafClass T = sheafClass P' := by
  obtain ⟨g, hg, hpow⟩ := hP.1.exists_sheafClass_zpow
  obtain ⟨M, hM, hMg⟩ := hpow (-1)
  obtain ⟨T, hT⟩ := Prestack.exists_sheafClass_eq (sheafClass M * sheafClass P')
  have hPT : sheafClass P * sheafClass T = sheafClass P' := by
    rw [hT, hMg, ← mul_assoc, ← hg, ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one,
      one_mul]
  obtain ⟨i⟩ := Prestack.sheafClass_eq_mul_iff.1 hT
  have hu := isUnit_sheafClass hP.1
  have hclass : ∀ {Q} (_ : HasPoincareLaws L a m Q),
      pullbackClass (Prestack.prod.map (𝟙 (LanglandsStatement.localSystems X Z))
        (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass Q) =
          sheafClass (universalBundle L) := fun hQ =>
    (Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 hQ.2.1)
  refine ⟨T, hM.of_iso_tensor _ hP'.1 i, ?_, ?_, hPT⟩
  · let φ := fun F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory =>
      pullbackClass (Prestack.prod.map (𝟙 (LanglandsStatement.localSystems X Z))
        (ClassicalPrestack.deRhamMap F))
    have hmul : ∀ {Q} (_ : HasPoincareLaws L a m Q), φ m (sheafClass Q) =
        φ (picardSquareFst X) (sheafClass Q) * φ (picardSquareSnd X) (sheafClass Q) := fun hQ => by
      have h := Prestack.sheafClass_eq_mul_iff.2
        ((isMultiplicativeBundle_iff (Prestack.isSymmetricMonoidal_qcoh _)).1 hQ.2.2)
      simp only [φ, Prestack.pullbackClass_sheafClass]
      exact h
    refine (isMultiplicativeBundle_iff (Prestack.isSymmetricMonoidal_qcoh _)).2
      (Prestack.sheafClass_eq_mul_iff.1 ?_)
    have h : φ m (sheafClass T) =
        φ (picardSquareFst X) (sheafClass T) * φ (picardSquareSnd X) (sheafClass T) := by
      have h' := hmul hP'
      rw [← hPT, map_mul, map_mul, map_mul, hmul hP, mul_mul_mul_comm] at h'
      exact ((hu.map _).mul (hu.map _)).mul_left_cancel h'
    simp only [φ, Prestack.pullbackClass_sheafClass] at h
    exact h
  · have h := hclass hP'
    rw [← hPT, map_mul, ← hclass hP] at h
    exact (hu.map _).mul_left_cancel (h.trans (mul_one _).symm)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {J O : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hL : Prestack.IsGeneratingLineBundle Z L)
  {π : Prestack.point k ⟶ Z} (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π)
  (uJ : J ⟶ LanglandsStatement.localSystems X Z) (uO : O ⟶ LanglandsStatement.localSystems X Z)
  (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z)
  (hU : pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) =
    pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
        Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L))
  (ha : HasPointValues a) (hm : HasTensorValues m) (hP : HasPoincareLaws L a m P)
  (hP' : HasPoincareLaws L a m P')
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ} {W : Over (Spec (CommRingCat.of k))}
  {r : (picardDegreeFunctor x d).RepresentableBy W} {Lu : (X ⊗ W).left.LineBundle}
  (hLu : IsUniversal r Lu)

include hq hη hL hπ hU ha hm hP hP' in
/-- **The quotient does not depend on the torsor**: over an atlas of one degree it is trivial if it
is so at the trivial torsor. -/
theorem pullbackClass_quotient_eq_one
    {T : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌} (hT : Prestack.IsLineBundle _ T)
    (hPT : sheafClass P * sheafClass T = sheafClass P') {A' : Prestack k}
    (c₀ : A' ⟶ (schemePrestack W).deRham)
    (hDA : Prestack.IsPerfectArtinStack (Prestack.prod (Prestack.prod J O) A')) {κ : Type w}
    {y : κ → (Prestack.dgPoints (Prestack.prod (Prestack.prod J O) A') : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ i, Prestack.IsAffineOpenPoint (Prestack.prod (Prestack.prod J O) A') (y i).1.1)
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k)
        (Prestack.prod (Prestack.prod J O) A').proj z) → ∃ i, Nonempty (Edge (y i).1.1 z))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    (h₀ : pullbackClass (Prestack.prod.map (Prestack.prod.lift (𝟙 (Prestack.prod J O))
        (Prestack.toPoint (Prestack.prod J O) ≫ π) ≫ Ψ)
        ((c₀ ≫ ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree)) ≫
          ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass T) = 1) :
    pullbackClass (Prestack.prod.map
      (Prestack.prod.lift (Prestack.prod.snd Z (Prestack.prod J O))
        (Prestack.prod.fst Z (Prestack.prod J O)) ≫ Ψ)
      ((c₀ ≫ ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree)) ≫
        ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass T) = 1 := by
  obtain ⟨g, hg, -⟩ := hL.1.exists_sheafClass_zpow
  let D := Prestack.prod J O
  let c : A' ⟶ (degreePiece X d).deRham :=
    c₀ ≫ ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree)
  let Ψ' := Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D) ≫ Ψ
  let ψ := Prestack.prod.map Ψ' (c ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))
  let Q := (Prestack.underlyingPullback ψ).app (op ⦋0⦌) T
  have hQ : sheafClass Q = pullbackClass ψ (sheafClass T) :=
    (Prestack.pullbackClass_sheafClass ψ T).symm
  -- every Poincaré bundle has the weight `d` at the points
  have hw : ∀ {R} (_ : HasPoincareLaws L a m R) (ρ : Prestack.point k ⟶ D)
      (σ : Prestack.point k ⟶ A'), pullbackClass (Prestack.prod.lift (Prestack.prod.map (𝟙 Z) ρ)
          (Prestack.toPoint (Prestack.prod Z (Prestack.point k)) ≫ σ) ≫ ψ) (sheafClass R) =
        pullbackClass (Prestack.prod.fst Z (Prestack.point k)) (Units.val (g ^ d)) :=
    fun {R} hR ρ σ => by
      obtain ⟨F, M, hM, hF, hd, hFσ⟩ := exists_pointMap_degree hLu.hasFibreDegree (σ ≫ c₀)
      rw [← pullbackClass_poincare_at_point uJ uO Ψ hU ρ hL.1 hg hR ha hm F hM hF hd,
        Prestack.pullbackClass_pullbackClass]
      refine congrArg (fun f => pullbackClass f (sheafClass R))
        ((lift_point_comp_map_swap ρ σ Ψ _).trans ?_)
      simp only [c, Category.assoc] at hFσ ⊢
      rw [hFσ]
      exact congrArg (fun q => Prestack.prod.fst Z (Prestack.point k) ≫ Prestack.prod.lift _ q)
        (Category.assoc _ _ _).symm
  have h := sheafClass_eq_weight_mul_prod hq hη hL hg 0 hπ hDA hy hcov hft (hT.pullback ψ)
    fun ρ σ => by
      have h := hw hP' ρ σ
      rw [← hPT, map_mul, hw hP ρ σ] at h
      change pullbackClass _ (sheafClass Q) = _
      rw [hQ, Prestack.pullbackClass_pullbackClass, zpow_zero, Units.val_one, map_one]
      exact ((g ^ d).isUnit.map _).mul_left_cancel (h.trans (mul_one _).symm)
  refine hQ.symm.trans (h.trans ?_)
  rw [zpow_zero, Units.val_one, map_one, one_mul]
  change pullbackClass _ (pullbackClass _ (sheafClass Q)) = 1
  rw [hQ, Prestack.pullbackClass_pullbackClass _ ψ, Prestack.prod.map_map, Category.id_comp,
    ← Category.assoc (Prestack.prod.lift (Prestack.toPoint D ≫ π) (𝟙 D)),
    show Prestack.prod.lift (Prestack.toPoint D ≫ π) (𝟙 D) ≫
        Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D) =
      Prestack.prod.lift (𝟙 D) (Prestack.toPoint D ≫ π) by
      refine Prestack.prod.hom_ext ?_ ?_ <;>
        simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd],
    h₀, map_one]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
