import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.KernelUnique
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ProductMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.QuotientBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.AtlasMultiplicative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.AtlasTranslation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TorusPerfect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.PointPullback

/-!
# The quotient of two Poincaré bundles on the models

The local systems of rank one on a curve are the product of a stack `J` with constant functions, a
derived point `O` and `pt/𝔾ₘ`.  On this product and on each degree of the Picard stack the quotient
of two Poincaré bundles is trivial as soon as it is so over the Jacobian, after the connections
along it are forgotten, and over the de Rham prestack of the Jacobian at each point.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.pullbackClass_quotient_degreePiece_eq_one`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat InfinityFoundations
open DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
open ClassicalLanglands ClassicalLanglands.Picard LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  (hL : IsGeneratingLineBundle Z L) {π : Prestack.point k ⟶ Z}
  (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) ζ π)
  {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (hf : HasPointValues f)
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (hm : HasTensorValues m)
  {P P' T : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
    (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  (hP : HasPoincareLaws L f m P) (hP' : HasPoincareLaws L f m P') (hT : IsLineBundle _ T)
  (hTm : IsMultiplicativeBundle m T)
  (hTf : pullbackClass (Prestack.prod.map (𝟙 (LanglandsStatement.localSystems X Z))
    (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) = 1)
  (hPT : sheafClass P * sheafClass T = sheafClass P')
  {J O : Prestack k} (D : DerivedPoint hq O) [(hoPullback (toPoint J)).Full]
  [(hoPullback (toPoint J)).Faithful] (u₀ : Prestack.point k ⟶ J) (hJ : IsPerfectArtinStack J)
  (hO : IsPerfectArtinStack O) (uJ : J ⟶ LanglandsStatement.localSystems X Z)
  (uO : O ⟶ LanglandsStatement.localSystems X Z)
  (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z)
  (hU : pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) =
    pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
        Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L))

include hζ hL hπ hf hm hP hP' hT hTm hTf hPT D u₀ hJ hO hU in
/-- **The quotient of two Poincaré bundles is trivial on each degree** over the models of the local
systems. -/
theorem pullbackClass_quotient_degreePiece_eq_one {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (C : TwoChartCover X.hom) {A : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor p 0).RepresentableBy A) :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {n : ℕ}, topologicalKrullDim A.left = n →
    -- the bundle of the derived point
    pullbackClass (Prestack.prod.lift uO (toPoint O ≫ BasePoint.baseSection k ≫
      ClassicalPrestack.deRhamMap (schemePrestackMap p))) (sheafClass (universalBundle L)) = 1 →
    ∀ {M : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
      {δ : colourFromPoint hq D.base M ≅ D.baseTriangle.degree}
      (_ : letI := hasShift_hoSheaves (Prestack.point k);
        M ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
      {c : unitSheaf (schemeDeRham X) ⟶ (hoPullback (toPoint (schemeDeRham X))).obj M},
      letI := preadditive_hoSheaves (schemeDeRham X)
      c ≠ 0 →
    D.IsBundleOfClass δ (Prestack.prod.fst O (schemeDeRham X))
      (Prestack.prod.snd O (schemeDeRham X)) c
      (pullbackClass (Prestack.prod.map uO (𝟙 (schemeDeRham X)))
        (sheafClass (universalBundle L))) →
    -- the stack of the Jacobian
    ∀ {F : Prestack k} {g : F ⟶ pointsDeRham A}, IsConservative (underlyingPullback g) →
      IsPerfectArtinStack (Prestack.prod (Prestack.prod J O) F) →
      (∃ (n : ℕ) (y : Fin n → (dgPoints (Prestack.prod (Prestack.prod J O) F) : SSet.{u + 1}) _⦋0⦌),
        (∀ i, IsAffineOpenPoint (Prestack.prod (Prestack.prod J O) F) (y i).1.1) ∧
        (∀ x, IsField (pointRing (animatedAlgebras.piZero k)
            (Prestack.prod (Prestack.prod J O) F).proj x) → ∃ i, Nonempty (Edge (y i).1.1 x)) ∧
        ∀ i, Algebra.FiniteType k (schemeRing (y i))) →
    -- the quotient along the Jacobian
    (∀ (L₀ : (X ⊗ A).left.LineBundle) (hL₀ : IsUniversal r L₀) (o : Prestack.point k ⟶ O),
      pullbackClass (Prestack.prod.map (Prestack.prod.lift (Prestack.prod.lift (𝟙 J)
          (toPoint J ≫ o)) (toPoint J ≫ π) ≫ Ψ)
        (g ≫ (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
          pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)))
            (sheafClass T) = 1) →
    (∀ (L₀ : (X ⊗ A).left.LineBundle) (hL₀ : IsUniversal r L₀)
      (σ : Prestack.point k ⟶ Prestack.prod J O),
      pullbackClass (Prestack.prod.lift (toPoint (pointsDeRham A) ≫ Prestack.prod.lift σ π ≫ Ψ)
        ((ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) : pointsDeRham A ⟶ _) ≫
          ClassicalPrestack.deRhamMap (degreePieceι X 0))) (sheafClass T) = 1) →
    ∀ d : ℤ, pullbackClass (Prestack.prod.map
      (Prestack.prod.lift (Prestack.prod.snd Z (Prestack.prod J O))
        (Prestack.prod.fst Z (Prestack.prod J O)) ≫ Ψ)
      (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass T) = 1 := by
  let := jacobianGrpObj C p r
  intro _ n hdim hOp M δ i c hc hcB F g hg hDF hch hK hM d
  obtain ⟨L₀, hL₀⟩ := exists_isUniversal r
  obtain ⟨rd, Ld, hLd, hd⟩ := hL₀.exists_atlasTranslation hf hm d
  have hneg := (unit_conditions_pointsDeRham A).1
  let Pic := (picardPrestack X).deRham
  let JO := Prestack.prod J O
  let B := pointsDeRham A
  let s : JO ⟶ Prestack.prod JO Z := Prestack.prod.lift (𝟙 JO) (toPoint JO ≫ π)
  let αX : schemeDeRham X ⟶ Pic := ClassicalPrestack.deRhamMap f
  let y : Prestack.point k ⟶ schemeDeRham X :=
    BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap p)
  let ι : (degreePiece X d).deRham ⟶ Pic := ClassicalPrestack.deRhamMap (degreePieceι X d)
  let α : B ⟶ (degreePiece X d).deRham :=
    ClassicalPrestack.deRhamMap (degreeAtlas Ld hLd.hasFibreDegree)
  let α₀ : B ⟶ Pic := (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
      B ⟶ (degreePiece X 0).deRham) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)
  have hα : IsConservative (underlyingPullback α) := hLd.isConservative_dmodPullback_degreeAtlas
  -- bundles on families, from bundles on the local systems
  have hbase : ∀ {Q : Prestack k} (h : Q ⟶ LanglandsStatement.localSystems X Z)
      {R : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z) Pic) : SSet.{u + 1}) _⦋0⦌},
      pullbackClass (Prestack.prod.lift h (toPoint Q ≫ y))
        (pullbackClass (Prestack.prod.map (𝟙 _) αX) (sheafClass R)) = 1 →
      pullbackClass (Prestack.prod.lift (𝟙 Q) (toPoint Q ≫ y ≫ αX)) (sheafClass
        ((underlyingPullback (Prestack.prod.map h (𝟙 Pic))).app (op ⦋0⦌) R)) = 1 :=
    fun {Q} h R hR => by
    rw [← hR, ← pullbackClass_sheafClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass]
    refine congrArg (fun v => pullbackClass v (sheafClass R)) (Prestack.prod.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, Prestack.prod.map_fst, Prestack.prod.map_fst,
        ← Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Prestack.prod.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, Category.assoc, Prestack.prod.map_snd, Prestack.prod.map_snd,
        ← Category.assoc (Prestack.prod.lift h _), Prestack.prod.lift_snd, Category.comp_id,
        Prestack.prod.lift_snd, Category.assoc]
  have htr : ∀ {Q : Prestack k} (h : Q ⟶ LanglandsStatement.localSystems X Z)
      {R : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z) Pic) : SSet.{u + 1}) _⦋0⦌},
      IsLineBundle _ R → IsMultiplicativeBundle m R →
      pullbackClass (Prestack.prod.lift h (toPoint Q ≫ y))
        (pullbackClass (Prestack.prod.map (𝟙 _) αX) (sheafClass R)) = 1 →
      pullbackClass (Prestack.prod.map h (α ≫ ι)) (sheafClass R) =
          pullbackClass (Prestack.prod.map h α₀) (sheafClass R) ∧
        IsMultiplicativeAlong α (pullbackClass (Prestack.prod.map h ι) (sheafClass R)) :=
    fun {Q} h R hRl hRm hR => by
      let V := (underlyingPullback (Prestack.prod.map h (𝟙 Pic))).app (op ⦋0⦌) R
      have hV : ∀ {Y : Prestack k} (v : Y ⟶ Pic), pullbackClass (Prestack.prod.map (𝟙 Q) v)
          (sheafClass V) = pullbackClass (Prestack.prod.map h v) (sheafClass R) := fun v => by
        rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
          Category.id_comp, Category.comp_id]
      have h₁ : pullbackClass (Prestack.prod.map (𝟙 Q) (α ≫ ι)) (sheafClass V) =
          pullbackClass (Prestack.prod.map (𝟙 Q) α₀) (sheafClass V) :=
        hd Q V (hRl.pullback _) (hRm.pullback h) (hbase h hR)
      have h₂ := pullbackClass_degreeAtlas_mul C r hm hL₀ (hRm.pullback h)
      have h₃ : pullbackClass (Prestack.prod.map (𝟙 Q) α)
          (pullbackClass (Prestack.prod.map h ι) (sheafClass R)) =
            pullbackClass (Prestack.prod.map (𝟙 Q) α₀) (sheafClass V) := by
        rw [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp]
        exact (hV (α ≫ ι)).symm.trans h₁
      refine ⟨(hV _).symm.trans (h₁.trans (hV _)), ?_⟩
      dsimp only [IsMultiplicativeAlong]
      rw [h₃]
      exact h₂
  have hTb : ∀ {Q : Prestack k} (h : Q ⟶ LanglandsStatement.localSystems X Z),
      pullbackClass (Prestack.prod.lift h (toPoint Q ≫ y))
        (pullbackClass (Prestack.prod.map (𝟙 _) αX) (sheafClass T)) = 1 := fun h => by
    rw [show pullbackClass (Prestack.prod.map (𝟙 _) αX) (sheafClass T) = 1 from hTf, map_one]
  have hPf : pullbackClass (Prestack.prod.map (𝟙 _) αX) (sheafClass P) =
      sheafClass (universalBundle L) :=
    (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 hP.2.1)
  -- the test map
  obtain ⟨t, ht⟩ := exists_testMap hf hm p d
  obtain ⟨v, ⟨v, rfl⟩, hvP⟩ := ht hP (s ≫ Ψ)
  obtain ⟨v', -, hvP'⟩ := ht hP' (s ≫ Ψ)
  obtain ⟨w, hw, hwP⟩ := ht hP uO
  have hpull : ∀ {S V Q : Prestack k} (h : S ⟶ Q) (b : V ⟶ (degreePiece X d).deRham)
      (q : Q ⟶ LanglandsStatement.localSystems X Z)
      (R : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z) Pic) : SSet.{u + 1}) _⦋0⦌),
      pullbackClass (Prestack.prod.map h b) (pullbackClass (Prestack.prod.map q ι) (sheafClass R)) =
        pullbackClass (Prestack.prod.map (h ≫ q) (b ≫ ι)) (sheafClass R) := fun h b q R => by
    rw [pullbackClass_pullbackClass, Prestack.prod.map_map]
  have hs : ∀ {Q : Prestack k} (h : Q ⟶ JO), h ≫ s = Prestack.prod.lift h (toPoint Q ≫ π) :=
    fun {Q} h => Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Prestack.prod.lift_fst])
      (by rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, ← Category.assoc,
        toPoint_ext (h ≫ toPoint JO) (toPoint Q)])
  have hσ : ∀ σ : Prestack.point k ⟶ JO, σ ≫ s = Prestack.prod.lift σ π := fun σ => by
    rw [hs, toPoint_ext (toPoint (Prestack.point k)) (𝟙 _), Category.id_comp]
  have hone : pullbackClass (Prestack.prod.map (s ≫ Ψ) ι) (sheafClass T) = 1 := by
    refine eq_one_of_family D u₀ hα (hLd.killsOneClass_degreeAtlas hneg) hdim hJ hO hg
      ((isUnit_sheafClass hT).map _)
      (htr (s ≫ Ψ) hT hTm (hTb _)).2 (fun o => ?_) (fun σ => ?_)
      (c' := pullbackClass (Prestack.prod.map (Prestack.prod.snd J O ≫ uO) ι) (sheafClass P))
      ((isUnit_sheafClass hP.1).map _) (htr (Prestack.prod.snd J O ≫ uO) hP.1 hP.2.2 ?_).2 y t
      (v := Units.val v⁻¹ * v') ?_ fun w' => ?_
    · let h := Prestack.prod.lift (𝟙 J) (toPoint J ≫ o) ≫ s ≫ Ψ
      have e := congrArg (pullbackClass (Prestack.prod.map (𝟙 J) g)) (htr h hT hTm (hTb h)).1
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
        Prestack.prod.map_map, Category.id_comp] at e
      rw [hpull, Category.assoc]
      refine e.trans (Eq.trans ?_ (hK L₀ hL₀ o))
      rw [← hs, Category.assoc]
    · have e := congrArg (pullbackClass (Prestack.prod.lift (toPoint B) (𝟙 B)))
        (htr (Prestack.prod.lift σ π ≫ Ψ) hT hTm (hTb _)).1
      rw [pullbackClass_lift_map, pullbackClass_lift_map, Category.id_comp, Category.id_comp] at e
      rw [pullbackClass_lift_map, Category.assoc, ← Category.assoc σ, hσ]
      exact e.trans (hM L₀ hL₀ σ)
    · rw [hPf]
      exact pullbackClass_lift_point_eq_one hOp _
    · rw [hpull, Category.id_comp, map_mul]
      have e := congrArg (pullbackClass (Prestack.prod.map (s ≫ Ψ) (t ≫ ι))) hPT
      rw [map_mul, hvP, hvP', mul_assoc] at e
      have e' := ((isUnit_sheafClass (hL.1.pullback _)).map _).mul_left_cancel e
      rw [← e', ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    · have e := hcB.twist_ne i hc y hw isUnit_one w'
      rw [map_one, mul_one, ← hwP] at e
      rw [hpull, ← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
      exact e
  -- the classifying stack
  obtain ⟨κ, z, hz, hcov, hft⟩ := hch
  have : SplitMonoCategory (Comod.{u, u, u} k (AddMonoidAlgebra k ℤ)) :=
    Comod.splitMonoCategory_monoidAlgebra k ℤ
  obtain ⟨_, _⟩ := fullyFaithful_pullback_toPoint hζ
  have hcons : IsConservative (underlyingPullback (g ≫ α)) := by
    rw [underlyingPullback_comp]
    exact isConservative_comp hα hg
  have := quasicategory_hoSheaves (degreePiece X d).deRham
  have := quasicategory_hoSheaves F
  refine eq_one_of_test (isPerfectArtinStack_classifyingStack hζ) π (π := g ≫ α)
    hcons.reflectsIsomorphisms_hoFunctor (isPerfectArtinStack_prod_of_perfect hJ hO) ?_ ?_
  · rw [hpull, Category.id_comp]
    refine pullbackClass_quotient_eq_one hq hζ hL hπ uJ uO Ψ hU hf hm hP hP' hLd hT hPT g hDF hz
      hcov hft ?_
    have e := congrArg (pullbackClass (Prestack.prod.map (𝟙 JO) (g ≫ α))) hone
    rwa [hpull, Category.id_comp, map_one] at e
  · rw [hpull, Category.id_comp]
    refine Eq.trans
      (congrArg (fun q => pullbackClass (Prestack.prod.map q ι) (sheafClass T)) ?_) hone
    rw [← Category.assoc]
    refine congrArg (· ≫ Ψ) (Prestack.prod.hom_ext ?_ ?_)
    · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd, Prestack.prod.lift_fst]
    · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_fst, Prestack.prod.lift_snd]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
