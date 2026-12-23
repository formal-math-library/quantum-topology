import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiMapExists
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.DegreePieces
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.DerivedTriviality
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ModelLaws
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PicardUnique
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.Unique
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.ForgetClasses
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.WeilPoincare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# The Poincaré bundle of the local systems of rank one is the Weil pairing with a connection

For a curve `X` let `LS` be the local systems of rank one.  There is one Poincaré bundle on
`LS × Pic_dR`, up to isomorphism.  On `LS × Pic` it is the inverse image of the Poincaré bundle on
`Maps(X, pt/𝔾ₘ) × Pic`, given by the Weil pairing, under the map that forgets connections.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.2.

## Main results

* `LanglandsStatement.pullbackClass_toDeRham_eq`: the bundle without its connection along `Pic`.
* `LanglandsStatement.exists_isPoincareBundle_iff`: Poincaré bundles are the Weil pairing, with a
  connection on `LS × Pic_dR`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat Opposite

namespace LanglandsStatement

open ClassicalLanglands ClassicalPrestack DerivedGeometry.Prestack LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **The Poincaré bundle without its connection along `Pic`** is the inverse image of a Poincaré
bundle of line bundles on the curve. -/
theorem pullbackClass_toDeRham_eq (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {P : (QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hP : IsPoincareBundle L a m P)
    {N : (QCoh (Prestack.prod (maps (schemePrestack X).toPrestack Z)
      (picardPrestack X).toPrestack) : SSet.{u + 1}) _⦋0⦌} (hN : IsPoincareBundle L a m N) :
    pullbackClass (Prestack.prod.map (𝟙 _) (picardPrestack X).toDeRham) (sheafClass P) =
      pullbackClass (Prestack.prod.map (forgetConnection X Z) (𝟙 _)) (sheafClass N) := by
  have hL := hP.2.1
  have ha := hP.2.2.1
  have hm : IsTensorMap m := hP.2.2.2.1
  have hP' : HasPoincareLaws L a m P := hP.2.2.2.2
  obtain ⟨hPl, hP₁, hP₂⟩ := (isPoincareBundle_iff_sheafClass (.inr rfl) hζ hL ha hm P).1 hP
  obtain ⟨hNl, hN₁, hN₂⟩ := (isPoincareBundle_iff_sheafClass (.inl rfl) hζ hL ha hm N).1 hN
  have hρ {U : Prestack k} (u : U ⟶ (picardPrestack X).toPrestack) :
      pullbackClass (Prestack.prod.map (𝟙 _) u)
          (pullbackClass (Prestack.prod.map (forgetConnection X Z) (𝟙 _)) (sheafClass N)) =
        pullbackClass (Prestack.prod.map (forgetConnection X Z) (𝟙 _))
          (pullbackClass (Prestack.prod.map (𝟙 _) u) (sheafClass N)) := by
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
      Prestack.prod.map_map, Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
  obtain ⟨Q, -, hcb, hc⟩ := exists_isPoincareQuotient
    (M := (underlyingPullback (Prestack.prod.map (𝟙 _) (picardPrestack X).toDeRham)).app _ P)
    (N := (underlyingPullback (Prestack.prod.map (forgetConnection X Z) (𝟙 _))).app _ N)
    (hPl.pullback _) (hNl.pullback _) ha hm (by
      rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, hρ, pullbackClass_toDeRham_comm]
      exact (congrArg _ hP₁).trans ((pullbackClass_toDeRham_universalBundle X L).trans
        (congrArg _ hN₁.symm))) (by
      simp only [← pullbackClass_sheafClass, pullbackClass_toDeRham_comm, ← map_mul]
      exact congrArg _ hP₂) (by
      rw [← pullbackClass_sheafClass, hρ, hρ, hρ, ← map_mul]
      exact congrArg _ hN₂)
  rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass] at hcb
  suffices h : sheafClass Q = 1 by rw [← hcb, h, one_mul]
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hf : HasPointValues a := by
    obtain ⟨M, hM, e, i⟩ := ha
    exact IsAbelJacobiMap.hasPointValues ⟨⟨M, hM⟩, e, i⟩
  obtain ⟨p, C, A, W, r, J, O, θ, π, u₀, Ψ, ⟨_, n, hdim⟩, ⟨_, hs, _, _⟩, ⟨hθ, hJ, _, _⟩, ⟨D⟩,
    hconst, hΨ, hbase, -⟩ := SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_localSystems_product X
      hq hζ hL hf hm.hasTensorValues hP'
  have hs (o : Prestack.point k ⟶ O) : pullbackClass (Prestack.prod.map (Prestack.prod.lift
      (Prestack.prod.lift (Prestack.prod.fst J Z) (toPoint _ ≫ o)) (Prestack.prod.snd J Z) ≫ Ψ)
        (𝟙 _)) (sheafClass Q) = 1 := by
    obtain ⟨β, hβ⟩ := exists_isUniversalMapTo_prod hζ hθ
    refine (StackLine.bijective_pullbackClass_pairs hβ _).1 ?_
    rw [pullbackClass_pullbackClass, ← toPrestackPairs_comp, map_one]
    exact (hc _ _).eq_one_scheme_timesGm ⟨inferInstance, inferInstance⟩
  have hi : LanglandsSpectral.InjectiveOnShift (maps (schemePrestack X).toPrestack Z).obj 1 := by
    have := RankOne.smooth_laurentPolynomial (k := k)
    simpa using injectiveOnShift_maps_curve X hζ.2.1
      (SatakeTheory.RankOne.DerivedGeometry.isPostnikovLocal_classifyingStack hζ)
      (fun n => SatakeTheory.RankOne.LanglandsSpectral.injectiveOnShift_classifyingStack hζ
        n.cast_nonneg) 0
  refine RankOne.eq_of_degreePieces _ (c := sheafClass Q) (c' := 1) fun d =>
    (SatakeTheory.RankOne.LanglandsSpectral.RK1.eq_one_of_isEquivalenceOver hΨ
      (SatakeTheory.RankOne.LanglandsSpectral.RK1.eq_one_of_product D u₀ hf hm.hasTensorValues hζ π
        hJ Ψ C r hdim hP'.1 hP'.2.2 ?_
          ((SatakeTheory.RankOne.LanglandsSpectral.RK1.isUnit_sheafClass hNl).map _)
            (fun o => ?_) hcb hs d)).trans (map_one _).symm
  · have h : pullbackClass (Prestack.prod.map (𝟙 (localSystems X Z)) (deRhamMap a))
        (sheafClass P) = sheafClass (universalBundle L) := hP₁
    refine Eq.trans ?_ ((SatakeTheory.RankOne.DerivedGeometry.Prestack.pullbackClass_lift_map
      _ _ _ _ _).symm.trans ((congrArg _ h).trans hbase))
    rw [Category.comp_id]
    exact congrArg (fun t => pullbackClass (Prestack.prod.lift _ t) (sheafClass P))
      (Category.assoc _ _ _).symm
  · let v := Prestack.prod.lift (Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O)) (toPoint O ≫ π) ≫ Ψ
    have h := SatakeTheory.RankOne.LanglandsSpectral.pullbackClass_prodMap_eq
      (Y := (picardPrestack X).toPrestack) (hconst hi o (v ≫ forgetConnection X Z))
    change pullbackClass (Prestack.prod.map v (𝟙 _)) (pullbackClass _ _) =
      pullbackClass (Prestack.prod.map (toPoint O ≫ o ≫ v) (𝟙 _)) (pullbackClass _ _)
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
      Prestack.prod.map_map, Category.comp_id]
    exact DFunLike.congr_fun h (sheafClass N)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A sheaf isomorphic to a Poincaré bundle is one. -/
theorem IsPoincareBundle.of_iso {D : ClassicalPrestack k → Prestack k}
    {t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham}
    {P P' : (QCoh (Prestack.prod (maps (D (schemePrestack X)) Z) (D (picardPrestack X))) :
      SSet.{u + 1}) _⦋0⦌} (h : IsPoincareBundle L a m P t)
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) (e : hoObj P' ≅ hoObj P) :
    IsPoincareBundle L a m P' t := by
  have hi := isPoincareBundle_iff_sheafClass t hζ h.2.1 h.2.2.1 h.2.2.2.1
  obtain ⟨hP, h'⟩ := (hi P).1 h
  rw [hi, sheafClass_eq_iff.2 ⟨e⟩]
  exact ⟨hP.of_iso e, h'⟩

/-- **Poincaré bundles are given by the Weil pairing**, on `LS × Pic_dR` with a connection.  Let `Z`
be the classifying stack of the multiplicative group and `w : Maps(X, Z) × Pic ⟶ Z` the Weil pairing
of line bundles on the curve, as in `exists_isPoincareBundle_iff_weilLine`.  There is a line bundle
`P₀` on `LS × Pic_dR` such that

* `P₀` without its connection, on `LS × Pic`, is the inverse image of `w^* L` under the map
  `LS ⟶ Maps(X, Z)` that forgets connections;
* `P₀` along the Abel–Jacobi map, on `LS × X_dR`, is the universal local system; as `P₀` is
  multiplicative, this fixes its connection;
* a sheaf on `Maps(X, Z) × Pic` is a Poincaré bundle if and only if it is isomorphic to `w^* L`;
* a sheaf on `LS × Pic_dR` is a Poincaré bundle if and only if it is isomorphic to `P₀`. -/
theorem exists_isPoincareBundle_iff (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hL : IsGeneratingLineBundle Z L) (ha : IsDiagonalMap a) (hm : IsTensorMap m) :
    ∃ (j : (linePrestack k).toPrestack ⟶ Z)
      (β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z)
      (w : Prestack.prod (maps (schemePrestack X).toPrestack Z) (picardPrestack X).toPrestack ⟶ Z)
      (P₀ : (QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
        SSet.{u + 1}) _⦋0⦌),
      IsUniversalMapTo IsDerivedStack j.hom ∧
      AreNaturallyEquivalentOver Z.obj.hom (animatedPointsMap (classifyingToLines k) ≫
        (linePrestack k).toPrestackUnit ≫ j.hom).left ζ.left ∧
      IsUniversalMapTo IsDerivedStack β.hom ∧
      AreNaturallyEquivalentOver Z.proj
        (Prestack.Hom.points (toPrestackPairs β (schemePrestack X) ≫
          ObjectProperty.homMk (mappingFibration.eval (schemePrestack X).toPrestack.obj Z.obj)))
        (Prestack.Hom.points ((fibreLine X).classify j)) ∧
      AreNaturallyEquivalentOver Z.proj
        (Prestack.Hom.points (toPrestackPairs β (picardPrestack X) ≫ w))
        (Prestack.Hom.points ((weilLine X).classify j)) ∧
      Nonempty (hoObj ((underlyingPullback
          (Prestack.prod.map (𝟙 _) (picardPrestack X).toDeRham)).app _ P₀) ≅
        hoObj ((underlyingPullback (Prestack.prod.map (forgetConnection X Z) (𝟙 _) ≫ w)).app _ L)) ∧
      Nonempty (hoObj ((underlyingPullback (Prestack.prod.map (𝟙 _) (deRhamMap a))).app _ P₀) ≅
        hoObj (universalBundle L)) ∧
      (∀ P, IsPoincareBundle L a m P (.inl rfl) ↔
        Nonempty (hoObj P ≅ hoObj ((underlyingPullback w).app _ L))) ∧
      ∀ P, IsPoincareBundle L a m P (.inr rfl) ↔ Nonempty (hoObj P ≅ hoObj P₀) := by
  have hf : HasPointValues a := by
    obtain ⟨M, hM, e, i⟩ := ha
    exact IsAbelJacobiMap.hasPointValues ⟨⟨M, hM⟩, e, i⟩
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := LanglandsSpectral.geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨j, hj, hjζ⟩ := exists_linesMap hζ
  obtain ⟨β, hβ, hβe⟩ := exists_bundleMap X hζ hj
  obtain ⟨w, hw⟩ := StackLine.exists_comp_classify hβ hj (weilLine X)
  have h := isPoincareBundle_iff_of_weilLine hζ hL ha hm hj
    (fun V => (StackLine.bijective_pullbackClass_pairs hβ V).1) hβe (hL.1.pullback w) (by
      rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass,
        pullbackClass_eq_of_areNaturallyEquivalentOver hw]
      rfl)
  have hN := (h _).2 ⟨Iso.refl _⟩
  obtain ⟨P₀, hP⟩ := SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_hasPoincareLaws X hζ hL hf
    hm.hasTensorValues
  have hP' : IsPoincareBundle L a m P₀ := ⟨hN.1, hL, ha, hm, hP⟩
  refine ⟨j, β, w, P₀, hj, hjζ, hβ, hβe, hw, ?_, hP.2.1, h,
    fun P => ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩⟩
  · rw [← sheafClass_eq_iff, ← pullbackClass_sheafClass, pullbackClass_toDeRham_eq hζ hP' hN,
      ← pullbackClass_sheafClass, pullbackClass_pullbackClass, pullbackClass_sheafClass]
  · exact SatakeTheory.RankOne.LanglandsSpectral.RK1.nonempty_iso_of_hasPoincareLaws X hζ hL hf
      hm.hasTensorValues h.2.2.2.2 hP
  · exact hP'.of_iso hζ e

end LanglandsStatement

end
