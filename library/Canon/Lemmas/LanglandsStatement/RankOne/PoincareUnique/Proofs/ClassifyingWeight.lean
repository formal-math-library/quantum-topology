import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.UniversalMaps
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleMap
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.ClassifiedPowers
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.FamilyFunctors
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.PointLines
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.SchemeClasses
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Assembly

/-!
# Line bundles on the classifying stack are detected on a curve

Line bundles on the classifying stack of `𝔾ₘ` are the powers of the tautological one.  So one that
is trivial along a line bundle of infinite order on a curve is trivial.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsSpectral.RankOne.eq_one_of_torsorPoints`: for stacks of torsors.
* `LanglandsSpectral.RankOne.eq_one_of_bundleMap`: for line bundles on algebras.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.LineBundleTensor (bundlePrestack)
open ClassicalLanglands (schemePrestack)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsTheory.BunPicard (ReachesPoints isIso_of_isHomLift_id)
open SatakeTheory.DerivedFoundations (exists_torsorsMap_isClassifyingStack isUniversalMapTo_torsors
  exists_isAugmentedCechConerve_conerveDiagram)

noncomputable section

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k}

/-- Derived stacks are local along an equivalence of prestacks and the extension of its target. -/
theorem isLocalAlong_animatedPointsMap_comp_toPrestackUnit {T : ClassicalPrestack k}
    (D : T.toBasedCategory ⥤ᵇ V.toBasedCategory) [D.toFunctor.Full] [D.toFunctor.Faithful]
    (hD : ReachesPoints D) {Y : Over (animatedAlgebras k : SSet.{u + 1})} (hY : IsDerivedStack Y) :
    IsLocalAlong (animatedPointsMap D ≫ V.toPrestackUnit) Y := by
  refine (isLocalAlong_animatedPointsMap exists_isAugmentedCechConerve_conerveDiagram D
    (fun y => ?_) hY).comp (V.isLocalAlong_toPrestackUnit hY.1)
  obtain ⟨x, φ, hφ⟩ := hD y
  have := isIso_of_isHomLift_id V φ (R := V.p.obj y)
  have h := ConcreteCategory.bijective_of_isIso (V.p.map (inv φ))
  exact ⟨x, inv φ, RingHom.Etale.of_bijective h, RingHom.FaithfullyFlat.of_bijective h⟩

/-- **Line bundles on a prestack** come from its derived stack. -/
theorem exists_isLineBundle_pullbackClass_eq {Y W : Prestack k} {f : Y ⟶ W}
    (hf : IsUniversalMapTo IsDerivedStack f.hom) {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle Y M) :
    ∃ N : (QCoh W : SSet.{u + 1}) _⦋0⦌, IsLineBundle W N ∧
      pullbackClass f (sheafClass N) = sheafClass M := by
  have hb := bijective_pullbackClass_of_isLocalAlong (f := f) fun V hV => hf.2.2 V hV.1 hV
  have hc {N : (QCoh W : SSet.{u + 1}) _⦋0⦌} {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
      (hM : IsConnectiveSheaf Y M) (h : pullbackClass f (sheafClass N) = sheafClass M) :
      IsConnectiveSheaf W N := by
    rw [pullbackClass_sheafClass, sheafClass_eq_iff] at h
    exact isConnectiveSheaf_of_pullback hf (Category.id_comp f.hom)
      (mem_connectiveSheaves_of_iso h.some hM)
  obtain ⟨hMc, M', hMc', hMM'⟩ := isLineBundle_iff_sheafClass.1 hM
  obtain ⟨c, hcM⟩ := hb.2 (sheafClass M)
  obtain ⟨c', hcM'⟩ := hb.2 (sheafClass M')
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨N', rfl⟩ := exists_sheafClass_eq c'
  exact ⟨N, isLineBundle_iff_sheafClass.2 ⟨hc hMc hcM, N', hc hMc' hcM',
    hb.1 (by rw [map_mul, hcM, hcM', hMM', map_one])⟩, hcM⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
variable (X) in
/-- A curve has a rational point. -/
theorem nonempty_curvePoint : Nonempty (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨z, -, hz⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X.left))
  exact ⟨(exists_point_closedPoint ⟨z, mem_closedPoints_iff.2 hz⟩).choose⟩

/-- **A line bundle on a stack of torsors** that is trivial along a torsor on a curve with a line
of infinite order is trivial. -/
theorem eq_one_of_torsorPoints [Algebra.Smooth k (LaurentPolynomial k)]
    (D : (torsors k (LaurentPolynomial k)).toBasedCategory ⥤ᵇ V.toBasedCategory)
    [D.toFunctor.Full] [D.toFunctor.Faithful] (hD : ReachesPoints D)
    (P : SchemeTorsor (multiplicativeGroup k) X)
    (hP : ∀ n : ℤ, Scheme.LineClass.mk _ P.isInvertible_characterLine ^ n = 1 → n = 0)
    {b : (schemePrestack X).toBasedCategory ⥤ᵇ V.toBasedCategory}
    (α : b ⟶ BasedFunctor.comp (torsorPoints P) D)
    {M : (QCoh V.toPrestack : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle _ M)
    (h : pullbackClass (toPrestackMap b) (sheafClass M) = 1) : sheafClass M = 1 := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hdg := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Δ⟩ := DiscreteHomotopy.nonempty (k := k)
  -- the classifying stack, with its map from `V`
  obtain ⟨Z, ζ, hζ, L, hL⟩ := LanglandsStatement.exists_classifyingStack_generatingLineBundle k
  have hZ : IsDerivedStack Z.obj := hζ.2.1
  have hZc := hZ.1.isCoCartesianFibration
  obtain ⟨ψt, hψt⟩ := exists_torsorsMap_isClassifyingStack hζ
  obtain ⟨β₀, hβ₀⟩ := (isLocalAlong_animatedPointsMap_comp_toPrestackUnit D hD
    hZ).exists_comp_areNaturallyEquivalentOver hZ.1 ψt
  let β : V.toPrestack ⟶ Z := ObjectProperty.homMk β₀
  have hβ : IsUniversalMapTo IsDerivedStack β.hom := by
    refine ⟨hZ.1, hZ, fun W hW hW' => ?_⟩
    exact IsLocalAlong.of_comp_left (isLocalAlong_animatedPointsMap_comp_toPrestackUnit D hD hW')
      (IsLocalAlong.of_areNaturallyEquivalentOver hW
        (CatTransfer.areNaturallyEquivalentOver_symm hZc hβ₀)
          ((isUniversalMapTo_torsors hζ ψt hψt).2.2 W hW hW'))
  obtain ⟨N, hN, hNM⟩ := exists_isLineBundle_pullbackClass_eq hβ hM
  obtain ⟨u, hu, -⟩ := hL.1.exists_sheafClass_zpow
  obtain ⟨d, hd⟩ := RK1.exists_zpow_of_isLineBundle hL hu hN
  -- the map of the torsor from the stack of the curve
  obtain ⟨F, θ, hθ⟩ : ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, IsUniversalMapTo IsDerivedStack (θ.app X) :=
    exists_schemeStacks k (𝟭 (Over (Spec (CommRingCat.of k))))
  obtain ⟨g, hg⟩ := exists_isTorsorMap θ ψt hθ hZ P
  obtain ⟨μ, hμ⟩ := (schemePrestack X).exists_toPrestackUnit_comp_eq (U := F.obj X) (θ.app X)
  have hμb : Function.Bijective (pullbackClass μ) :=
    bijective_pullbackClass_of_isLocalAlong fun W hW => IsLocalAlong.of_comp_left
      (isLocalAlong_toPrestackUnit _ hW.1) (hμ ▸ (hθ X).2.2 W hW.1 hW)
  have e : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (toPrestackMap b ≫ β))
      (Prestack.Hom.points (μ ≫ g)) := by
    have := Z.property.innerFibration
    let G := BasedFunctor.comp (torsorPoints P) D
    refine CatTransfer.areNaturallyEquivalentOver_trans hZc
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.proj) (Prestack.Hom.points β)
        (Prestack.Hom.points_proj β) (areNaturallyEquivalentOver_toPrestackMap α)) ?_
    refine ((schemePrestack X).isLocalAlong_toPrestackUnit Z.property).areNaturallyEquivalentOver
      Z.property (f := (toPrestackMap G ≫ β).hom) (f' := (μ ≫ g).hom) ?_
    have e₁ : (schemePrestack X).toPrestackUnit ≫ (toPrestackMap G ≫ β).hom =
        animatedPointsMap (torsorPoints P) ≫ (animatedPointsMap D ≫ V.toPrestackUnit) ≫ β₀ := by
      have e₀ : animatedPointsMap G = animatedPointsMap (torsorPoints P) ≫ animatedPointsMap D :=
        rfl
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ β₀) (toPrestackUnit_naturality G)).trans ?_)
      rw [e₀]
      simp only [Category.assoc]
    have e₂ : (schemePrestack X).toPrestackUnit ≫ (μ ≫ g).hom = θ.app X ≫ g.hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) hμ)
    rw [e₁, e₂]
    exact CatTransfer.areNaturallyEquivalentOver_trans hZc
      (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (pointTorsors P)) hβ₀)
        (CatTransfer.areNaturallyEquivalentOver_symm hZc hg)
  have hgN : pullbackClass g (sheafClass N) = 1 := by
    refine hμb.1 ((pullbackClass_pullbackClass _ _ _).trans ?_)
    refine (DFunLike.congr_fun (pullbackClass_eq_of_areNaturallyEquivalentOver e) _).symm.trans ?_
    refine (pullbackClass_pullbackClass _ _ _).symm.trans ?_
    rw [hNM, h, map_one]
  -- along this map the generator is the line of the torsor or its inverse
  obtain ⟨E', L', q, hq, v, Φ, ⟨hΦ, hn, huc⟩, -⟩ :=
    exists_schemeStackEquivalences_single hdg F θ hθ Δ
  obtain ⟨ψ, hψ, hψs, hψn, -⟩ := exists_lineClasses_schemeStack hdg F θ hθ hq hΦ hn huc
  let X₀ : (qcsSchemes k).FullSubcategory := ⟨X, ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨x⟩ := nonempty_curvePoint X
  obtain ⟨γ, hγ, hγn, hγ1⟩ := exists_classifiedClasses hθ hZ hψ hψs hψn hL.1 (ψt := ψt)
  obtain ⟨n, hn₁, hγX⟩ := exists_sign_classifiedClasses hθ hζ hψt hψ hψn hL hγ hγn hγ1 X₀
    (ObjectProperty.homMk x)
  let a : X₀.obj.left.LineClass := Scheme.LineClass.mk _ P.isInvertible_characterLine
  have ha : (ψ X₀).toHomUnits (a ^ n) = Units.map (pullbackClass g : SheafClasses Z →* _) u :=
    Units.ext ((congrArg (ψ X₀) (hγX a)).symm.trans ((hγ X₀ P g hg).trans
      (congrArg (pullbackClass g) hu.symm)))
  have h₁ : a ^ (n * d) = 1 := by
    refine hψ X₀ (Eq.trans ?_ (map_one (ψ X₀)).symm)
    have h₂ : (ψ X₀).toHomUnits (a ^ (n * d)) = Units.map (pullbackClass g : SheafClasses Z →* _)
        (u ^ d) := by
      rw [zpow_mul, map_zpow, ha, map_zpow]
    refine (congrArg Units.val h₂).trans ?_
    rw [← hgN, hd]
    rfl
  obtain rfl : d = 0 := by
    rcases mul_eq_zero.1 (hP _ h₁) with h₀ | h₀
    · rcases hn₁ with rfl | rfl <;> simp at h₀
    · exact h₀
  rw [← hNM, hd, zpow_zero, Units.val_one, map_one]

/-- **A line bundle on the classifying stack** that is trivial along a line bundle of infinite order
on a curve is trivial. -/
theorem eq_one_of_bundleMap {N : X.left.Modules} (hN : N.IsInvertible)
    (hn : ∀ n : ℤ, Scheme.LineClass.mk N hN ^ n = 1 → n = 0)
    {M : (QCoh (toPrestack (k := k) (RK1.classifyingGm (CommRingCat.of k))) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle _ M)
    (h : pullbackClass (toPrestackMap (k := k) (CurveClasses.bundleMap hN)) (sheafClass M) = 1) :
    sheafClass M = 1 := by
  have : Algebra.Smooth k (LaurentPolynomial k) := HopfAlgebra.smooth_of_charZero
  obtain ⟨P, ⟨i⟩⟩ := SchemeTorsor.exists_characterLine_iso hN
  have hP (n : ℤ) (e : Scheme.LineClass.mk _ P.isInvertible_characterLine ^ n = 1) : n = 0 :=
    hn n ((congrArg (· ^ n) (Scheme.LineClass.mk_eq_mk_iff.2 ⟨i.symm⟩)).trans e)
  have key : ∀ (V : ClassicalPrestack k) (_ : bundlePrestack (Over.forget _) (specAlgebra k) = V)
      (b : (schemePrestack X).toBasedCategory ⥤ᵇ V.toBasedCategory)
      (_ : HEq b (ofElementsMap (P := (Scheme.schemePoints (CommRingCat.of k)).obj X)
        (specAlgebra k) (lineBundleStack (Over.forget (Spec (CommRingCat.of k))))
        (fun _ => inferInstanceAs (IsGroupoid (Core _))) (d₀ := op X) ⟨⟨N, hN⟩⟩ pointBase
        pointBase_comp))
      {M : (QCoh V.toPrestack : SSet.{u + 1}) _⦋0⦌} (_ : IsLineBundle _ M)
      (_ : pullbackClass (toPrestackMap b) (sheafClass M) = 1), sheafClass M = 1 := by
    rintro _ rfl b hb M hM h
    obtain rfl := eq_of_heq hb
    obtain ⟨α₁⟩ := nonempty_ofElementsMap_hom_of_iso (specAlgebra k)
      (lineBundleStack (Over.forget (Spec (CommRingCat.of k))))
      (fun _ => inferInstanceAs (IsGroupoid (Core _))) (c := ⟨⟨N, hN⟩⟩) (c' := characterPoint P)
      (Core.isoMk (ObjectProperty.isoMk _ i.symm))
      (P := (Scheme.schemePoints (CommRingCat.of k)).obj X) pointBase pointBase_comp
    obtain ⟨α₂⟩ := nonempty_characterLines_hom P
    exact eq_one_of_torsorPoints (torsorLines k) reachesPoints_torsorLines P hP (α₁ ≫ α₂) hM h
  exact key (RK1.classifyingGm (CommRingCat.of k)) rfl (CurveClasses.bundleMap hN) HEq.rfl hM h

end LanglandsSpectral.RankOne

end
