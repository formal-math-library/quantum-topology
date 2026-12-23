import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CrystalChartValues
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CrystalComplexes
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.StratumTriangle
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Left orthogonals of coconnective crystals are connective at charts

A crystal on a smooth separated scheme of finite type without maps to the crystals that have no
homology in degrees at least zero at the smooth charts is connective at them: it comes from a
complex of D-modules, whose truncation in positive cohomological degrees is such a target.

## Main results

* `LanglandsTheory.CrystalPoint.isConnectiveAt_of_leftOrthogonal_charts`: connectivity at charts.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat qcInclusion)
open SatakeTheory.SmoothCrystalsLight (openSectionsComplex toLandsIn)

noncomputable section

namespace LanglandsTheory.CrystalPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra SmoothCrystals.functionsModule
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Maps with one image under a localisation have one image under each functor inverting its
maps. -/
theorem map_eq_of_map_eq {A B D : Type*} [Category A] [Category B] [Category D] (G : A ⥤ B)
    (W : MorphismProperty A) [G.IsLocalization W] {H : A ⥤ D} (hH : W.IsInvertedBy H) {x y : A}
    {f g : x ⟶ y} (h : G.map f = G.map g) : H.map f = H.map g := by
  rw [← NatIso.naturality_1 (Localization.fac H hH G) f,
    ← NatIso.naturality_1 (Localization.fac H hH G) g, Functor.comp_map, Functor.comp_map, h]

variable {k : Type u} [Field k] [CharZero k] (X : (smoothSeparatedFiniteType k).FullSubcategory)

/-- At a smooth chart the crystal of a complex has no homology in a degree in which the complex
has no cohomology. -/
theorem homologyVanishes_valueTuple_chart
    {L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hL : ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
      (∀ a, ((tupleOf ((SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalFamily X).app
          (op ⦋0⦌) (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
            (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n)
    {c : ReductionPoint X.obj} (hs : Algebra.Smooth k c.1.obj) (hc : IsOpenImmersion c.2.left)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) {n : ℤ}
    (hK : ((fromKFlat X.obj).obj K).ExactAt (-n)) :
    ∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
      (dgPoint ((ofReductionPoint X.obj).obj c))).obj a).toDGModule.HomologyVanishes n := by
  have : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  obtain ⟨W, hW, x, hx, hxc⟩ := SmoothCrystals.exists_toLandsIn_eq_of_chart c hc
  refine hL K c n ?_
  have := SmoothCrystals.smooth_functions (k := k) hW
  have h := SmoothCrystals.homologyVanishes_crystalFamily_landsInPairs hW (x, K)
    (RingHom.Flat.of_bijective hx) (n := n) (show HomologicalComplex.ExactAt
      ((((SmoothCrystals.openSections hW).mapHomologicalComplex _).obj ((fromKFlat X.obj).obj K)))
        (-n) from ShortComplex.Exact.map hK (SmoothCrystals.openSections hW))
  have he : (SatakeTheory.SmoothCrystalsLight.landsInPairs hW).obj (x, K) = (c, K) := Prod.ext hxc rfl
  rw [he] at h
  exact h

/-- **A crystal left orthogonal to the crystals that are strictly coconnective at charts is
connective at charts.** -/
theorem isConnectiveAt_of_leftOrthogonal_charts (hT : InfinityCat.IsEquivalence (toAnimated k))
    (F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ C : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌,
      (∀ c : ReductionPoint X.obj, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
        ∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple (schemePrestack X.obj).deRham C
          (dgPoint ((ofReductionPoint X.obj).obj c))).obj a).toDGModule.HomologyVanishes n) →
      Subsingleton (hoObj F ⟶ hoObj C))
    {c : ReductionPoint X.obj} (hs : Algebra.Smooth k c.1.obj) (hc : IsOpenImmersion c.2.left) :
    IsConnectiveAt F ((ofReductionPoint X.obj).obj c) := by
  have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
  have : X.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType X.property
  have := X.property.2.2
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨L, hloc, hL⟩ := exists_crystalLocalization X hT
  let W := (qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)
  let G : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤ _ :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
  have : G.IsLocalization W := isLocalization_nerveToHo_comp hloc
  have := Localization.essSurj G W
  let K := G.objPreimage (hoObj F)
  let e : G.obj K ≅ hoObj F := G.objObjPreimageIso (hoObj F)
  obtain ⟨R, S, r, t, hS, hr, ht⟩ :=
    SmoothCrystals.exists_kFlatResolution_zigzag (X := X.obj)
  let M := (fromKFlat X.obj).obj K
  let π : M ⟶ CochainComplex.truncGE M 1 := M.πTruncGE 1
  let T := CochainComplex.truncGE M 1
  have hq : ∀ {A B : CochainComplex (DModule X.obj) ℤ} (f : A ⟶ B), qcQuasiIso X.obj f →
      QuasiIso f := fun f hf => by
    have : (isQuasicoherentDModule X.obj).ι.PreservesHomology :=
      { preservesKernels := fun {_ _} _ => (isQuasicoherentDModule X.obj).preservesKernels_ι _
        preservesCokernels := fun {_ _} _ =>
          (isQuasicoherentDModule X.obj).preservesCokernels_ι _ }
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
      (isQuasicoherentDModule X.obj).ι).1 ((HomologicalComplex.mem_quasiIso_iff _).1 hf)
  have hiso : ∀ {A B : CochainComplex (DModule X.obj) ℤ} (f : A ⟶ B), qcQuasiIso X.obj f →
      ∀ m, IsIso (HomologicalComplex.homologyMap f m) := fun {A B} f hf m => by
    have : QuasiIsoAt f m := (hq f hf).quasiIsoAt m
    infer_instance
  have hval := fun (c : ReductionPoint X.obj) (hs : Algebra.Smooth k c.1.obj)
    (hc : IsOpenImmersion c.2.left) => homologyVanishes_valueTuple_chart X hL hs hc
  have hC : Subsingleton (hoObj F ⟶ G.obj (R.obj T)) := by
    refine h _ fun c hs hc a n hn => hval c hs hc (R.obj T) ?_ a
    have hT' : T.ExactAt (-n) := CochainComplex.exactAt_of_isGE T 1 (-n) (by omega)
    rw [HomologicalComplex.exactAt_iff_isZero_homology] at hT' ⊢
    exact hT'.of_iso (@asIso _ _ _ _ (HomologicalComplex.homologyMap (r.app T) (-n))
      (hiso _ (hr T) _) ≪≫
      (@asIso _ _ _ _ (HomologicalComplex.homologyMap (t.app T) (-n)) (hiso _ (ht T) _)).symm)
  let K₁ : (isKFlatDModuleComplex X.obj).FullSubcategory :=
    ⟨(qcInclusion X.obj).obj (S.obj M), hS M K.property⟩
  let σ : K ⟶ K₁ := ObjectProperty.homMk ((qcInclusion X.obj).map (t.app M))
  let τ : R.obj M ⟶ K₁ := ObjectProperty.homMk ((qcInclusion X.obj).map (r.app M))
  have : IsIso (G.map σ) := Localization.inverts G W σ (ht M)
  have : IsIso (G.map τ) := Localization.inverts G W τ (hr M)
  have heq : G.map (R.map π) = G.map (R.map 0) :=
    (cancel_epi (e.inv ≫ G.map σ ≫ inv (G.map τ))).1 (Subsingleton.elim _ _)
  have hinv : ∀ m : ℤ, W.IsInvertedBy (fromKFlat X.obj ⋙
      HomologicalComplex.homologyFunctor (DModule X.obj) (ComplexShape.up ℤ) m) := fun m A B f hf =>
    hiso _ hf m
  have hM : ∀ m : ℤ, 1 ≤ m → M.ExactAt m := by
    intro m hm
    let H := HomologicalComplex.homologyFunctor (DModule X.obj) (ComplexShape.up ℤ) m
    have hmap : H.map ((fromKFlat X.obj).map (R.map π)) =
        H.map ((fromKFlat X.obj).map (R.map 0)) := map_eq_of_map_eq G W (hinv m) heq
    have key : ∀ f : M ⟶ T, H.map ((fromKFlat X.obj).map (R.map f)) ≫ H.map (r.app T) =
        H.map (r.app M) ≫ H.map (S.map f) := fun f =>
      (H.map_comp _ _).symm.trans ((congrArg H.map (r.naturality f)).trans (H.map_comp _ _))
    have key' : ∀ f : M ⟶ T, H.map f ≫ H.map (t.app T) = H.map (t.app M) ≫ H.map (S.map f) :=
      fun f => (H.map_comp _ _).symm.trans ((congrArg H.map (t.naturality f)).trans
        (H.map_comp _ _))
    have hS' : H.map (S.map π) = H.map (S.map 0) := by
      have : IsIso (H.map (r.app M)) :=
        hiso _ (hr M) m
      rw [← cancel_epi (H.map (r.app M)), ← key, ← key, hmap]
    have hπ : H.map π = H.map 0 := by
      have : IsIso (H.map (t.app T)) :=
        hiso _ (ht T) m
      rw [← cancel_mono (H.map (t.app T)), key', key', hS']
    have : QuasiIsoAt π m := CochainComplex.quasiIsoAt_πTruncGE M 1 m hm
    have hz : HomologicalComplex.homologyMap π m = 0 := hπ.trans (H.map_zero M T)
    rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
    exact (IsIso.hom_inv_id _).symm.trans ((congrArg
      (· ≫ inv (HomologicalComplex.homologyMap π m)) hz).trans zero_comp)
  intro a n hn
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, (dgPoints.algebra (schemePrestack X.obj).deRham).app _
      (dgPoint ((ofReductionPoint X.obj).obj c)) = algebraVertex R₀ :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  exact (forall_homologyVanishes_iff_of_iso hR₀
    ((SSet.hoFunctor.map (pointValue hR₀)).toFunctor.mapIso e) n).1
    (hval c hs hc K (hM (-n) (by omega))) a

end LanglandsTheory.CrystalPoint

end
