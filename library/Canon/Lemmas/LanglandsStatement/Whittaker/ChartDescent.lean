import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReducedSmoothLift
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.DerivedGeometry.SmoothDescent.LocalLiftDescent
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Descent of sections along smooth charts

Let a family of points of a prestack in groupoids reach every point over a reduced algebra
smooth locally.  A smooth neighbourhood of the point under a dg point lifts to a smooth map of
dg algebras, so every dg point of the de Rham prestack is carried by a smooth cover to points
receiving a map from the family.  So coCartesian sections of modules descend to these points,
also after pulling back along a left fibration, and along the Čech nerve of the family.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2.2 and I.3.1.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.reachedPoints`: the dg points the family reaches;
* `DerivedGeometry.ClassicalPrestack.descends_reachedPoints_preimage`,
  `DerivedGeometry.ClassicalPrestack.descends_reachedPoints`: descent to them;
* `DerivedGeometry.ClassicalPrestack.descends_cechNerve_chartPoints`: descent along the family.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open CommDGAlgCat (homologyZeroMap)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- Near a prime a smooth neighbourhood has a standard smooth one. -/
theorem exists_standard_smooth_refinement {x b : X.obj} (m : x ⟶ b)
    (hm : (X.p.map m).hom.toRingHom.Smooth) (q : PrimeSpectrum (X.p.obj b)) :
    ∃ (b' : X.obj) (n : b ⟶ b'), (X.p.map (m ≫ n)).hom.toRingHom.IsStandardSmooth ∧
      ∃ q' : PrimeSpectrum (X.p.obj b'),
        PrimeSpectrum.comap (X.p.map (m ≫ n)).hom.toRingHom q' =
          PrimeSpectrum.comap (X.p.map m).hom.toRingHom q := by
  obtain ⟨s, hs, hstd⟩ := hm.locally_isStandardSmooth
  obtain ⟨t, ht, htq⟩ : ∃ t ∈ s, t ∉ q.asIdeal := by
    by_contra! h
    exact q.2.ne_top (top_unique (hs.symm.trans_le (Ideal.span_le.2 h)))
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away t)
  let l : X.p.obj b ⟶ S :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b) (Localization.Away t))
  obtain ⟨b', n, hn⟩ := X.exists_lift b l
  have hb' : X.p.obj b' = S := IsHomLift.codomain_eq X.p l n
  have hn' : X.p.map n = l ≫ eqToHom hb'.symm := by simpa using IsHomLift.fac' X.p l n
  let e : S ≅ X.p.obj b' := eqToIso hb'.symm
  have hcomp : (X.p.map (m ≫ n)).hom.toRingHom =
      (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
        ((algebraMap (X.p.obj b) (Localization.Away t)).comp (X.p.map m).hom.toRingHom) := by
    rw [X.p.map_comp, hn']
    rfl
  refine ⟨b', n, ?_, ?_⟩
  · rw [hcomp]
    exact RingHom.isStandardSmooth_respectsIso.1 _ _ (hstd t ht)
  · obtain ⟨r, hr⟩ : q ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (X.p.obj b) (Localization.Away t))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]
      exact htq
    refine ⟨PrimeSpectrum.comap (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.toRingHom r, ?_⟩
    rw [← hr, hcomp, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    refine congrFun (congrArg PrimeSpectrum.comap (RingHom.ext fun c => ?_)) r
    exact (CommAlgCat.algEquivOfIso e).symm_apply_apply _

variable {ι : Type (u + 1)} (a : ι → X.obj)

/-- The dg points of the de Rham prestack whose point receives a map from the family. -/
abbrev reachedPoints : Set ((Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∃ i, Nonempty (a i ⟶ classicalPointAt y)}

/-- The points of the prestack with a map from a member of the family. -/
abbrev mapsFromFamily : X.obj ⥤ Type (u + 1) where
  obj z := Σ i, a i ⟶ z
  map f := ↾fun g => ⟨g.1, g.2 ≫ f⟩
  map_id z := ConcreteCategory.hom_ext _ _ fun g =>
    show (⟨g.1, g.2 ≫ 𝟙 z⟩ : Σ i, a i ⟶ z) = g by rw [Category.comp_id]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun h =>
    show (⟨h.1, h.2 ≫ f ≫ g⟩ : Σ i, a i ⟶ _) = ⟨h.1, (h.2 ≫ f) ≫ g⟩ by rw [Category.assoc]

/-- The dg points with a map from a member of the family: the atlas of the charts. -/
def chartPoints :
    pullback (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFromFamily a))) ⟶
      (Prestack.dgPoints X.deRham : SSet.{u + 1}) :=
  pullback.fst _ _

/-- The atlas of the charts is a left fibration. -/
theorem leftFibrations_chartPoints : SSet.leftFibrations (chartPoints X a) :=
  MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
    (InfinityCat.leftFibrations_nerveMap_π _)

/-- The atlas of the charts reaches exactly the points that receive a map from the family. -/
theorem imageVertices_chartPoints : imageVertices (chartPoints X a) = X.reachedPoints a := by
  let π := nerveMap (CategoryOfElements.π (X.mapsFromFamily a))
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    let w := (pullback.snd (classicalPoints X) π).app _ z
    have h : π.app _ w = (classicalPoints X).app _ ((chartPoints X a).app _ z) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := classicalPoints X)
        (g := π)) _) z).symm
    let g := ((w : ComposableArrows (X.mapsFromFamily a).Elements 0).obj 0).2
    exact ⟨g.1, ⟨g.2 ≫ eqToHom (congrArg (fun c : ComposableArrows X.obj 0 => c.obj 0) h)⟩⟩
  · rintro ⟨i, ⟨f⟩⟩
    let w : (nerve (X.mapsFromFamily a).Elements) _⦋0⦌ :=
      nerveEquiv.symm (⟨_, i, f⟩ : (X.mapsFromFamily a).Elements)
    have h : SSet.yonedaEquiv.symm y ≫ classicalPoints X = SSet.yonedaEquiv.symm w ≫ π := by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm
        (ComposableArrows.ext₀ (F := (classicalPoints X).app _ y) (G := π.app _ w) rfl)
    refine ⟨SSet.yonedaEquiv (pullback.lift _ _ h), ?_⟩
    rw [← SSet.yonedaEquiv_comp, chartPoints, pullback.lift_fst, Equiv.apply_symm_apply]

variable [Algebra ℚ k]
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

omit [Algebra ℚ k] in
/-- An edge of algebras out of that of a dg point carries it to a point receiving the maps that
its point receives over it. -/
theorem exists_edge_of_factor (x : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    {v v' : (DGAlgebra k) _⦋0⦌} (α : Edge v v')
    (hx : (Prestack.dgPoints.algebra X.deRham).app _ x = v) {b : X.obj}
    (m : classicalPointAt x ⟶ b)
    (w : X.p.obj b ⟶ nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v'))
    (hz : X.p.obj (classicalPointAt x) = nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v))
    (hw : X.p.map m ≫ w =
      eqToHom hz ≫ nerve.homEquiv (α.map (ClosedSupport.dgReducedPiZero k))) :
    ∃ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (e : Edge x y),
      Nonempty (b ⟶ classicalPointAt y) ∧
        (Prestack.dgPoints.algebra X.deRham).app _ e.edge = α.edge := by
  have hQ : SSet.leftFibrations (Prestack.dgPoints.algebra X.deRham) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints X.deRham) X.deRham.2
  obtain ⟨ε, hε₁, hε⟩ := hQ.exists_lift_edge x α.edge (α.src_eq.trans hx.symm)
  let e : Edge x ((Prestack.dgPoints X.deRham : SSet.{u + 1}).δ 0 ε) := Edge.mk ε hε₁ rfl
  obtain ⟨h₁, h₂, h⟩ := exists_homEquiv_map_eq_of_app_edge (isPullback_classicalPoints X).w e α hε
  have hp : X.p.map (classicalHom e) =
      eqToHom h₁ ≫ nerve.homEquiv (α.map (ClosedSupport.dgReducedPiZero k)) ≫ eqToHom h₂.symm :=
    (InfinityCat.homEquiv_map_nerveMap X.p (e.map (classicalPoints X))).symm.trans h
  obtain ⟨χ, -, -⟩ := X.existsUnique_factor m (c := classicalPointAt _) (classicalHom e)
    (w ≫ eqToHom h₂.symm) (by rw [hp, ← Category.assoc, hw, Category.assoc]; rfl)
  exact ⟨_, e, ⟨χ⟩, hε⟩

include ha in
/-- **A smooth cover carries a dg point to the points the family reaches.** -/
theorem exists_edge_reachedPoints (x : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    {R : (semifreeAlgebras k).Obj}
    (hx : (Prestack.dgPoints.algebra X.deRham).app _ x = algebraVertex R)
    (P : PrimeSpectrum R.1.homologyZero) :
    ∃ (T : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ T.1),
      (CommDGAlgCat.IsFlatMap φ ∧ (homologyZeroMap φ).Smooth) ∧
        P ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap φ)) ∧
        ∃ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (e : Edge x y),
          y ∈ X.reachedPoints a ∧
            (Prestack.dgPoints.algebra X.deRham).app _ e.edge = (algebraEdge φ).edge := by
  let C := (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R)
  have hz : X.p.obj (classicalPointAt x) = C :=
    (obj_classicalPointAt hx).trans (nilradicalReduction_obj_componentsAlgebra R).symm
  have hC : IsReduced C :=
    (Ideal.isRadical_iff_quotient_reduced (nilradical (componentsAlgebra R))).1
      (Ideal.radical_isRadical _)
  obtain ⟨p₁, rfl⟩ := surjective_comap_reductionHom R P
  let θ : C ≅ X.p.obj (classicalPointAt x) := eqToIso hz.symm
  let θr := (CommAlgCat.algEquivOfIso θ).toRingEquiv
  obtain ⟨i, b, m, ⟨f⟩, hm, q₀, hq₀⟩ :=
    ha (classicalPointAt x) (hz.symm ▸ hC) (PrimeSpectrum.comap θr.symm.toRingHom p₁)
  obtain ⟨b', n, hstd, q₁, hq₁⟩ := X.exists_standard_smooth_refinement m hm q₀
  obtain ⟨T, φ, w, hflat, hsm, hw, hprime⟩ := exists_smooth_reduced_lift R
    (θ.hom ≫ X.p.map (m ≫ n)) (RingHom.isStandardSmooth_respectsIso.2 _ θr hstd)
  obtain ⟨q, hq⟩ := hprime q₁
  obtain ⟨y, e, ⟨χ⟩, he⟩ := X.exists_edge_of_factor x (algebraEdge φ) hx (m ≫ n) w hz (by
    rw [← cancel_epi θ.hom]
    refine ((Category.assoc _ _ _).symm.trans hw).trans ?_
    exact ((eqToHom_trans_assoc hz.symm hz _).trans (Category.id_comp _)).symm)
  refine ⟨T, φ, ⟨hflat, hsm⟩, ⟨q, ?_⟩, y, e, ⟨i, ⟨f ≫ n ≫ χ⟩⟩, he⟩
  rw [hq]
  refine congrArg (PrimeSpectrum.comap (reductionHom R)) ?_
  refine Eq.trans ?_ ((congrArg (PrimeSpectrum.comap θr.toRingHom) (hq₁.trans hq₀)).trans ?_)
  · exact PrimeSpectrum.comap_comp_apply θr.toRingHom (X.p.map (m ≫ n)).hom.toRingHom q₁
  · rw [← PrimeSpectrum.comap_comp_apply]
    rw [show θr.symm.toRingHom.comp θr.toRingHom = RingHom.id _ from
      RingHom.ext θr.symm_apply_apply]
    rfl

include ha in
/-- **Sections descend to the reached points, in a left fibration over the dg points**, given
flat descent of sections of modules. -/
theorem descends_reachedPoints_preimage_of_flatDescent
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (Y : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) Y →
        Y.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (Y ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    {U : SSet.{u + 1}} (f : U ⟶ (Prestack.dgPoints X.deRham : SSet.{u + 1}))
    (hf : SSet.leftFibrations f) :
    Descends (moduleFamilyProj k)
      (f ≫ baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex U {z | f.app _ z ∈ X.reachedPoints a}).ι := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  have := quasicategory_of_leftFibrations hf
  have hK : SSet.leftFibrations (Prestack.dgPoints.algebra X.deRham) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints X.deRham) X.deRham.2
  have hbase : baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) = Prestack.dgPoints.algebra X.deRham ≫
        lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_const, Category.comp_id]
  rw [hbase, ← Category.assoc]
  refine descends_fullSubcomplex_of_locally_mem hflat _
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hf hK) _
    (fun {u u'} e ⟨i, ⟨g⟩⟩ => ⟨i, ⟨g ≫ classicalHom (e.map f)⟩⟩) fun u {R} hu => ?_
  choose T φ hφ hp y e hy he using fun P : ULift.{u + 1} (PrimeSpectrum R.1.homologyZero) =>
    X.exists_edge_reachedPoints a ha (f.app _ u) hu P.down
  refine ⟨_, T, φ, hφ, fun p => ⟨⟨p⟩, hp ⟨p⟩⟩, fun P => ?_⟩
  obtain ⟨ε, hε₁, hε⟩ := hf.exists_lift_edge u (e P).edge (e P).src_eq
  refine ⟨U.δ 0 ε, Edge.mk ε hε₁ rfl, ?_, (congrArg _ hε).trans (he P)⟩
  show f.app _ (U.δ 0 ε) ∈ X.reachedPoints a
  rw [SSet.δ_naturality_apply, hε, (e P).tgt_eq]
  exact hy P

end DerivedGeometry.ClassicalPrestack

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k) {ι : Type (u + 1)}
  (a : ι → X.obj)
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include ha

/-- **Sections descend to the reached points, in a left fibration over the dg points**, such as
the points over one chart. -/
theorem descends_reachedPoints_preimage {U : SSet.{u + 1}}
    (f : U ⟶ (Prestack.dgPoints X.deRham : SSet.{u + 1})) (hf : SSet.leftFibrations f) :
    Descends (moduleFamilyProj k)
      (f ≫ baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex U {z | f.app _ z ∈ X.reachedPoints a}).ι :=
  X.descends_reachedPoints_preimage_of_flatDescent a ha
    (fun _ _ _ hφ _ hY hR => (sections_clauses_of_conerve hY hφ hR).2.2.2.1) f hf

/-- **Sections descend to the points reached by smooth charts.** -/
theorem descends_reachedPoints :
    Descends (moduleFamilyProj k)
      (baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex (Prestack.dgPoints X.deRham : SSet.{u + 1})
        (X.reachedPoints a)).ι := by
  have h := descends_reachedPoints_preimage X a ha (𝟙 _)
    (MorphismProperty.id_mem SSet.leftHornInclusions.rlp _)
  rw [Category.id_comp] at h
  exact h

/-- **Descent along smooth charts**: sections descend along the Čech nerve of the family. -/
theorem descends_cechNerve_chartPoints :
    Descends (moduleFamilyProj k)
      (baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (strictCechNerve.augmentation (chartPoints X a)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := Prestack.quasicategory_dgPoints X.deRham
  have hd := descends_reachedPoints X a ha
  rw [← imageVertices_chartPoints] at hd
  have h := hd.comp (descends_lift_augmentation (isCoCartesianFamily_moduleFamilyProj k).1
    (leftFibrations_chartPoints X a) _)
  rwa [Subcomplex.lift_ι] at h

end DerivedGeometry.ClassicalPrestack

end
