import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineLiftsRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraHomology
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebrasPullback
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelExtendable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanAdjointable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEnlargements
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanTimes
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnderlyingPushforward
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanPathsLifts
import Canon.Lemmas.LanglandsSpectral.SL.UniversalElement

/-!
# The homology of the kernel over the Ran space is the kernel of the identity

Let `B` be the algebra of functions on the paths between restrictions of two local systems to
finite subsets and `𝒜` that of functions on the paths of local systems.  Both extend along
enlargements, so the left adjoint `p_!` of pullback from `LS × LS` carries `B` to an algebra with
the same universal property, and restriction of paths gives `u : B ⟶ p^* 𝒜`.  Maps out of either
algebra into a connective one are lifts, and restriction is bijective on lifts: `p_! B = 𝒜`
(Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.exists_homology_algebra`: homology of algebras over `S × Ran X`.
* `LanglandsSpectral.nonempty_ranKernel_iso_paths`: the isomorphism of underlying sheaves, from
  the dictionary of algebras, connectivity and restriction of lifts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry (GeometricallyConnected IsProper)
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsStatement
open InfinityCat.MarkedPair (sectionsOver restriction)
open LanglandsSpectral.StructureArrows (HasCartesianComposites HasInitialComposites structureUnder)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- Universal arrows identify the objects on which another arrow is universal. -/
theorem nonempty_iso_of_bijective {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {b : D}
    {a a' : C} {e : b ⟶ F.obj a} (he : ∀ y, Function.Bijective fun g : a ⟶ y => e ≫ F.map g)
    {u : b ⟶ F.obj a'} (hu : Function.Surjective fun g : a' ⟶ a => u ≫ F.map g)
    (hu' : Function.Injective fun g : a' ⟶ a' => u ≫ F.map g) : Nonempty (a ≅ a') := by
  obtain ⟨g, hg⟩ := (he a').2 u
  obtain ⟨h, hh⟩ := hu e
  exact ⟨⟨g, h, (he a).1 (by simp only at hg hh ⊢; rw [F.map_comp, reassoc_of% hg, hh, F.map_id,
      Category.comp_id]),
    hu' (by simp only at hg hh ⊢; rw [F.map_comp, reassoc_of% hh, hg, F.map_id, Category.comp_id])⟩⟩

section

/-- Universal arrows are carried along isomorphisms to arrows between given objects. -/
theorem exists_isUniversalArrow_of_isos {A A' B B' : SSet.{u}} [Quasicategory A] [Quasicategory A']
    [Quasicategory B] [Quasicategory B'] {G : A ⟶ B} {G' : A' ⟶ B'} (i : A ≅ A') (j : B ≅ B')
    (h : i.hom ≫ G' = G ≫ j.hom) {b : B _⦋0⦌} {d : A _⦋0⦌} {e : Edge b (G.app _ d)}
    (he : InfinityCat.IsUniversalArrow G e) {b' : B' _⦋0⦌} (hb : j.hom.app _ b = b') :
    ∃ e' : Edge b' (G'.app _ (i.hom.app _ d)), InfinityCat.IsUniversalArrow G' e' := by
  subst hb
  let e' : Edge (j.hom.app _ b) (G'.app _ (i.hom.app _ d)) :=
    Edge.mk (e.map j.hom).edge (e.map j.hom).src_eq ((e.map j.hom).tgt_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) d).symm)
  exact ⟨e', he.of_isos i j h e' rfl⟩

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- A universal arrow to the colour of the value of a map is one after a round trip. -/
theorem exists_isUniversalArrowTo_roundTrip {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {Y : Colours (isOperatorCategory_homotopyIndex D)}
    {A A' : SSet.{u}} (i : A ≅ A') (g : A ⟶ (underlying C.proj : SSet.{u})) (x : A _⦋0⦌)
    {η : Y ⟶ (colourMap hf).obj (colourAt C (g.app _ x))}
    (hη : (colourMap hf).IsUniversalArrowTo η) :
    ∃ η : Y ⟶ (colourMap hf).obj (colourAt C (g.app _ (i.inv.app _ (i.hom.app _ x)))),
      (colourMap hf).IsUniversalArrowTo η := by
  rw [show i.inv.app _ (i.hom.app _ x) = x from
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id (op ⦋0⦌)) x]
  exact ⟨η, hη⟩

/-- A map to the underlying infinity-category carries isomorphic objects to isomorphic colours. -/
theorem nonempty_colourAt_iso {A : SSet.{u}} (g : A ⟶ (underlying C.proj : SSet.{u})) {x y : A _⦋0⦌}
    (i : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj A) x ≅ HomotopyCategory.mk y)) :
    Nonempty (colourAt C (g.app _ x) ≅ colourAt C (g.app _ y)) :=
  i.map fun i => (underlyingToColours C).mapIso
    (X := HomotopyCategory.mk (g.app _ x)) (Y := HomotopyCategory.mk (g.app _ y))
    ((mapHomotopyCategory ((truncation 2).map g)).mapIso (X := HomotopyCategory.mk x)
      (Y := HomotopyCategory.mk y) i)

/-- A universal arrow of underlying infinity-categories gives one of colours. -/
theorem exists_isUniversalArrowTo_colourMap {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {M : (underlying D.proj : SSet.{u}) _⦋0⦌}
    {N : (underlying C.proj : SSet.{u}) _⦋0⦌} {a : Edge M ((underlyingMap f hf.1).app _ N)}
    (ha : InfinityCat.IsUniversalArrow (underlyingMap f hf.1) a) :
    ∃ η : colourAt D M ⟶ (colourMap hf).obj (colourAt C N),
      (colourMap hf).IsUniversalArrowTo η := by
  have := isEquivalence_underlyingToColours C
  have := isEquivalence_underlyingToColours D
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have : Quasicategory (underlying D.proj : SSet.{u}) := (underlyingQCat D).property
  refine ⟨_, (Functor.IsUniversalArrowTo.map_equivalence_iff
    (underlyingToColoursIso hf).symm (M := HomotopyCategory.mk M) (N := HomotopyCategory.mk N)
    (HomotopyCategory.homMk a.toTruncated)).2 fun y => ?_⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  exact ha.bijective_homMk y

end

variable {k : Type u} [Field k] [CharZero k]

/-- The underlying sheaf of the algebra of a section has the underlying modules as values. -/
theorem value_forget_inv (Y : Prestack k)
    (a : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌) :
    sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1)
        ((commutativeAlgebraForget (sheafTensor Y).proj).app _
          ((algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ a)) =
      universalSectionValue a ≫ algebraFamilyForget k := by
  have h := congrArg (lift (𝟙 _)
    (SSet.const ((algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ a)) ≫ ·)
      (algebrasInSectionsIso_forget (dgPoints.algebra Y))
  simp only [lift_whiskerLeft_assoc, const_comp] at h
  rw [show (algebrasInSectionsIso (dgPoints.algebra Y)).hom.app _
      ((algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ a) = a from
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (algebrasInSectionsIso (dgPoints.algebra Y)).inv_hom_id _) a] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [sectionsAt.value, sectionsAt.family, lift_whiskerLeft_assoc]
    rfl
  · rw [universalSectionValue, sectionsAt.value, Category.assoc]
    refine congrArg (lift (𝟙 _) (SSet.const a) ≫ ·) ?_
    rw [sectionsAlgebras, MarkedPair.sectionFamily, sectionsAt.family, InfinityCat.sectionFamily,
      ← MonoidalClosed.uncurry_natural_left]

/-- The colour of the underlying sheaf of a section of algebras. -/
abbrev sectionColour {Y : Prestack k}
    (C : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌) : sheafColours Y :=
  colourAt (sheafTensor Y) ((commutativeAlgebraForget (sheafTensor Y).proj).app _
    ((algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ C))

/-- Isomorphic sections of algebras have isomorphic underlying sheaves. -/
theorem nonempty_sectionColour_iso {Y : Prestack k}
    {C C' : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌}
    (i : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj
      (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y))) C ≅ HomotopyCategory.mk C')) :
    Nonempty (sectionColour C ≅ sectionColour C') :=
  nonempty_colourAt_iso (C := sheafTensor Y) ((algebrasInSectionsIso (dgPoints.algebra Y)).inv ≫
    commutativeAlgebraForget (sheafTensor Y).proj) i

section

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [GeometricallyConnected X.hom]
  [IsProper X.hom] (S : Prestack k)

set_option maxHeartbeats 400000 in
/-- **Homology of the algebra of functions of an affine prestack over `S × Ran X`**, when its sheaf
of functions extends along enlargements: a universal arrow to pullback of algebras on `S`, with
underlying sheaf the homology of the functions. -/
theorem exists_homology_algebra {Z : Prestack k} (r : Z ⟶ Prestack.prod S (ranSpace X))
    {b : (sectionsOver (algebraFamilyProj k)
      (dgPoints.algebra (Prestack.prod S (ranSpace X)))) _⦋0⦌}
    (mB : (dgPoints Z : SSet.{u + 1}) ⟶ sectionArrows (algebraFamilyProj k)
      (universalSectionValue b)
      (dgPoints.algebra (Prestack.prod S (ranSpace X)) ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue b)
      (dgPoints.algebra (Prestack.prod S (ranSpace X)) ≫ unitAlgebras k) = dgPointsMap r)
    (hyB : ∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap r) y,
      IsStronglyInitial (SSet.yonedaEquiv x) ∧
        HasCartesianComposites (x ≫ structureUnder mB hmB y))
    (hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    {R : sheafColours Z ⥤ sheafColours (Prestack.prod S (ranSpace X))}
    (adjr : colourPullback r ⊣ R)
    (hR : IsExtendableSheaf (ranEnlargements S X) (R.obj (𝟙_ _))) :
    ∃ (C : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra S)) _⦋0⦌)
      (e : Edge b ((restriction (algebraFamilyProj k)
        (dgPointsMap (Prestack.prod.fst S (ranSpace X)))
        (dgPointsMap_algebra _)).app _ C))
      (η : R.obj (𝟙_ _) ⟶ (colourPullback (Prestack.prod.fst S (ranSpace X))).obj
        (sectionColour C)),
      InfinityCat.IsUniversalArrow (restriction (algebraFamilyProj k)
          (dgPointsMap (Prestack.prod.fst S (ranSpace X))) (dgPointsMap_algebra _)) e ∧
        (colourPullback (Prestack.prod.fst S (ranSpace X))).IsUniversalArrowTo η := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1 (dgPoints.algebra S)
  have := MarkedPair.quasicategory_sectionsOver hp.1
    (dgPoints.algebra (Prestack.prod S (ranSpace X)))
  have : InnerFibration (sheafTensor S).proj :=
    (sheafTensor S).isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration (sheafTensor (Prestack.prod S (ranSpace X))).proj :=
    (sheafTensor (Prestack.prod S (ranSpace X))).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (algebrasInSections (dgPoints.algebra S)) :=
    quasicategory_commutativeAlgebras (q := (sheafTensor S).proj)
  have : Quasicategory (algebrasInSections (dgPoints.algebra (Prestack.prod S (ranSpace X)))) :=
    quasicategory_commutativeAlgebras (q := (sheafTensor (Prestack.prod S (ranSpace X))).proj)
  have hpA := isUniversallyLeftAdjointable_prodFst_ranSpace X S
  have hfst := isUniversallyLeftAdjointable_ranEnlargements_fst X S
  have hc := isEquivalence_sheafPullback_lift_pairs X S
  have hsrc := full_sheafPullback_srcPair X S
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X S
  let I := algebrasInSectionsIso (dgPoints.algebra S)
  let I' := algebrasInSectionsIso (dgPoints.algebra (Prestack.prod S (ranSpace X)))
  obtain ⟨iB⟩ := nonempty_iso_pushforward_unit r (universalSectionValue_comp b) mB hmB hyB
    hcart adjr _
    (value_forget_inv _ b)
  have hX : IsExtendableSheaf (ranEnlargements S X) (algebraColour (I'.inv.app _ b)) :=
    (isMonoidalClass_extendable _ hpA hfst hc hsrc).of_iso hR iB.symm
  obtain ⟨A₁, e, a₁, -, hau, heu⟩ :=
    exists_isUniversalArrow_algebras_extendable _ hpA hfst hc hsrc (I'.inv.app _ b) hX
  obtain ⟨e', he'⟩ := exists_isUniversalArrow_of_isos I I'
    (algebrasMap_pullback_comp_iso (Prestack.prod.fst S (ranSpace X))).symm heu
    (b' := b) (ConcreteCategory.congr_hom (NatTrans.congr_app I'.inv_hom_id (op ⦋0⦌)) b)
  obtain ⟨η, hη⟩ := exists_isUniversalArrowTo_colourMap
    (isSymmetricMonoidalFunctor_pullback (Prestack.prod.fst S (ranSpace X))) hau
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_roundTrip
    (isSymmetricMonoidalFunctor_pullback (Prestack.prod.fst S (ranSpace X))) I
    (commutativeAlgebraForget (sheafTensor S).proj) A₁
    ((Functor.IsUniversalArrowTo.precomp_iff iB.inv η).2 hη)
  exact ⟨_, e', η', he', hη'⟩

end

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)
  [GeometricallyConnected X.hom] [IsProper X.hom]

/-- The pairs of local systems. -/
abbrev systemsPairs : Prestack k := Prestack.prod (localSystems X W) (localSystems X W)

/-- The pairs of local systems with a finite subset, over the pairs. -/
abbrev ranPairsProj : Prestack.prod (systemsPairs X W) (ranSpace X) ⟶ systemsPairs X W :=
  Prestack.prod.fst (systemsPairs X W) (ranSpace X)

omit [CharZero k] [GeometricallyConnected X.hom] [IsProper X.hom] in
/-- Paths times the Ran space are the base change of the paths. -/
theorem isPullback_systemsPaths :
    IsPullback (dgPointsMap (Prestack.prod.fst (systemsPaths X W) (ranSpace X)))
      (dgPointsMap (Prestack.prod.map (pathsEnds (localSystems X W)) (𝟙 (ranSpace X))))
      (dgPointsMap (pathsEnds (localSystems X W))) (dgPointsMap (ranPairsProj X W)) := by
  refine isPullback_dgPointsMap_of_points ?_ (Prestack.prod.map_fst _ _).symm
  have e : Hom.points (Prestack.prod.map (pathsEnds (localSystems X W)) (𝟙 (ranSpace X))) ≫
      Hom.points (Prestack.prod.snd (systemsPairs X W) (ranSpace X)) =
        Hom.points (Prestack.prod.snd (systemsPaths X W) (ranSpace X)) :=
    congrArg (fun m : Prestack.prod (systemsPaths X W) (ranSpace X) ⟶ ranSpace X => Hom.points m)
      ((Prestack.prod.map_snd _ _).trans (Category.comp_id _))
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback (systemsPairs X W).proj
    (ranSpace X).proj)
  · exact (congrArg₂ (fun a b => IsPullback _ a b _) e
      (Hom.points_proj (pathsEnds (localSystems X W)))).mpr (IsPullback.of_hasPullback _ _)
  · exact (congrArg (fun m : Prestack.prod (systemsPaths X W) (ranSpace X) ⟶ systemsPairs X W =>
      Hom.points m) (Prestack.prod.map_fst _ _)).symm

omit [CharZero k] [GeometricallyConnected X.hom] [IsProper X.hom] in
/-- Restriction of paths lies over the pairs and the subsets. -/
theorem dgPointsMap_ranConstantPaths :
    dgPointsMap (ranConstantPaths X W) ≫ dgPointsMap (ranPathsEnds X W) =
      dgPointsMap (Prestack.prod.map (pathsEnds (localSystems X W)) (𝟙 (ranSpace X))) := by
  rw [← dgPointsMap_comp, ranConstantPaths_ends]

set_option maxHeartbeats 1000000 in
/-- **The homology of the kernel over the Ran space is the pushforward of the unit of the paths**,
from the dictionary of algebras (`hPush`, `hTaut`, `hcart`), connectivity of homology (`hconn`)
and restriction of lifts (`hlifts`). -/
theorem nonempty_ranKernel_iso_paths
    (hha : IsAffineMorphism (Hom.points (pathsEnds (localSystems X W))))
    (hhr : IsAffineMorphism (Hom.points (ranPathsEnds X W)))
    (hPush : ∀ {U Y : Prestack k} (g : U ⟶ Y), leftFibrations (Hom.points g) →
      IsAffineMorphism (Hom.points g) →
        ∃ (a : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌)
          (m : (dgPoints U : SSet.{u + 1}) ⟶
            sectionArrows (algebraFamilyProj k) (universalSectionValue a)
              (dgPoints.algebra Y ≫ unitAlgebras k))
          (hm : m ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue a)
            (dgPoints.algebra Y ≫ unitAlgebras k) = dgPointsMap g),
          (∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap g) y,
            IsStronglyInitial (SSet.yonedaEquiv x) ∧
              HasCartesianComposites (x ≫ structureUnder m hm y)) ∧
          (∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap g) y,
            IsStronglyInitial (SSet.yonedaEquiv x) ∧
              HasInitialComposites (x ≫ structureUnder m hm y)))
    (hTaut : ∀ C : (sectionsOver (algebraFamilyProj k)
        (dgPoints.algebra (systemsPairs X W))) _⦋0⦌,
      (∀ y, (universalSectionValue C).app _ y ∈ connectiveAlgebras k) →
        ∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects
            (sectionArrows.proj (algebraFamilyProj k) (universalSectionValue C)
              (dgPoints.algebra (systemsPairs X W) ≫ unitAlgebras k)) y,
          IsStronglyInitial (SSet.yonedaEquiv x) ∧
            HasCartesianComposites (x ≫ structureUnder (𝟙 _) (Category.id_comp _) y))
    (hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    (hconn : ∀ (C : (sectionsOver (algebraFamilyProj k)
        (dgPoints.algebra (systemsPairs X W))) _⦋0⦌)
      {R : sheafColours (ranPaths X W) ⥤
        sheafColours (Prestack.prod (systemsPairs X W) (ranSpace X))}
      (_ : colourPullback (ranPathsEnds X W) ⊣ R)
      (u : R.obj (𝟙_ _) ⟶
        (colourPullback (ranPairsProj X W)).obj (colourAt (sheafTensor (systemsPairs X W))
          ((commutativeAlgebraForget (sheafTensor (systemsPairs X W)).proj).app _
            ((algebrasInSectionsIso (dgPoints.algebra (systemsPairs X W))).inv.app _ C)))),
      (colourPullback (ranPairsProj X W)).IsUniversalArrowTo u →
        ∀ y, (universalSectionValue C).app _ y ∈ connectiveAlgebras k)
    (hlifts : ∀ {A : SSet.{u + 1}} (z : A ⟶ (dgPoints (systemsPairs X W) : SSet.{u + 1})),
      leftFibrations z → Function.Bijective (SSet.mapπ₀ (liftsAlong
        (isPullback_systemsPaths X W) (dgPointsMap (ranConstantPaths X W))
        (dgPointsMap_ranConstantPaths X W) (z' := pullback.snd z (dgPointsMap (ranPairsProj X W)))
        (g := pullback.fst z (dgPointsMap (ranPairsProj X W))) pullback.condition.symm)))
    {Γ} (adjr : colourPullback (ranPathsEnds X W) ⊣ Γ) {push}
    (adjp : push ⊣ colourPullback (ranPairsProj X W)) {Q}
    (adjq : colourPullback (pathsEnds (localSystems X W)) ⊣ Q) :
    Nonempty (push.obj (Γ.obj (𝟙_ _)) ≅ Q.obj (𝟙_ _)) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := hp.1
  have := quasicategory_dgPoints (systemsPairs X W)
  have := quasicategory_dgPoints (Prestack.prod (systemsPairs X W) (ranSpace X))
  have := MarkedPair.quasicategory_sectionsOver hp.1 (dgPoints.algebra (systemsPairs X W))
  have := MarkedPair.quasicategory_sectionsOver hp.1
    (dgPoints.algebra (Prestack.prod (systemsPairs X W) (ranSpace X)))
  have hq : leftFibrations (Hom.points (pathsEnds (localSystems X W))) :=
    pathFibreProduct.leftFibrations_pairs (𝟙 (localSystems X W).obj) (𝟙 (localSystems X W).obj)
      (localSystems X W).property
  have hr := leftFibrations_ranPathsEnds X W
  obtain ⟨a, mA, hmA, hyA, hyA'⟩ := hPush (pathsEnds (localSystems X W)) hq hha
  obtain ⟨b, mB, hmB, hyB, hyB'⟩ := hPush (ranPathsEnds X W) hr hhr
  obtain ⟨C, e, η, he, hη⟩ := exists_homology_algebra X (systemsPairs X W) (ranPathsEnds X W)
    mB hmB hyB hcart adjr (isExtendableSheaf_ranPaths X W hr hhr adjr)
  obtain ⟨u, hu⟩ := exists_element_bijective hp (unitAlgebras_comp_proj k)
    isCoCartesianEdge_unitAlgebras (leftFibrations_dgPointsAlgebra (systemsPairs X W))
    (leftFibrations_dgPointsMap (ranPairsProj X W) (MorphismProperty.pullback_fst
      (P := leftHornInclusions.rlp) (systemsPairs X W).proj (ranSpace X).proj
      (ranSpace X).property))
    (dgPointsMap_algebra (ranPairsProj X W)) (leftFibrations_dgPointsMap _ hq)
    (isPullback_systemsPaths X W) (leftFibrations_dgPointsMap _ hr) _
    (dgPointsMap_ranConstantPaths X W) a b mA hmA hyA hyA' mB hmB hyB'
  have hbC := hu C _ (𝟙 _) (Category.id_comp _) (hTaut C (hconn C adjr η hη)) (hlifts _
    (sectionArrows.leftFibrations_proj_of_source
      (by rw [universalSectionValue_comp, Category.assoc, unitAlgebras_comp_proj, Category.comp_id])
      (sectionsAt.isCoCartesianEdge_value C)))
  have hba := hu a _ mA hmA hyA (hlifts _ (leftFibrations_dgPointsMap _ hq))
  obtain ⟨i₂⟩ := nonempty_sectionColour_iso (nonempty_iso_of_bijective
    (F := mapHomotopyCategory ((truncation 2).map (restriction (algebraFamilyProj k)
      (dgPointsMap (ranPairsProj X W)) (dgPointsMap_algebra (ranPairsProj X W)))))
    (b := HomotopyCategory.mk b) (a := HomotopyCategory.mk C) (a' := HomotopyCategory.mk a)
    (e := HomotopyCategory.homMk e.toTruncated)
    (fun y => by
      obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
      exact he.bijective_homMk y)
    (u := HomotopyCategory.homMk u.toTruncated) hbC.2 hba.1)
  obtain ⟨iA⟩ := nonempty_iso_pushforward_unit (pathsEnds (localSystems X W))
    (universalSectionValue_comp a)
    mA hmA hyA hcart adjq _ (value_forget_inv _ a)
  obtain ⟨i₁⟩ := nonempty_iso_of_bijective (F := colourPullback (ranPairsProj X W))
    (e := adjp.unit.app (Γ.obj (𝟙_ _)))
    (Adjunction.isUniversalArrowTo_unit adjp (Γ.obj (𝟙_ _))) (u := η) (hη _).2 (hη _).1
  exact ⟨i₁ ≪≫ i₂ ≪≫ iA⟩

end LanglandsSpectral

end
