import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.IdempotentDescent
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColouredTransports

/-!
# An idempotent family of values which is the unit near every point has the class one

Let the values of a sheaf be read off from single modules on a space with coCartesian edges.  If
each image of a dg point has edges along a finite flat covering of its algebra to points where the
module is the algebra, an idempotent such sheaf has the class one.  On the points over a colour the
edges end at points of the Grassmannian, where the modules are the values of the restriction.

## Main results

* `LanglandsTheory.sheafClass_eq_one_of_local_values`
* `LanglandsTheory.exists_singleModules_eq`: single modules of a section over a colour.
* `LanglandsTheory.sheafClass_eq_one_of_grassmannian_values`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

omit [CharZero k] in
/-- Maps of algebras with one edge out of one algebra are alike flat and reach the same primes. -/
theorem flat_and_range_of_algebraEdge_eq {R T T' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ : R.1 ⟶ T.1} {φ' : R.1 ⟶ T'.1} (h : (algebraEdge φ).edge = (algebraEdge φ').edge)
    (hφ : CommDGAlgCat.IsFlatMap φ) :
    CommDGAlgCat.IsFlatMap φ' ∧
      Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap φ').toRingHom) =
        Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap φ).toRingHom) := by
  obtain rfl : T = T' := eq_of_algebraVertex_eq
    ((algebraEdge φ).tgt_eq.symm.trans ((congrArg _ h).trans (algebraEdge φ').tgt_eq))
  obtain rfl := eq_of_algebraEdge_eq h
  exact ⟨hφ, rfl⟩

/-- **An idempotent sheaf with values the algebra near every point has the class one.** -/
theorem sheafClass_eq_one_of_local_values {Y : Prestack k} {Z : SSet.{u + 1}}
    (s : Z ⟶ (singleModules k : SSet.{u + 1}))
    (hs : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (s.app (op ⦋1⦌) e).1)
    (W : (dgPoints Y : SSet.{u + 1}) ⟶ Z) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hx : sheafSingle x = W ≫ s) (h : sheafClass x * sheafClass x = sheafClass x)
    (hcover : ∀ y, ∃ (ι : Type u) (_ : Finite ι) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (T : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ i, R.1 ⟶ (T i).1),
        (singleModulesProj k).app _ (s.app _ (W.app _ y)) = algebraVertex R ∧
        (∀ i, CommDGAlgCat.IsFlatMap (φ i)) ∧
        (∀ p : PrimeSpectrum R.1.zeroHomology, ∃ i,
          p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) ∧
        ∀ i, ∃ (z : Z _⦋0⦌) (e : SSet.Edge (W.app _ y) z),
          (singleModulesProj k).app _ (s.app _ e.edge) = (algebraEdge (φ i)).edge ∧
          Nonempty (moduleColour (SemifreePair.ofVertex (s.app _ z)).alg
            (SemifreePair.ofVertex (s.app _ z)).module ≅ 𝟙_ (HomotopyMod _))) :
    sheafClass x = 1 := by
  refine sheafClass_eq_one_of_idempotent_cover x h fun y => ?_
  obtain ⟨ι, hι, R, T, φ, hR, hflat, hspec, hmem⟩ := hcover y
  rw [show sheafPair x y = SemifreePair.ofVertex (s.app _ (W.app _ y)) from
    congrArg (fun f : (dgPoints Y : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) =>
      SemifreePair.ofVertex (f.app _ y)) hx]
  obtain rfl : R = (SemifreePair.ofVertex (s.app _ (W.app _ y))).alg :=
    ((SemifreePair.alg_ofVertex_eq_algebraOf _).trans
      ((congrArg algebraOf hR).trans (show algebraOf (algebraVertex R) = R from rfl))).symm
  choose z e he hunit using hmem
  let f := fun i => SemifreePair.edgeMap ((e i).map s)
  have hf : ∀ i, IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge (f i)) := fun i => by
    rw [SemifreePair.edge_edgeMap]
    exact hs _
  have hsame := fun i => flat_and_range_of_algebraEdge_eq (φ' := SemifreePair.algMap (f i))
    ((he i).symm.trans (SemifreePair.algebraEdge_edgeMap ((e i).map s)).symm) (hflat i)
  refine ⟨ι, hι, fun i => (SemifreePair.ofVertex (s.app _ (z i))).alg,
    fun i => SemifreePair.algMap (f i), fun i => (hsame i).1, fun p => ?_,
    fun i => SemifreePair.nonempty_baseChange_iso_unit (f i) (hf i) (hunit i)⟩
  obtain ⟨i, hi⟩ := hspec p
  exact ⟨i, (hsame i).2.symm ▸ hi⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {v : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) v)

omit [CharZero k] in
include hv in
/-- The values of a section over a colour are single modules. -/
theorem exists_singleModules_eq :
    ∃ s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) ⟶
        (singleModules k : SSet.{u + 1}), s ≫ (singleModules k).ι = v := by
  refine ⟨SSet.Subcomplex.lift v (InfinityCat.range_le_fibre _ _ v ?_), rfl⟩
  have h := hv.1 =≫ snd _ _
  rw [Category.assoc, moduleFamilyProj, lift_snd, partPoints.base, lift_snd] at h
  refine h.trans (Eq.trans ?_ (SSet.comp_const (pullback.fst _ _) _))
  refine congrArg (pullback.fst _ _ ≫ ·) ?_
  ext d σ
  obtain rfl : σ = (CategoryTheory.Functor.const _).obj (singlePart (heckeColour n)) :=
    CategoryTheory.Functor.ext (fun j => (eq_colourPart n _).trans (eq_colourPart n _).symm)
      fun _ _ _ =>
      Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  refine CategoryTheory.Functor.ext (fun _ => congrArg FinPtd.of (leaves_singlePart _))
    fun a b f => ?_
  change (SubOperation.toFinPtd _).map (𝟙 (singlePart (heckeColour n))) = _
  rw [CategoryTheory.Functor.map_id]
  exact ((congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _)
    ((NFin.pt.{u + 1} 1).map_id 0)).trans (by simp; exact eqToHom_trans _ _)).symm

include hv in
/-- **An idempotent sheaf with the values of a colour has the class one** when each of its points
has a finite flat covering with edges to points of the Grassmannian at which the restriction is
the algebra. -/
theorem sheafClass_eq_one_of_grassmannian_values {Y : Prestack k}
    (W : (dgPoints Y : SSet.{u + 1}) ⟶
      partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))))
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (hx : (homVertexEquiv _ _).symm x.1.1.1 = W ≫ v)
    (h : sheafClass x * sheafClass x = sheafClass x)
    (hcover : ∀ y, ∃ (ι : Type u) (_ : Finite ι) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (T : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ i, R.1 ⟶ (T i).1),
        (moduleFamilyToAlgebra k).app _ (v.app _ (W.app _ y)) = algebraVertex R ∧
        (∀ i, CommDGAlgCat.IsFlatMap (φ i)) ∧
        (∀ p : PrimeSpectrum R.1.zeroHomology, ∃ i,
          p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) ∧
        ∀ i, ∃ (y' : (dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
            SSet.{u + 1}) _⦋0⦌)
          (e : SSet.Edge (W.app _ y) ((grassmannianParts k H X n).app _ y')),
          (moduleFamilyToAlgebra k).app _ (v.app _ e.edge) = (algebraEdge (φ i)).edge ∧
          Nonempty (moduleColour (sheafPair (grassmannianRestriction ⟨_, v, hv⟩ rfl) y').alg
            (sheafPair (grassmannianRestriction ⟨_, v, hv⟩ rfl) y').module ≅
              𝟙_ (HomotopyMod _))) :
    sheafClass x = 1 := by
  obtain ⟨s, rfl⟩ := exists_singleModules_eq hv
  have hsingle : ∀ {Y' : Prestack k} (F : (QCoh Y' : SSet.{u + 1}) _⦋0⦌) (W'),
      (homVertexEquiv _ _).symm F.1.1.1 = W' ≫ s ≫ (singleModules k).ι →
        sheafSingle F = W' ≫ s := fun F W' hF => by
    rw [← cancel_mono (singleModules k).ι, sheafSingle, Subcomplex.lift_ι, Category.assoc]
    exact (Prestack.sectionMap_eq F).trans
      ((homVertexEquiv_symm_app_eq_lift_comp_uncurry _ F.1).symm.trans hF)
  refine sheafClass_eq_one_of_local_values s (fun e => hv.2 _ (Subsingleton.elim (α := Fin 1) _ _))
    W x (hsingle x W hx) h fun y => ?_
  obtain ⟨ι, hι, R, T, φ, hR, hflat, hspec, hmem⟩ := hcover y
  refine ⟨ι, hι, R, T, φ, hR, hflat, hspec, fun i => ?_⟩
  obtain ⟨y', e, he, hunit⟩ := hmem i
  refine ⟨_, e, he, ?_⟩
  rwa [show SemifreePair.ofVertex (s.app _ ((grassmannianParts k H X n).app _ y')) =
      sheafPair (grassmannianRestriction ⟨_, s ≫ (singleModules k).ι, hv⟩ rfl) y' from
    (congrArg (fun f : (dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
        SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) => SemifreePair.ofVertex (f.app _ y'))
      (hsingle (grassmannianRestriction ⟨_, s ≫ (singleModules k).ι, hv⟩ rfl) _
        (Equiv.symm_apply_apply _ _))).symm]

end LanglandsTheory

end
