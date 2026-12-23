import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafArrows
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleCover
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.FlatArrows

/-!
# Maps of crystals on algebras étale over affine space

Let `B` be étale over a polynomial ring and `w` the identity of `B`, as a dg point of the de Rham
prestack of its spectrum over a discrete dg algebra.  The dg points that are flat over `w` detect
sections of left fibrations, so the value of a crystal at `w` bounds its maps.

## Main results

* `DerivedGeometry.SpacePoints.detectsSections_flatPointsOver`: the flat dg points;
* `DerivedGeometry.hasContractibleSections_sheafArrows_of_etale`,
  `DerivedGeometry.subsingleton_hom_of_etale`: maps of crystals whose values at `w` have homology in
  separate degrees.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat CoherentNerve Limits
open SimplicialCategory (sHom homEquiv')

noncomputable section

namespace DerivedGeometry.SpacePoints

open ClassicalPrestack (classicalPointAt)

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {B : CommAlgCat.{u} k}

/-- The target of an invertible map has a flat map back to its source, under the source. -/
theorem exists_flat_edge_sliceVertex {P R : (semifreeAlgebras k).Obj} {q : P.1 ⟶ R.1}
    (hq : InfinityCat.IsInvertibleEdge (algebraEdge q)) :
    ∃ (r : R.1 ⟶ P.1) (e : Edge (sliceVertex (homOfMap (X := P) (Y := R) q)) (sliceVertex (𝟙 P))),
      IsFlatMap r ∧ (altSlice.forget _).app _ e.edge = (algebraEdge r).edge := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have h₁ := isStronglyInitial_sliceVertex_homOfMap hq
  have h₂ := isStronglyInitial_sliceVertex_id P
  obtain ⟨e⟩ := h₁.nonempty_edge (sliceVertex (𝟙 P))
  have he := (h₁.isInvertibleEdge h₂ e).map (altSlice.forget _)
  let e' : Edge (algebraVertex R) (algebraVertex P) :=
    (e.map (altSlice.forget _)).ofEq (forget_sliceVertex _) (forget_sliceVertex _)
  obtain ⟨r, hr⟩ := exists_algebraEdge_eq e'
  have hr' : InfinityCat.IsInvertibleEdge (algebraEdge r) :=
    isInvertibleEdge_of_edge_eq (f := e.map (altSlice.forget _)) hr.symm he
  exact ⟨r, e, isFlatMap_of_isHomologyBijective (simplexMap_algebraEdge r ▸
    isHomologyBijective_simplexMap (algebraEdge r) (hr'.map (toAnimated k))), hr.symm⟩

/-- The dg points that are flat over a given one. -/
def flatPointsOver {X : Prestack k} (R : (semifreeAlgebras k).Obj)
    (w : (Prestack.dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    Set ((Prestack.dgPoints X : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∃ (S : (semifreeAlgebras k).Obj) (g : R.1 ⟶ S.1) (e : Edge w y), IsFlatMap g ∧
    (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge g).edge}

/-- **The dg points that are flat over the identity of an étale algebra detect sections.** -/
theorem detectsSections_flatPointsOver {ψ : affineSpaceRing k n ⟶ B} (hψ : ψ.hom.toRingHom.Etale)
    {R : (semifreeAlgebras k).Obj} (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))
    [IsReduced R.1.zeroHomology] {w : (affinePoints B) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R) [IsIso (classicalPointAt w).2] :
    DetectsSections (flatPointsOver R w) := by
  intro W hW h
  have := quasicategory_dgAlgebra k
  have := (Prestack.leftFibrations_dgPointsAlgebra (ClassicalPrestack.ofFunctor
    (coyoneda.obj (op B))).deRham).innerFibration
  have := SSet.quasicategory_of_innerFibration
    (Prestack.dgPoints.algebra (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).deRham)
  obtain ⟨φ, hφ, hφ₀⟩ := exists_cover k n
  have sq := IsPullback.of_hasPullback (affinePointsMap ψ) φ
  obtain ⟨R', ι, q, t, hb, hq, ht, hts, htw⟩ := exists_underSlice_of_etale hφ hφ₀ hψ hR hw sq
  obtain ⟨r, e, hr, he⟩ := exists_flat_edge_sliceVertex hq
  have hf : SSet.leftFibrations (pullback.fst (affinePointsMap ψ) φ) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq.flip
      (leftFibrations_cover hφ)
  have hs : (t ≫ pullback.snd (affinePointsMap ψ) φ) ≫ φ ≫ Prestack.dgPoints.algebra _ =
      altSlice.forget _ := by
    rw [hts, hφ]
    exact restrictSlice_forget _
  have hκ : (t ≫ pullback.fst (affinePointsMap ψ) φ) ≫ Prestack.dgPoints.algebra _ =
      altSlice.forget _ := by
    have hπ : affinePointsMap ψ ≫ Prestack.dgPoints.algebra (affineSpacePrestack k n).deRham =
      Prestack.dgPoints.algebra _ := Prestack.dgPointsMap_algebra _
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans hs))
    refine congrArg (t ≫ ·) ((congrArg (pullback.fst (affinePointsMap ψ) φ ≫ ·) hπ.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.dgPoints.algebra _) sq.w).trans
      (Category.assoc _ _ _))
  have hR' : ∀ q ≠ 0, Subsingleton (R'.1.homologyModule q) := fun i hi =>
    have := hR i hi
    (IsHomologyBijective.bijective_homologyModuleMap hb i).1.subsingleton
  refine hasContractibleSections_of_fibrePower hW hf (fun y => ?_) fun m => ?_
  · obtain ⟨x, hx⟩ := surjective_cover hφ hφ₀ ((affinePointsMap ψ).app _ y)
    obtain ⟨z, hz, -⟩ := ((Types.isPullback_iff _ _ _ _).1
      (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 y x hx.symm
    exact ⟨z, hz⟩
  · refine hasContractibleSections_of_mixed (r₀ := restrictSlice (constantsHom R' n m.len))
      (r := fun a => restrictSlice (pointHom R' n m.len a)) isDiscreteLeftFibration_algebra sq ?_ ?_
      ht hW (hasContractibleSections_nilpotentSlice (sliceVertex_mem_mixedImage_iff hφ hφ₀ ι hts)
        hW _ fun N t' ht' => h _ ?_)
    · intro i
      refine (congrArg (_ ≫ ·) hφ).trans ((restrictSlice_forget _).trans ?_)
      exact ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans hs)).trans
        (restrictSlice_forget _)).symm
    · intro d a x hx
      refine existsUnique_restrictSlice_pointHom R' n m.len d a x fun i => ?_
      rw [← hφ, ← hs]
      exact hx i
    · let l := List.ofFn (familyDifference ι m.len)
      let Z := (koszulPowers (familyObject R' n m.len) l).obj (op N)
      let g : R'.1 ⟶ Z.1 := toAdjoinVariables R'.1 _ ≫ (koszulStage l).base.app (op N)
      have hv : (restrictSlice (constantsHom R' n m.len)).app _ t'.1 = sliceVertex (homOfMap g) :=
        (congrArg _ ht').trans ((restrictSlice_sliceVertex _ _).trans
          (congrArg sliceVertex (homOfMap_comp _ _).symm))
      obtain ⟨e', he'⟩ := exists_edge_sliceVertex (homOfMap g)
      let κ := t ≫ pullback.fst (affinePointsMap ψ) φ
      have hκ' (x) := ConcreteCategory.congr_hom (NatTrans.congr_app hκ (op ⦋1⦌)) x
      obtain ⟨e'', he''⟩ := Prestack.exists_edge_comp (e.map κ) (e'.map κ) ((hκ' _).trans he)
        ((hκ' _).trans he')
      exact ⟨Z, r ≫ g, e''.ofEq htw (congrArg (κ.app _) hv).symm,
        hr.comp (isFlatMap_toAdjoinVariables_comp_koszulStage hR' ι m.len N), he''⟩

end DerivedGeometry.SpacePoints

namespace DerivedGeometry

open ClassicalPrestack (classicalPointAt)
open SatakeTheory (sheafArrows leftFibrations_sheafArrows)
open SpacePoints

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {B : CommAlgCat.{u} k}
  {f : MvPolynomial (Fin n) k →ₐ[k] B} (hf : f.Etale) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q)) [IsReduced R.1.zeroHomology]
  {w : (affinePoints B) _⦋0⦌} (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R)
  [IsIso (classicalPointAt w).2]
  {F M : (Prestack.QCoh (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).deRham :
    SSet.{u + 1}) _⦋0⦌} {a : ℤ}
  (hF : ∀ m < a, ∀ i,
    ((tupleOf (Prestack.sectionValue _ F w)).obj i).toDGModule.HomologyVanishes m)
  (hM : ∀ m, a ≤ m → ∀ i,
    ((tupleOf (Prestack.sectionValue _ M w)).obj i).toDGModule.HomologyVanishes m)

include hf hR hw

/-- The dg points that are flat over the identity detect sections. -/
theorem detectsSections_of_etale : DetectsSections (flatPointsOver R w) :=
  detectsSections_flatPointsOver
    (ψ := CommAlgCat.ofHom (f.comp (affineSpaceRingEquiv k n).toAlgHom))
    (RingHom.Etale.respectsIso.2 _ (affineSpaceRingEquiv k n).toRingEquiv hf) hR hw

include hF hM

/-- **The arrows between crystals on an étale algebra whose values at the identity have homology in
separate degrees** have contractible sections. -/
theorem hasContractibleSections_sheafArrows_of_etale :
    HasContractibleSections (sheafArrows F M) (𝟙 _) :=
  detectsSections_of_etale hf hR hw _ (leftFibrations_sheafArrows F M) fun _ ⟨_, _, e, hg, he⟩ =>
    trivialFibrations_fibre_sheafArrows e hg he hF hM

/-- **Crystals on an étale algebra whose values at the identity have homology in separate degrees**
have at most one map. -/
theorem subsingleton_hom_of_etale : Subsingleton (hoObj F ⟶ hoObj M) :=
  subsingleton_hom_of_detectsSections (detectsSections_of_etale hf hR hw) fun _ ⟨_, _, e, hg, he⟩ =>
    trivialFibrations_fibre_sheafArrows e hg he hF hM

end DerivedGeometry
