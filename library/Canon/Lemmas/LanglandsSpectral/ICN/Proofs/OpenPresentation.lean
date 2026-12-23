import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramLocality
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.Presentation

/-!
# The presentation over the bundles met by a chart

Over the bundles met by a family `u` of bundles, the stacks of bundles, of bundles with a polar
part and of bundles with a connection with poles are derived stacks `X`, `V` and `U`, with the
forgetful map `f : V ⟶ X`, its zero section `s` and the polar part `g : U ⟶ V`.  When every bundle
with connection is met by `u`, local systems map to the fibre product of `s` and `g`.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main definitions

* `LanglandsSpectral.PoleChart.openBundles`, `openPolar`, `openPole`: the three stacks.
* `openForget`, `openZero`, `openPolarPart`: the three maps, with `openZero_openForget`.
* `LanglandsSpectral.PoleChart.openToZeroLocus`: the map from local systems.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry InfinityCat LanglandsStatement
open AlgebraicGeometry

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) (Z : Prestack k) {ι : Type (u + 1)}
  (u : ι → (P.bundleStack Z).points _⦋0⦌)

/-- The bundles met by the family. -/
abbrev openBundles : Prestack k :=
  coveredPart (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u

/-- The bundles with a polar part over them. -/
abbrev openPolar : Prestack k :=
  coveredPart (D := P.polarStack Z) (W := P.bundleStack Z) (P.forgetPolar Z) u

/-- The bundles with a connection with poles over them. -/
abbrev openPole : Prestack k :=
  coveredPart (D := P.poleStack Z) (W := P.bundleStack Z) (P.polarPart Z ≫ P.forgetPolar Z) u

/-- Forgetting the polar part. -/
def openForget : P.openPolar Z u ⟶ P.openBundles Z u :=
  ObjectProperty.homMk (coveredPartMap (P.forgetPolar Z) (Category.comp_id _))

/-- The zero polar part. -/
def openZero : P.openBundles Z u ⟶ P.openPolar Z u :=
  ObjectProperty.homMk (coveredPartMap (P.zeroPolar Z) (P.zeroPolar_forgetPolar Z))

/-- The polar part. -/
def openPolarPart : P.openPole Z u ⟶ P.openPolar Z u :=
  ObjectProperty.homMk (coveredPartMap (P.polarPart Z) rfl)

omit [CharZero k] in
/-- The zero polar part is a section. -/
theorem openZero_openForget : P.openZero Z u ≫ P.openForget Z u = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  refine (cancel_mono (coveredPartι (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u)).1 ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (coveredPartMap_ι (P.forgetPolar Z) (Category.comp_id _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (coveredPartMap_ι (P.zeroPolar Z) (P.zeroPolar_forgetPolar Z))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (P.zeroPolar_forgetPolar Z)).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {u}

/-- The bundle of every local system is met by the family. -/
def MeetsLocalSystems (u : ι → (P.bundleStack Z).points _⦋0⦌) : Prop :=
  ∀ t : (localSystems X Z).points _⦋0⦌, (restrictToDiagram P.bundleDiagram Z).left.app _ t ∈
    coveredPoints (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u

variable {P Z}

/-- Restriction of local systems to the bundles met by the family. -/
def openRestrictBundle (h : P.MeetsLocalSystems Z u) :
    (localSystems X Z).obj ⟶ (P.openBundles Z u).obj :=
  coveredPartLift (restrictToDiagram P.bundleDiagram Z) h

variable (P Z) in
omit [CharZero k] in
/-- The bundle of the connection with poles of a local system is its bundle. -/
theorem restrictToDiagram_polarPart_forgetPolar :
    restrictToDiagram P.poleDiagram Z ≫ P.polarPart Z ≫ P.forgetPolar Z =
      restrictToDiagram P.bundleDiagram Z := by
  rw [← Category.assoc, ← P.restrictToDiagram_zeroPolar Z, Category.assoc, P.zeroPolar_forgetPolar,
    Category.comp_id]

omit [CharZero k] in
/-- The connection with poles of a local system is over the bundles met by the family. -/
theorem mem_openPole_of_meets (h : P.MeetsLocalSystems Z u) (t : (localSystems X Z).points _⦋0⦌) :
    (restrictToDiagram P.poleDiagram Z).left.app _ t ∈ coveredPoints (D := P.poleStack Z)
      (W := P.bundleStack Z) (P.polarPart Z ≫ P.forgetPolar Z) u :=
  mem_coveredPoints_of_comp_eq (b := restrictToDiagram P.bundleDiagram Z)
    (restrictToDiagram_polarPart_forgetPolar P Z) t (h t)

/-- Restriction of local systems to connections with poles over them. -/
def openRestrictPole (h : P.MeetsLocalSystems Z u) :
    (localSystems X Z).obj ⟶ (P.openPole Z u).obj :=
  coveredPartLift (restrictToDiagram P.poleDiagram Z) (mem_openPole_of_meets h)

omit [CharZero k] in
/-- The two restrictions of a local system agree in the polar parts over the bundles met. -/
theorem openRestrict_comm (h : P.MeetsLocalSystems Z u) :
    openRestrictBundle h ≫ (P.openZero Z u).hom = openRestrictPole h ≫
        (P.openPolarPart Z u).hom := by
  refine (cancel_mono (coveredPartι (D := P.polarStack Z) (W := P.bundleStack Z)
    (P.forgetPolar Z) u)).1 ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (coveredPartMap_ι (P.zeroPolar Z) (P.zeroPolar_forgetPolar Z))).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (coveredPartLift_ι (restrictToDiagram P.bundleDiagram Z) h))).trans ?_
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (coveredPartMap_ι (P.polarPart Z) rfl))).trans
      ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _)
      (coveredPartLift_ι (restrictToDiagram P.poleDiagram Z) (mem_openPole_of_meets h))))).symm
  exact P.restrictToDiagram_zeroPolar Z

/-- **Local systems map to the fibre product of the zero section and the polar part.** -/
def openToZeroLocus (h : P.MeetsLocalSystems Z u) :
    localSystems X Z ⟶ Prestack.fibreProduct (P.openZero Z u) (P.openPolarPart Z u) :=
  ObjectProperty.homMk (pathFibreProduct.lift (openRestrictBundle h) (openRestrictPole h)
    (openRestrict_comm h))

end LanglandsSpectral.PoleChart

end
