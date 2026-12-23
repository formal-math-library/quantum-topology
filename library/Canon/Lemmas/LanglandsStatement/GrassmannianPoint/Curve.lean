import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint
import Canon.Lemmas.MainEquivalence.Hecke.DiscGluing
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.TrivialisedGluing

/-!
# The Grassmannian on a curve and on discs

On a smooth projective curve a bundle trivialised off the graphs of a tuple is the same as a bundle
on the disc around the tuple trivialised on the punctured disc.

## Main results

* `LanglandsStatement.GrassmannianPoint.ofCurve`: the restriction of a bundle to the disc.
* `LanglandsStatement.GrassmannianPoint.ofCurve_bijective`: it is a bijection.
* `LanglandsStatement.GrassmannianPoint.ofCurve_map`: it commutes with inverse images.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands Limits
open AlgebraicGeometry.BeilinsonDrinfeld (coord offGraphs)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open SatakeTheory.MainEquivalence (hasGlueCharts_tupleDiscToCurve isPullback_tuplePuncturedToCurve)

namespace LanglandsStatement.GrassmannianPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι] {R S : CommAlgCat.{u} k}

/-- The part off the graphs and the disc are charts of the curve. -/
theorem hasGlueCharts_offGraphs (x : testScheme R ⟶ BeilinsonDrinfeld.power X (ULift.{u} ι)) :
    HasGlueCharts (openInclusion (offGraphs x)) (tupleDiscToCurve (coord x)) := by
  have h := hasGlueCharts_tupleDiscToCurve (coord x)
  rwa [show ULift.fintype ι = Fintype.ofFinite (ULift.{u} ι) from Subsingleton.elim _ _] at h

/-- The punctured disc is the part of the disc off the graphs. -/
theorem exists_toOffGraphs (x : testScheme R ⟶ BeilinsonDrinfeld.power X (ULift.{u} ι)) :
    ∃ j : tupleDiscScheme (coord x ∘ ULift.up) Set.univ ⟶
        Over.mk ((offGraphs x).ι ≫ (X ⊗ testScheme R).hom),
      IsPullback j (tuplePuncture (coord x ∘ ULift.up)) (openInclusion (offGraphs x))
        (tupleDiscToCurve (coord x)) := by
  have h := isPullback_tuplePuncturedToCurve (coord x)
  generalize tuplePuncturedToCurve (coord x) = j at h
  revert j
  rw [show ULift.fintype ι = Fintype.ofFinite (ULift.{u} ι) from Subsingleton.elim _ _]
  exact fun j h => ⟨j, h⟩

/-- The inclusion of the punctured disc in the part of the curve off the graphs. -/
def toOffGraphs (x : testScheme R ⟶ BeilinsonDrinfeld.power X (ULift.{u} ι)) :
    tupleDiscScheme (coord x ∘ ULift.up) Set.univ ⟶
      Over.mk ((offGraphs x).ι ≫ (X ⊗ testScheme R).hom) :=
  (exists_toOffGraphs x).choose

theorem isPullback_toOffGraphs (x : testScheme R ⟶ BeilinsonDrinfeld.power X (ULift.{u} ι)) :
    IsPullback (toOffGraphs x) (tuplePuncture (coord x ∘ ULift.up)) (openInclusion (offGraphs x))
      (tupleDiscToCurve (coord x)) :=
  (exists_toOffGraphs x).choose_spec

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- **The restriction to the disc** of a bundle on the curve that is trivialised off the graphs of
a tuple. -/
def ofCurve (A : BeilinsonDrinfeld.Point X (hopfGroup k H) (ULift.{u} ι) (testScheme R)) :
    GrassmannianPoint X (hopfGroup k H) ι R :=
  ⟨coord A.x ∘ ULift.up, A.cls.pullback (tupleDiscToCurve (coord A.x)) (toOffGraphs A.x)
    (isPullback_toOffGraphs A.x).w⟩

omit [Algebra.FinitePresentation k H] in
/-- Restriction to the disc commutes with inverse images. -/
theorem ofCurve_map (f : R ⟶ S)
    (A : BeilinsonDrinfeld.Point X (hopfGroup k H) (ULift.{u} ι) (testScheme R)) :
    ofCurve (A.map (testHom f)) = (ofCurve A).map f := by
  let x := testHom f ≫ A.x
  have hx : ∀ i, coord x i = testHom f ≫ coord A.x i := BeilinsonDrinfeld.coord_comp (testHom f) A.x
  have h := tupleDiscMap_toCurve f hx
  have w := openRestriction_comp_inclusion (X ◁ testHom f)
    (BeilinsonDrinfeld.offGraphs_comp_le (testHom f) A.x)
  have w' := (isPullback_toOffGraphs x).w
  have hl : toOffGraphs x ≫ openRestriction (X ◁ testHom f)
        (BeilinsonDrinfeld.offGraphs_comp_le (testHom f) A.x) =
      tupleDiscMap (x := coord A.x ∘ ULift.up) (x' := coord x ∘ ULift.up) f
        (fun i => hx (ULift.up i)) Set.univ ≫ toOffGraphs A.x := by
    refine hom_ext_openInclusion ?_
    rw [Category.assoc, w, reassoc_of% w', ← h, Category.assoc, (isPullback_toOffGraphs A.x).w,
      ← Category.assoc, ← tupleDiscMap_puncture, Category.assoc]
  refine eq_map f (fun i => hx (ULift.up i)) ?_
  refine (A.cls.pullback_eq_pullback_pullback w w' rfl rfl ?_).symm.trans
    (A.cls.pullback_eq_pullback_pullback (isPullback_toOffGraphs A.x).w
      (tupleDiscMap_puncture f fun i => hx (ULift.up i)) h.symm hl _)
  rw [Category.assoc, w, reassoc_of% w']

omit [IsAlgClosed k] in
/-- Torsors and their maps glue along charts. -/
theorem glues_of_hasGlueCharts {Y U D D' : Over (Spec (CommRingCat.of k))} [CompactSpace Y.left]
    {j : U ⟶ Y} {i : D ⟶ Y} {v : D' ⟶ U} {l : D' ⟶ D} (h : HasGlueCharts j i)
    (hp : IsPullback v l j i) : FurtherNotions.TorsorGluing.Glues (hopfGroup k H) v l j i where
  exists_torsor eP eQ := h.canGlue hp eP eQ
  existsUnique_hom {P} _ _ eP eQ N₁ N₂ a₁ b₁ h₁ a₂ b₂ h₂ := by
    refine existsUnique_of_exists_of_unique (h.exists_hom hp eP eQ a₁ b₁ h₁ a₂ b₂ h₂)
      fun m m' hm hm' => SchemeTorsor.Hom.ext ?_
    have := N₁.flat
    refine h.torsor_hom_ext N₂ N₁.proj m.hom_proj m'.hom_proj fun s r hs => ?_
    rw [← a₁.isPullback.lift_fst s r hs, Category.assoc, Category.assoc, hm.1, hm'.1]

/-- A class on the curve trivialised off the graphs is one on the disc trivialised on the punctured
disc. -/
theorem pullback_toOffGraphs_bijective
    (x : testScheme R ⟶ BeilinsonDrinfeld.power X (ULift.{u} ι)) :
    Function.Bijective fun c : TrivialisedTorsor.Class (hopfGroup k H)
        (openInclusion (offGraphs x)) =>
      c.pullback (tupleDiscToCurve (coord x)) (toOffGraphs x) (isPullback_toOffGraphs x).w := by
  have : CompactSpace (X ⊗ testScheme R).left := by
    have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec _))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (testScheme R).hom)
  exact (glues_of_hasGlueCharts (hasGlueCharts_offGraphs x)
    (isPullback_toOffGraphs x)).pullback_bijective (isPullback_toOffGraphs x).w

/-- **Bundles on the curve and on the disc**: a bundle on the curve with a trivialisation off the
graphs is the same as one on the disc with a trivialisation on the punctured disc. -/
theorem ofCurve_bijective : Function.Bijective (ofCurve :
    BeilinsonDrinfeld.Point X (hopfGroup k H) (ULift.{u} ι) (testScheme R) →
      GrassmannianPoint X (hopfGroup k H) ι R) := by
  refine ⟨fun A B h => ?_, fun B => ?_⟩
  · obtain ⟨x, c⟩ := A
    obtain ⟨y, d⟩ := B
    obtain rfl : x = y := BeilinsonDrinfeld.power_hom_ext fun i =>
      congrFun (congrArg GrassmannianPoint.points h) i.down
    obtain rfl : c = d := (pullback_toOffGraphs_bijective x).1 (eq_of_heq
      (congr_arg_heq GrassmannianPoint.bundle h))
    rfl
  · obtain ⟨y, d⟩ := B
    obtain ⟨x, rfl⟩ : ∃ x : testScheme R ⟶ BeilinsonDrinfeld.power X (ULift.{u} ι),
        coord x ∘ ULift.up = y :=
      ⟨BeilinsonDrinfeld.tuple (y ∘ ULift.down), funext fun i => BeilinsonDrinfeld.coord_tuple _ _⟩
    obtain ⟨c, rfl⟩ := (pullback_toOffGraphs_bijective x).2 d
    exact ⟨⟨x, c⟩, rfl⟩

end LanglandsStatement.GrassmannianPoint
