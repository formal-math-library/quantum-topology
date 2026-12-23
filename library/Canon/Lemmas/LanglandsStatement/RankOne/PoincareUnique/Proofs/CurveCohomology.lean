import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeStackFinite

/-!
# The structure sheaf of a curve has no cohomology of degree two

The affine opens of a separated scheme are affine opens of its stack.  So a connective sheaf on the
stack of a scheme covered by `m` affine opens has no cohomology in degrees `n ≥ m`, and the
structure sheaf of a smooth projective curve, covered by two of them, has none of degree two.

## Main results

* `DerivedGeometry.Prestack.eq_zero_of_affineOpens`: the stack of a scheme covered by affine opens.
* `DerivedGeometry.Prestack.eq_zero_of_curve`: the stack of a smooth projective curve.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial SSet
  InfinityCat InfinityFoundations AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}
  {W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated W.hom]
  [CompactSpace W.left]
  {η : (schemeOrdinaryPoints k).obj W ⟶ U.obj}
  [HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh U : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh U : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hdist

/-- **Cohomology vanishes above the number of affine opens** that cover a scheme. -/
theorem eq_zero_of_affineOpens (hη : IsUniversalMapTo IsDerivedStack η)
    (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) {ι : Type*} [Fintype ι]
    {V : ι → W.left.Opens} (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    {F : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ connectiveSheaves U) {n : ℤ}
    (hn : Fintype.card ι ≤ n)
    (f : (hoObj (structureSheaf U) : hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶ (hoObj F)⟦n⟧) :
    f = 0 := by
  have hT := isEquivalence_toAnimated k
  have := U.2.innerFibration
  have : SSet.Quasicategory U.points := SSet.quasicategory_of_innerFibration U.proj
  obtain ⟨s, r, hs, hr, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  choose R j hj hV' using fun i => Scheme.exists_algSpec_range_eq (S := W) (hV i)
  choose hmem hinit using fun i =>
    LanglandsSpectral.isStronglyInitial_image_of_isOpenImmersion hη r hs hr hst (j i)
  choose c e he using fun i => exists_chart_of_isAffineOpenPoint (Z := U) hT
    ⟨_, isZariskiOpen_pointLocus hs (j i).left.opensRange, hmem i, hinit i⟩
  refine eq_zero_of_charts φ hdist (hasAffineDiagonal_of_schemeOnClassicalPoints hη hcl)
    (c := fun i => (c i).1) (fun i => (c i).2) (fun x hx => ?_) hF hn f
  let A := pointRing (animatedAlgebras.piZero k) U.proj x
  have hA : Subsingleton (PrimeSpectrum A) :=
    let := hx.toField
    inferInstance
  have : Nontrivial A := ⟨hx.exists_pair_ne⟩
  obtain ⟨q₀⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  obtain ⟨i, hq₀⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov.ge
    (TopologicalSpace.Opens.mem_top ((s x).left q₀)))
  have hx' : x ∈ pointLocus s (Set.range (j i).left) := by
    rintro _ ⟨q, rfl⟩
    rw [hV']
    exact Set.mem_of_eq_of_mem (congrArg (s x).left (hA.elim q q₀)) hq₀
  obtain ⟨a⟩ := (hinit i).nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx'⟩
  obtain ⟨I⟩ := (he i).nonempty_invStruct
  obtain ⟨P, hP, hc, hi⟩ := (c i).2
  obtain ⟨b⟩ := hi.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 (hP.mem_of_edge
    (a.map (InfinityCat.fullSubcomplex U.points _).ι)
    (hP.mem_of_edge I.inv ((vertex_mem_fullSubcomplex_iff _).1 hc)))⟩
  exact ⟨i, ⟨b.map (InfinityCat.fullSubcomplex U.points P).ι⟩⟩

/-- **The structure sheaf of a smooth projective curve has no cohomology of degree two.** -/
theorem eq_zero_of_curve [IsAlgClosed k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    {η : (schemeOrdinaryPoints k).obj X ⟶ U.obj} (hη : IsUniversalMapTo IsDerivedStack η)
    (f : (hoObj (structureSheaf U) : hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶
      (hoObj (structureSheaf U))⟦(2 : ℤ)⟧) : f = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact eq_zero_of_affineOpens φ hdist hη
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ hη)
    (V := fun i : Bool => if i then C.U₁ else C.U₀)
    (Bool.forall_bool.2 ⟨C.isAffineOpen₀, C.isAffineOpen₁⟩)
    ((iSup_bool_eq.trans (sup_comm _ _)).trans C.sup_eq_top)
    (fun y a m hm => homologyVanishes_structureSheaf_of_neg U y hm a) (by simp) f

end DerivedGeometry.Prestack

end
