import Canon.Lemmas.LanglandsSatake.Torus.StratumClosure

/-!
# Sections of the Beilinson–Drinfeld Grassmannian of a torus without common values

Two sections over `X^I` agree on a closed subscheme of `X^I`, because the Grassmannian is
ind-projective.  So if they have a common value over some algebra that is not zero, they have one at
a rational point.  Sections over `X²` through two different pairs of points of `Gr_T` have none off
the diagonal, and sections over `X` through two different points none at all.

## Main results

* `LanglandsSatake.exists_sectionPoint_eq`: a common value at a rational point.
* `LanglandsSatake.subsingleton_of_sectionPoint_eq`: sections through different pairs.
* `LanglandsSatake.subsingleton_of_hasLoopClassAt`: sections with different points of `Gr_T` at a
  coordinate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] [QuasiCompact X.hom]

/-- **Sections with a common value** over an algebra that is not zero, at a point of an open part
`U`, have one at a rational point of `U`. -/
theorem exists_sectionPoint_eq {I : Type u} [Finite I]
    {s s' : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I))))}
    {U : (power X I).left.Opens} {R : CommAlgCat.{u} k} [Nontrivial R]
    {z : algSpecObj R ⟶ power X I} (hz : ∀ t, z.left t ∈ U)
    (h : sectionPoint s z = sectionPoint s' z) :
    ∃ y : algSpecObj (CommAlgCat.of k k) ⟶ power X I,
      y.left (IsLocalRing.closedPoint k) ∈ U ∧ sectionPoint s y = sectionPoint s' y := by
  let P := power X I
  have : IsSeparated P.hom := property_power_hom @IsSeparated ‹_› _
  have := (smooth_and_connectedSpace_power (X := X) (I := I)).1
  have hmap (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 P))))
      {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (z : (schemePointsUlift.{u, u + 1} P).obj R) :
      sectionPoint s ((schemePointsUlift.{u, u + 1} P).map φ z).down =
        (grassmannian X (torusScheme k M) I).map φ (sectionPoint s z.down) :=
    (Point.map_map _ _ _).symm
  let Z : Subfunctor (schemePointsUlift.{u, u + 1} P) :=
    { obj := fun R => {z | sectionPoint s z.down = sectionPoint s' z.down}
      map := fun φ z hz => (hmap s φ z).trans ((congrArg _ hz).trans (hmap s' φ z).symm) }
  have hZ : IsClosedSubfunctor Z := fun R z => by
    obtain ⟨J, hJ⟩ := (isIndProjectiveOnAlgebras_torus (M := M) (X := X) I).exists_ideal_map_eq_iff
      (sectionPoint s z.down) (sectionPoint s' z.down)
    refine ⟨J, fun S φ => Iff.trans ?_ (hJ S φ)⟩
    rw [← hmap, ← hmap]
    rfl
  obtain ⟨W, i, hi, hW⟩ := exists_isClosedImmersion_range_points_eq Z hZ
  obtain ⟨t⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  obtain ⟨x, hx⟩ := (hW R ⟨z⟩).1 h
  have hx : x.down ≫ i = z := hx
  have : JacobsonSpace P.left := LocallyOfFiniteType.jacobsonSpace P.hom
  obtain ⟨q, hq, hq'⟩ := nonempty_inter_closedPoints (X := P.left)
    (Z := (U : Set P.left) ∩ Set.range i.left) ⟨z.left t, hz t, x.down.left t, by rw [← hx]; rfl⟩
    (U.isOpen.isLocallyClosed.inter i.left.isClosedEmbedding.isClosed_range.isLocallyClosed)
  obtain ⟨y, rfl⟩ := range_rationalImage.{u, u + 1}.ge hq'
  obtain ⟨w, hw⟩ := exists_rationalPoint_of_mem_range.{u, u + 1} i (y := y) hq.2
  exact ⟨y.down, hq.1, (hW _ y).2 ⟨w, congrArg ULift.down hw⟩⟩

/-- **Sections through different pairs agree nowhere off the diagonal.**  Let `U` be an open part of
`X²` whose rational points are pairs of different points of the curve.  If sections over `X²`
through different pairs of points of `Gr_T` have the same value at a point of `U` over an algebra,
then this algebra is zero. -/
theorem subsingleton_of_sectionPoint_eq {a b a' b' : TorusGrassmannianPoints k M}
    {s s' : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (hs : IsFusionSection a b s) (hs' : IsFusionSection a' b' s') (hne : (a, b) ≠ (a', b'))
    {U : (power X (ULift.{u} Bool)).left.Opens}
    (hU : ∀ y : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool),
      y.left (IsLocalRing.closedPoint k) ∈ U → coord y ⟨false⟩ ≠ coord y ⟨true⟩)
    {R : CommAlgCat.{u} k} {z : algSpecObj R ⟶ power X (ULift.{u} Bool)} (hz : ∀ t, z.left t ∈ U)
    (h : sectionPoint s z = sectionPoint s' z) : Subsingleton R := by
  by_contra hR
  have := not_subsingleton_iff_nontrivial.1 hR
  obtain ⟨y, hyU, heq⟩ := exists_sectionPoint_eq hz h
  have hy := hU y hyU
  have hmem := mem_closure_pairStratum_iff_of_mem (a' := a') (b' := b')
    (sectionPoint_mem_pairStratum hs y hy)
  obtain ⟨rfl, rfl⟩ := hmem.1 (heq ▸ subset_closure (sectionPoint_mem_pairStratum hs' y hy))
  exact hne rfl

/-- **Sections with different points of `Gr_T` at a coordinate** have no common value over an
algebra that is not zero. -/
theorem subsingleton_of_hasLoopClassAt {I : Type u} [Finite I]
    {s s' : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I))))}
    {i : I} {a b : TorusGrassmannianPoints k M} (hab : a ≠ b)
    (hs : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I,
      ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧ HasLoopClassAt r (coord z i) a)
    (hs' : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I,
      ∃ r, TrivialisedTorsor.toClass r = fibreClass s' z ∧ HasLoopClassAt r (coord z i) b)
    {R : CommAlgCat.{u} k} {z z' : algSpecObj R ⟶ power X I}
    (h : sectionPoint s z = sectionPoint s' z') : Subsingleton R := by
  obtain rfl : z = z' := (x_sectionPoint s z).symm.trans
    ((congrArg Point.x h).trans (x_sectionPoint s' z'))
  by_contra hR
  have := not_subsingleton_iff_nontrivial.1 hR
  obtain ⟨y, -, hy⟩ := exists_sectionPoint_eq (U := ⊤) (fun _ => trivial) h
  obtain ⟨r, hr, ha⟩ := hs (algebraPoint k ≫ y)
  obtain ⟨r', hr', hb⟩ := hs' (algebraPoint k ≫ y)
  obtain ⟨q, hq, hqa⟩ := exists_fibreClass_sectionPoint s y hr
  obtain ⟨q', hq', hqb⟩ := exists_fibreClass_sectionPoint s' y hr'
  have key : ∀ {x x' : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k)} {r r'},
      x = x' → TrivialisedTorsor.toClass r = fibreClass (Point.cls x) (algebraPoint k) →
        TrivialisedTorsor.toClass r' = fibreClass (Point.cls x') (algebraPoint k) →
          ∀ {p}, HasLoopClassAt r p a → HasLoopClassAt r' p b → a = b := by
    rintro x _ r r' rfl hr hr' p h h'
    exact eq_of_hasLoopClassAt hr hr' h h'
  exact hab (key hy hq hq' (hqa _ _ ha) (hqb _ _ hb))

end LanglandsSatake

end
