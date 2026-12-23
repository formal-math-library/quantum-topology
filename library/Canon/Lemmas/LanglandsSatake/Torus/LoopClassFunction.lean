import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve
import Canon.Lemmas.LanglandsSatake.Torus.LoopClassUnique

/-!
# The loop class of a class of trivialised torus torsors

On a smooth separated integral curve over an algebraically closed field a torsor under a torus
trivialised on a non-empty open subset has exactly one point of the affine Grassmannian at each
rational point: `t^{-l}`, where `l` is its order there.  It depends only on the isomorphism class
and does not change when the open subset shrinks.

## Main results

* `LanglandsSatake.hasLoopClassAt_iff_eq`: the loop class is `t^{-l}`, `l` the order.
* `LanglandsSatake.hasLoopClassAt_iff_loopClass`: it is a function of the isomorphism class.
* `LanglandsSatake.loopClass_pullbackOpen`: it is unchanged by shrinking the open subset.
* `LanglandsSatake.exists_rationalPoint_of_notMem`: outside a non-empty open subset of a curve
  there are only rational points.
* `LanglandsSatake.class_ext_of_loopClass`: the loop classes determine the class.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsLocallyNoetherian X.left]

/-- The order of a class is unchanged by shrinking the open subset of the trivialisation. -/
theorem classOrder_pullbackOpen {U U' : X.left.Opens} [Nonempty U] [Nonempty U'] (h : U' ≤ U)
    (x : X.left) [IsDiscreteValuationRing (X.left.presheaf.stalk x)]
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) :
    classOrder x (c.pullbackOpen (𝟙 X) (show U' ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from h)) =
      classOrder x c := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨V, σ, g, hne, hxV, hσ, hg, hord⟩ := (hasCoefficientAt_iff a x _).2 rfl
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have := nonempty_inf V U'
  have : Nonempty (V ⊓ U : X.left.Opens) := hne
  have key := hasCoefficientAt_pullback a (𝟙 X)
    (show U' ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from h) (show V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ V from le_rfl)
    σ hσ g hg hxV (trivialisedOrder x a) fun χ => by
      refine Eq.trans ?_ (hord χ)
      rw [← germToFunctionField_res (inf_le_inf_left V h) (characterValue g χ)]
      rfl
  exact (hasCoefficientAt_iff _ x _).1 key

/-- The trivial class has order zero everywhere. -/
theorem classOrder_unit {U : X.left.Opens} [Nonempty U] (x : X.left)
    [IsDiscreteValuationRing (X.left.presheaf.stalk x)]
    [Flat (torusScheme k M).hom] [LocallyOfFinitePresentation (torusScheme k M).hom] :
    classOrder x (TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion U)) = 0 := by
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨x, trivial⟩⟩
  rw [← TrivialisedTorsor.Class.pullbackOpen_trivial (U := (⊤ : X.left.Opens)) (𝟙 X)
    (show U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ ⊤ from le_top), classOrder_pullbackOpen le_top]
  exact classOrder_eq_zero (show x ∈ (⊤ : X.left.Opens) from trivial) _

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  {U : X.left.Opens} [Nonempty U] (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The point of the affine Grassmannian at `p` of a class of trivialised torsors: `t^{-l}` for
`l` the order of the class at `p`. -/
def loopClass (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) :
    TorusGrassmannianPoints k M :=
  cocharacterPoint k (-classOrder (p.left (IsLocalRing.closedPoint k)) c)

/-- The point at `p` of the class, by its defining formula. -/
theorem loopClass_toClass (a : TrivialisedTorsor (torusScheme k M) (openInclusion U)) :
    loopClass p a.toClass =
      cocharacterPoint k (-trivialisedOrder (p.left (IsLocalRing.closedPoint k)) a) :=
  rfl

/-- The loop class is unchanged by shrinking the open subset of the trivialisation. -/
theorem loopClass_pullbackOpen {U' : X.left.Opens} [Nonempty U'] (h : U' ≤ U)
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) :
    loopClass p (c.pullbackOpen (𝟙 X) (show U' ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from h)) =
      loopClass p c :=
  congrArg (fun l => cocharacterPoint k (-l)) (classOrder_pullbackOpen h _ c)

variable [Module.Finite ℤ M]

/-- The loop class is `t^λ` exactly when the order is `-λ`. -/
theorem loopClass_eq_cocharacterPoint_iff
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) (l : M →+ ℤ) :
    loopClass p c = cocharacterPoint k l ↔
      classOrder (p.left (IsLocalRing.closedPoint k)) c = -l :=
  (cocharacterPoint_bijective k).1.eq_iff.trans neg_eq_iff_eq_neg

/-- The trivial class has the base point as loop class everywhere. -/
theorem loopClass_unit [Flat (torusScheme k M).hom]
    [LocallyOfFinitePresentation (torusScheme k M).hom] :
    loopClass p (TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion U)) = 0 := by
  rw [loopClass, classOrder_unit, neg_zero, ← cocharacterEquiv_apply, map_zero]

/-- At a point of the open subset of the trivialisation the loop class is the base point. -/
theorem loopClass_eq_zero_of_mem (hp : p.left (IsLocalRing.closedPoint k) ∈ U)
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) : loopClass p c = 0 := by
  rw [loopClass, classOrder_eq_zero hp, neg_zero, ← cocharacterEquiv_apply, map_zero]

omit p [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- A point of a smooth integral curve outside a non-empty open subset is a rational point. -/
theorem exists_rationalPoint_of_notMem {y : X.left} (hy : y ∉ U) :
    ∃ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, q.left (IsLocalRing.closedPoint k) = y := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨V, hV, hyV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.left.Opens)) (x := y) trivial
  have : IsAffine V := hV
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have hcl : IsClosed ({y} : Set X.left) := by
    refine isClosed_singleton_of_isLocallyClosed_singleton ?_
    have : SmoothOfRelativeDimension 1 (V.ι ≫ X.hom) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (V.ι ≫ X.hom))
    rcases ClassicalLanglands.CurveBridge.eq_genericPoint_or_isClosed (V.ι ≫ X.hom)
      (⟨y, hyV⟩ : V) with h | h
    · refine absurd ?_ hy
      have hη : y = genericPoint X.left :=
        (congrArg V.ι h).trans (genericPoint_eq_of_isOpenImmersion V.ι)
      rw [hη]
      exact ((genericPoint_spec X.left).mem_open_set_iff U.isOpen).2
        (by simpa using Set.nonempty_coe_sort.1 ‹Nonempty U›)
    · obtain ⟨C, hC, hC'⟩ := isClosed_induced_iff.1 h
      refine ⟨V, C, V.isOpen, hC, Set.ext fun z => ⟨?_, fun hz => ?_⟩⟩
      · rintro rfl
        exact ⟨hyV, (Set.ext_iff.1 hC' ⟨z, hyV⟩).2 rfl⟩
      · exact congrArg Subtype.val ((Set.ext_iff.1 hC' ⟨z, hz.1⟩).1 hz.2 : (⟨z, hz.1⟩ : V) = _)
  exact ⟨Over.homMk (pointOfClosedPoint X.hom y hcl) (pointOfClosedPoint_comp X.hom y hcl),
    pointOfClosedPoint_apply X.hom y hcl _⟩

/-- The loop classes at the rational points outside the open subset determine the class. -/
theorem class_ext_of_loopClass
    {c c' : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)}
    (h : ∀ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      q.left (IsLocalRing.closedPoint k) ∉ U → loopClass q c = loopClass q c') : c = c' := by
  refine classOrder_injective (fun y hy => ?_) fun y hy _ => ?_
  · obtain ⟨q, rfl⟩ := exists_rationalPoint_of_notMem hy
    exact isDiscreteValuationRing_point q
  · obtain ⟨q, rfl⟩ := exists_rationalPoint_of_notMem hy
    exact neg_injective ((cocharacterPoint_bijective k).1 (h q hy))

/-- **The loop class is `t^{-l}`**, `l` the order: whatever the uniformiser, the section on the
disc and the loop. -/
theorem hasLoopClassAt_iff_eq (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (y : TorusGrassmannianPoints k M) :
    HasLoopClassAt a p y ↔
      y = cocharacterPoint k (-trivialisedOrder (p.left (IsLocalRing.closedPoint k)) a) := by
  have h := (hasCoefficientAt_iff a (ratPointImage p) _).2 rfl
  refine ⟨eq_cocharacterPoint_of_hasLoopClassAt h, ?_⟩
  rintro rfl
  exact hasLoopClassAt_of_hasCoefficientAt h

/-- **The loop class is a function of the isomorphism class.** -/
theorem hasLoopClassAt_iff_loopClass
    {a : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
    {c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)} (h : a.toClass = c)
    (y : TorusGrassmannianPoints k M) : HasLoopClassAt a p y ↔ loopClass p c = y := by
  subst h
  exact (hasLoopClassAt_iff_eq p a y).trans eq_comm

/-- Isomorphic trivialised torsors have the same loop classes. -/
theorem hasLoopClassAt_congr {a b : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
    (h : a.toClass = b.toClass) (y : TorusGrassmannianPoints k M) :
    HasLoopClassAt a p y ↔ HasLoopClassAt b p y :=
  (hasLoopClassAt_iff_loopClass p h y).trans (hasLoopClassAt_iff_loopClass p rfl y).symm

variable [IsSeparated X.hom]

omit p [IsLocallyNoetherian X.left] in
/-- On the slice through a rational point of the power the complement of the graphs is not
empty. -/
theorem nonempty_slice_offGraphs {I : Type u} [Finite I]
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    Nonempty ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) : X.left.Opens) := by
  refine ⟨⟨genericPoint X.left,
    (mem_preimage_slice_offGraphs_iff z (IsLocalRing.closedPoint k)).2 fun i hi => ?_⟩⟩
  have := isDiscreteValuationRing_point (coord z i)
  rw [← hi] at this
  exact IsDiscreteValuationRing.not_isField (X.left.presheaf.stalk (genericPoint X.left))
    (Field.toIsField X.left.functionField)

/-- The conditions of a fusion section are conditions on the loop classes of its fibres. -/
theorem isFusionSection_iff_loopClass (a b : TorusGrassmannianPoints k M)
    (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    IsFusionSection a b s ↔
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool),
        have := nonempty_slice_offGraphs z
        coord z ⟨false⟩ ≠ coord z ⟨true⟩ →
          loopClass (coord z ⟨false⟩) (fibreClass s z) = a ∧
            loopClass (coord z ⟨true⟩) (fibreClass s z) = b := by
  refine forall₂_congr fun z hne => ?_
  have := nonempty_slice_offGraphs z
  constructor
  · rintro ⟨r, hr, ha, hb⟩
    exact ⟨(hasLoopClassAt_iff_loopClass _ hr _).1 ha, (hasLoopClassAt_iff_loopClass _ hr _).1 hb⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨r, hr⟩ := TrivialisedTorsor.exists_toClass_eq (fibreClass s z)
    exact ⟨r, hr, (hasLoopClassAt_iff_loopClass _ hr _).2 ha,
      (hasLoopClassAt_iff_loopClass _ hr _).2 hb⟩

end LanglandsSatake

end
