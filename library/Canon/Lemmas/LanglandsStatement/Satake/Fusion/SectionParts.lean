import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Factor
import Canon.Lemmas.LanglandsSatake.Torus.FamilyRigidity

/-!
# The factorisation isomorphism on sections of the Grassmannian of a torus

Let `X` be a smooth separated connected curve over an algebraically closed field and `T` a torus.
For points `a_i` of the affine Grassmannian of `T`, indexed by a finite set `I`, there is exactly
one section over `X^I` of the Beilinson–Drinfeld Grassmannian which over every tuple of pairwise
different points of the curve has the point `a_i` at the coordinate `i`.  The factorisation
isomorphism takes it to the sections of the same kind for the blocks.  So it takes the value of a
fusion section through `a` and `b` at a pair of different points to the values at these two points
of the sections through `a` and through `b` over the curve.

## Main results

* `LanglandsSatake.existsUnique_loopClass_eq`: the section exists and is unique.
* `LanglandsSatake.isBlockPart_of_loopClass`: its parts near the blocks.
* `LanglandsStatement.IsFusionSection.isBlockPart`: the parts of a fusion section.
* `LanglandsStatement.IsFusionSection.factorisation_apply`: the factorisation isomorphism on it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.BeilinsonDrinfeld BeilinsonDrinfeldGrassmannian LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

namespace LanglandsSatake

variable [IsIntegral X.left] [IsLocallyNoetherian X.left] {I J : Type u} [Finite J]

/-- **There is exactly one section over `X^J`** of the Beilinson–Drinfeld Grassmannian of a torus
with given points of the affine Grassmannian at the coordinates of the tuples of pairwise different
points. -/
theorem existsUnique_loopClass_eq (a : J → TorusGrassmannianPoints k M) :
    ∃! s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J)))),
      ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X J) (j : J),
        haveI := nonempty_slice_offGraphs z
        Function.Injective (coord z) → loopClass (coord z j) (fibreClass s z) = a j := by
  classical
  have := Fintype.ofFinite J
  choose l hl using fun j => (cocharacterPoint_bijective k).2 (a j)
  obtain ⟨s, hs⟩ := exists_hasCoefficientAt_fibreClass (X := X) fun j => -l j
  have h : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X J) (j : J),
      haveI := nonempty_slice_offGraphs z
      Function.Injective (coord z) → loopClass (coord z j) (fibreClass s z) = a j := by
    intro z j hz
    have := nonempty_slice_offGraphs z
    obtain ⟨r, hr, hcoef⟩ := hs z
    refine (hasLoopClassAt_iff_loopClass _ hr _).1 ?_
    have h := hasLoopClassAt_of_hasCoefficientAt_of_smooth (hcoef (coord z j))
    simpa [hz.eq_iff, hl] using h
  refine ⟨s, h, fun s' hs' => ?_⟩
  refine ext_of_loopClass_distinct fun z j hz => ?_
  exact (hs' z j hz).trans (h z j hz).symm

/-- **The parts of a section near the blocks**: for a map `φ : J → I` the part near the block of `i`
of the section over `X^J` with the points `a_j` is the section over the power of the block with the
points `a_j` there. -/
theorem isBlockPart_of_loopClass (φ : J → I) (i : I) {a : J → TorusGrassmannianPoints k M}
    {s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J))))}
    {t : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X {j // φ j = i}))))}
    (hs : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X J) (j : J),
      haveI := nonempty_slice_offGraphs z
      Function.Injective (coord z) → loopClass (coord z j) (fibreClass s z) = a j)
    (ht : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X {j // φ j = i})
      (j : {j // φ j = i}), haveI := nonempty_slice_offGraphs z
        Function.Injective (coord z) → loopClass (coord z j) (fibreClass t z) = a j)
    {T : Over (Spec (CommRingCat.of k))} (z : T ⟶ power X J) :
    IsBlockPart φ i (Point.map z ⟨𝟙 _, s⟩) (Point.map (blockCoords φ z i) ⟨𝟙 _, t⟩) := by
  let β : power X J ⟶ power X {j // φ j = i} := blockCoords φ (𝟙 _) i
  suffices h : IsBlockPart φ i (⟨𝟙 _, s⟩ : Point X (torusScheme k M) J (power X J))
      (Point.map β ⟨𝟙 _, t⟩) by
    have h' := isBlockPart_map h z
    rwa [Point.map_map, ← blockCoords_comp, Category.comp_id] at h'
  let V := offGraphs (𝟙 (power X J) ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))
  have hβ : offGraphs (𝟙 (power X J)) ≤ (X ◁ β).left ⁻¹ᵁ offGraphs (𝟙 _) :=
    calc offGraphs (𝟙 (power X J)) ≤ offGraphs β := offGraphs_le_powerMap _ _
      _ = offGraphs (β ≫ 𝟙 _) := by rw [Category.comp_id]
      _ ≤ _ := offGraphs_comp_le _ _
  refine ⟨Category.comp_id _, ?_⟩
  refine Eq.trans (pullbackOpen_eq_of_loopClass_distinct (V := V) (d := t.pullbackOpen (X ◁ β) hβ)
    (fun z j hz hV => ?_) (openInclusion V) (fun y => y.2) le_rfl) ?_
  · have hj : φ j = i := by
      by_contra hj
      refine mem_offGraphs.1 hV ⟨j, hj⟩ ?_
      rw [coord_comp_powerMap]
      exact ⟨_, (sliceAt_coord z j _).symm⟩
    have := nonempty_slice_offGraphs z
    have := nonempty_slice_offGraphs (z ≫ β)
    have hc : ∀ l, coord (z ≫ β) l = coord z l.1 := fun l => by
      rw [← blockCoords_comp, Category.comp_id, coord_blockCoords]
    have hw : lift (𝟙 X) (toUnit X ≫ z) ≫ X ◁ β = lift (𝟙 X) (toUnit X ≫ z ≫ β) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hU : (lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X J)) ≤
        (lift (𝟙 X) (toUnit X ≫ z ≫ β)).left ⁻¹ᵁ offGraphs (𝟙 (power X {j // φ j = i})) :=
      fun y hy => by
        change (lift (𝟙 X) (toUnit X ≫ z ≫ β)).left y ∈ offGraphs _
        rw [← hw]
        exact hβ hy
    have key := ht (z ≫ β) ⟨j, hj⟩ fun l l' h => Subtype.ext (hz (by rwa [hc, hc] at h))
    rw [hc] at key
    refine (hs z j hz).trans (key.symm.trans ((loopClass_pullbackOpen _ hU _).symm.trans
      (congrArg (loopClass (coord z j)) ?_)))
    exact pullbackOpen_square t ((Category.id_comp _).trans hw.symm) _ _ _ _
  · exact (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen t _ _ _ _).trans
      (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen t _ _ _ _).symm

end LanglandsSatake

namespace LanglandsStatement

variable {a b : TorusGrassmannianPoints k M}
  {s : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))} {i : ULift.{u} Bool}
  {t : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X {j : ULift.{u} Bool // id j = i}))))}

/-- **The parts of a fusion section** through `a` and `b`, over any pair of points of the curve:
near the first point it is the section over the curve through `a`, near the second that through
`b`. -/
theorem IsFusionSection.isBlockPart (hs : IsFusionSection a b s)
    (ht : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X {j : ULift.{u} Bool // id j = i},
      ∃ r, TrivialisedTorsor.toClass r = fibreClass t z ∧
        HasLoopClassAt r (coord z ⟨i, rfl⟩) (if i.down then b else a))
    {T : Over (Spec (CommRingCat.of k))} (z : T ⟶ power X (ULift.{u} Bool)) :
    IsBlockPart id i (Point.map z ⟨𝟙 _, s⟩) (Point.map (blockCoords id z i) ⟨𝟙 _, t⟩) := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  refine LanglandsSatake.isBlockPart_of_loopClass id i (a := fun j => if j.down then b else a)
    (fun z j hz => ?_) (fun z j _ => ?_) z
  · have h := (LanglandsSatake.isFusionSection_iff_loopClass a b s).1 hs z (hz.ne (by simp))
    obtain ⟨_ | _⟩ := j
    exacts [h.1, h.2]
  · obtain ⟨r, hr, hra⟩ := ht z
    obtain ⟨j, rfl⟩ := j
    have := LanglandsSatake.nonempty_slice_offGraphs z
    exact (LanglandsSatake.hasLoopClassAt_iff_loopClass _ hr _).1 hra

/-- **The factorisation isomorphism on a fusion section** through `a` and `b`: its value at a pair
of different points goes to the values there of the sections over the curve through `a` and
through `b`. -/
theorem IsFusionSection.factorisation_apply (hs : IsFusionSection a b s)
    (ht : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X {j : ULift.{u} Bool // id j = i},
      ∃ r, TrivialisedTorsor.toClass r = fibreClass t z ∧
        HasLoopClassAt r (coord z ⟨i, rfl⟩) (if i.down then b else a))
    {c : separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _) ≅
      blockProduct X (torusScheme k M) id} (hc : IsFactorisation c) {R : CommAlgCat.{u} k}
    (y : (separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _)).obj R)
    (hy : Point.map y.1.x ⟨𝟙 _, s⟩ = y.1) :
    (c.hom.app R y).1 i = Point.map (blockCoords id y.1.x i) ⟨𝟙 _, t⟩ :=
  eq_of_isBlockPart_of_isBlockPart _ _ y.2 (hc R y i) (hy ▸ hs.isBlockPart ht y.1.x)

end LanglandsStatement
