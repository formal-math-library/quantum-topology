import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CompositeTriangles
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint

/-!
# Final objects at a point with an initial triple

Let the triples of a point `y` have a vertex `c` with left anodyne inclusion, an arrow `α` out of
`y` with a point of `Z` over its end.  The comma category at `y` is then that of the transport
along `α` over the value of `d` at `c`, so an object is strongly final if the composite of its
value along `α` with its arrow is Cartesian, and one exists if the value of `d` at `c` has a
Cartesian edge over the image of `α` (Lurie, *Higher topos theory*, Proposition 5.2.1.4).

## Main results

* `InfinityCat.LocalComma.isStronglyFinal_of_isCartesianEdge`: the criterion.
* `InfinityCat.LocalComma.exists_isStronglyFinal_of_isCartesianEdge`: existence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S C W : SSet.{u}} {q : X ⟶ S}

/-- The value of sections over a point. -/
def pointValue (q : X ⟶ S) (u : (Δ[0] : SSet.{u}) ⟶ S) : sectionsOver q u ⟶ X :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ sectionFamily q _ _

/-- Values over a point lie over it. -/
theorem pointValue_comp (u : (Δ[0] : SSet.{u}) ⟶ S) :
    pointValue q u ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ u := by
  rw [pointValue, Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst]

/-- The family of a map into sections over a point is its value. -/
theorem whiskerLeft_sectionFamily_point (u : (Δ[0] : SSet.{u}) ⟶ S) (h : W ⟶ sectionsOver q u) :
    Δ[0] ◁ h ≫ sectionFamily q _ _ = snd _ _ ≫ h ≫ pointValue q u := by
  have e : (Δ[0] : SSet.{u}) ◁ h =
      snd _ _ ≫ h ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  rw [e, pointValue, Category.assoc, Category.assoc]

/-- Sections over a point are their values. -/
theorem mono_pointValue (u : (Δ[0] : SSet.{u}) ⟶ S) : Mono (pointValue q u) :=
  ⟨fun h h' e => sectionsAt_hom_ext (by
    rw [whiskerLeft_sectionFamily_point, whiskerLeft_sectionFamily_point, e])⟩

/-- A family over a point is a family of sections over it. -/
theorem exists_comp_pointValue [Quasicategory S] [InnerFibration q] {u : (Δ[0] : SSet.{u}) ⟶ S}
    (f : W ⟶ X) (hf : f ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ u) :
    ∃ g : W ⟶ sectionsOver q u, g ≫ pointValue q u = f := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsAt (q := q) (g := fst (Δ[0] : SSet.{u}) Δ[0] ≫ u)
    (t := stdSimplex.obj₀Equiv.symm 0) (snd _ _ ≫ f)
    (by
      rw [Category.assoc, hf, baseAt_fst, ← Category.assoc]
      exact congrArg (· ≫ u) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (fun _ y => by
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr
        (isCoCartesianEdge_σ (p := q) inferInstance (f.app _ y))
      change f.app _ (W.σ 0 y) = X.σ 0 (f.app _ y)
      exact (σ_naturality_apply f 0 y))
  refine ⟨g, ?_⟩
  rw [whiskerLeft_sectionFamily_point] at hg
  have h := congrArg (lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫ ·) hg
  simpa only [lift_snd_assoc, Category.id_comp] using h

/-- The value of a restriction to a point. -/
theorem restriction_pointValue {u : (Δ[0] : SSet.{u}) ⟶ S} {b : C ⟶ S} (r : Δ[0] ⟶ C)
    (hr : r ≫ b = u) :
    restriction q r hr ≫ pointValue q u =
      lift (stdSimplex.isTerminalObj₀.from _ ≫ r) (𝟙 _) ≫ sectionFamily q _ _ := by
  refine ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (lift_snd (stdSimplex.isTerminalObj₀.from _) (𝟙 _)).symm)).trans ?_
  rw [Category.assoc, ← whiskerLeft_sectionFamily_point, restriction_family,
    lift_whiskerRight_assoc]

/-- Restriction to a point with left anodyne inclusion is a trivial fibration. -/
theorem trivialFibrations_restriction_of_leftAnodyne [Quasicategory S]
    (hq : IsCoCartesianFibration q) {u : (Δ[0] : SSet.{u}) ⟶ S} {b : C ⟶ S} {r : Δ[0] ⟶ C}
    (hc : leftAnodyne r) (hr : r ≫ b = u) : trivialFibrations (restriction q r hr) := by
  have : Mono r := stdSimplex.isTerminalObj₀.mono_from r
  exact trivialFibrations_restriction r hr
    ((descends_iff_extends hq).1 (descends_of_leftAnodyne hq hc b))

end MarkedPair

open MarkedPair

namespace LocalComma

variable {X S K Z L : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- A point with the identity arrow at its image. -/
def identityArrows (σ : L ⟶ K) : L ⟶ arrowTriples σ (𝟙 K) :=
  triplesLift σ (𝟙 K) (𝟙 L) (σ ≫ SSet.ArrowRetraction.constArrow K) σ
    (by rw [Category.id_comp, Category.assoc, constArrow_source, Category.comp_id])
    (by rw [Category.assoc, constArrow_target])

/-- Growing arrows start at the identities. -/
@[reassoc]
theorem ι₀_growTriples (σ : L ⟶ K) (z : Z ⟶ K) :
    ι₀ ≫ growTriples σ z = triplePoint σ z ≫ identityArrows σ := by
  apply triples_ext
  · rw [Category.assoc, growTriples, triplesLift_point, ι₀_fst_assoc, Category.assoc,
      identityArrows, triplesLift_point, Category.comp_id]
  · simp only [Category.assoc, growTriples, identityArrows, triplesLift_arrow, ι₀_grow]
    exact ((reassoc_of% (triplePoint_comp σ z)) _).symm
  · rw [Category.assoc, growTriples_end, ← comp_source, ← triplePoint_comp, identityArrows]
    simp only [Category.assoc, triplesLift_end]

/-- The identity at a point has left anodyne inclusion in the arrows out of it. -/
theorem leftAnodyne_identityArrows (y : (Δ[0] : SSet.{u}) ⟶ K) :
    leftAnodyne (identityArrows y) := by
  have : Mono (identityArrows y) := stdSimplex.isTerminalObj₀.mono_from _
  have hy : triplePoint y (𝟙 K) = stdSimplex.isTerminalObj₀.from _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) (growTriples y (𝟙 K))
    (stdSimplex.isTerminalObj₀.from _) (by rw [ι₀_growTriples, hy]) ?_ ?_
  · rw [ι₁_growTriples]
    apply triples_ext <;> simp only [toSlice, triplesLift_point, triplesLift_arrow,
      triplesLift_end, Category.id_comp, Category.comp_id]
  · apply triples_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, growTriples, triplesLift_arrow]
      rw [grow_comp, identityArrows, triplesLift_arrow, grow_constArrow, Category.assoc]
      exact congrArg (fun t => t ≫ y ≫ SSet.ArrowRetraction.constArrow K) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.assoc, growTriples_end]
      rw [← toHomotopy_comp, identityArrows, triplesLift_arrow, toHomotopy_comp_constArrow,
        triplesLift_end]
      exact congrArg (· ≫ y) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The long side of a composite triangle at a point, as an edge. -/
def longEdge (T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ stdSimplex.δ 1 ≫ T)

variable [Quasicategory S] [Quasicategory K]

section Point

variable (hq : IsCoCartesianFibration q) {y : (Δ[0] : SSet.{u}) ⟶ K}
  (c : Δ[0] ⟶ arrowTriples y z)

/-- The objects at the point with their arrows to `d` at the triple `c`, as a trivial fibration. -/
abbrev atTriple : comma q v z d y ⟶
    overObjects (localRestrict q v z y ≫ restriction q c rfl)
      ((restriction q c rfl).app _ (localValue q v z d y)) :=
  overObjects.mapSquare (𝟙 _) (restriction q c rfl) (Category.id_comp _).symm rfl

include hq in
/-- The comparison at a triple with left anodyne inclusion is a trivial fibration. -/
theorem trivialFibrations_atTriple (hc : leftAnodyne c) :
    trivialFibrations (atTriple (q := q) (v := v) (d := d) c) :=
  overObjects.trivialFibrations_mapSquare (fun _ _ _ _ => inferInstance)
    (trivialFibrations_restriction_of_leftAnodyne hq hc rfl)

/-- The edge from the identity at the point to the arrow of a triple. -/
abbrev growEdge : (Δ[1] : SSet.{u}) ⟶ arrowTriples y (𝟙 K) :=
  lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ growTriples y z

/-- Transport of sections along the arrow of a triple. -/
abbrev growTransformation (q : X ⟶ S) (v : K ⟶ S) :
    (sectionsOver q (tripleEnd y (𝟙 K) ≫ v) : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  lift (snd _ _ ≫ growEdge c) (fst _ _) ≫ sectionFamily q _ _

omit [Quasicategory S] [Quasicategory K] in
/-- Transport starts at the values at the identity. -/
theorem ι₀_growTransformation :
    ι₀ ≫ growTransformation c q v =
      restriction q (identityArrows y) rfl ≫ pointValue q _ := by
  rw [restriction_pointValue, growTransformation, comp_lift_assoc, ι₀_fst, ι₀_snd_assoc,
    growEdge, comp_lift_assoc]
  simp only [comp_const, Category.comp_id]
  refine congrArg (fun t => lift t (𝟙 _) ≫ sectionFamily q _ _) ?_
  rw [show lift ((const (stdSimplex.obj₀Equiv.symm 0) : (sectionsOver q _ : SSet.{u}) ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from _ ≫ c) (const (stdSimplex.obj₀Equiv.symm 0)) =
      (stdSimplex.isTerminalObj₀.from _ ≫ c) ≫ ι₀ from by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, ι₀_fst, Category.comp_id, ← Category.assoc]
          exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp [ι₀, comp_const],
    Category.assoc, ι₀_growTriples, Category.assoc,
    ← Category.assoc c, stdSimplex.isTerminalObj₀.hom_ext (c ≫ triplePoint y z) (𝟙 _),
    Category.id_comp]

omit [Quasicategory S] [Quasicategory K] in
/-- Transport ends at the values at the triple. -/
theorem ι₁_growTransformation :
    ι₁ ≫ growTransformation c q v =
      (localRestrict q v z y ≫ restriction q c rfl) ≫ pointValue q _ := by
  rw [restriction_comp, restriction_pointValue, growTransformation, comp_lift_assoc, ι₁_fst,
    ι₁_snd_assoc, growEdge, comp_lift_assoc]
  simp only [comp_const, Category.comp_id]
  refine congrArg (fun t => lift t (𝟙 _) ≫ sectionFamily q _ _) ?_
  rw [show lift ((const (stdSimplex.obj₀Equiv.symm 1) : (sectionsOver q _ : SSet.{u}) ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from _ ≫ c) (const (stdSimplex.obj₀Equiv.symm 1)) =
      (stdSimplex.isTerminalObj₀.from _ ≫ c) ≫ ι₁ from by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, ι₁_fst, Category.comp_id, ← Category.assoc]
          exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp [ι₁, comp_const],
    Category.assoc, ι₁_growTriples, Category.assoc]

/-- The image of the arrow of a triple in the base. -/
abbrev arrowEdgeAt (v : K ⟶ S) : (Δ[1] : SSet.{u}) ⟶ S :=
  growEdge c ≫ tripleEnd y (𝟙 K) ≫ v

omit [Quasicategory S] [Quasicategory K] in
/-- The image of the arrow starts at the image of the point. -/
theorem identityArrows_comp :
    SSet.const ((arrowEdgeAt c v).app _ (stdSimplex.obj₀Equiv.symm 0)) =
      (identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v : Δ[0] ⟶ S) := by
  rw [← const_comp]
  simp only [arrowEdgeAt, growEdge, comp_lift_assoc, Category.assoc, comp_const, Category.comp_id]
  rw [show lift ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from _ ≫ c) (const (stdSimplex.obj₀Equiv.symm 0)) = c ≫ ι₀ from by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, ι₀_fst, Category.comp_id, ← Category.assoc]
          conv_rhs => rw [← Category.id_comp c]
          exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp [ι₀, comp_const],
    Category.assoc, ι₀_growTriples_assoc]
  simp only [reassoc_of% (show c ≫ triplePoint y z = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)]

omit [Quasicategory S] [Quasicategory K] in
/-- The image of the arrow ends at the image of the end of the triple. -/
theorem triple_comp :
    SSet.const ((arrowEdgeAt c v).app _ (stdSimplex.obj₀Equiv.symm 1)) =
      (c ≫ tripleEnd y z ≫ z ≫ v : Δ[0] ⟶ S) := by
  rw [← const_comp]
  simp only [arrowEdgeAt, growEdge, comp_lift_assoc, Category.assoc, comp_const, Category.comp_id]
  rw [show lift ((const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from _ ≫ c) (const (stdSimplex.obj₀Equiv.symm 1)) = c ≫ ι₁ from by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, ι₁_fst, Category.comp_id, ← Category.assoc]
          conv_rhs => rw [← Category.id_comp c]
          exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp [ι₁, comp_const],
    Category.assoc, ι₁_growTriples_assoc, ← Category.assoc (toSlice y z), toSlice_end]
  simp only [Category.assoc]

include hq in
/-- Transport along the arrow of a triple is a coCartesian transformation. -/
theorem isCoCartesianTransformation_growTransformation :
    IsCoCartesianTransformation q (SSet.yonedaEquiv (arrowEdgeAt c v))
      (growTransformation c q v) := by
  have := hq.1
  refine ⟨?_, fun x => ?_⟩
  · rw [Equiv.symm_apply_apply, growTransformation, Category.assoc, sectionFamily_comp,
      lift_fst_assoc, baseAt_fst, Category.assoc]
  · rw [growTransformation, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp]
    have h := isCoCartesianEdge_sectionFamily (q := q) (g := fst (arrowTriples y (𝟙 K)) Δ[0] ≫
      tripleEnd y (𝟙 K) ≫ v) (t := stdSimplex.obj₀Equiv.symm 0) (SSet.yonedaEquiv (growEdge c)) x
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr h
    refine congrArg ((sectionFamily q _ _).app _) (Prod.ext rfl ?_)
    exact congrArg (fun f => (sectionsOver q (tripleEnd y (𝟙 K) ≫ v)).map f x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

omit [Quasicategory S] [Quasicategory K] in
/-- The growing arrow of a section is its transport. -/
theorem growEdge_sectionValue (w : (comma q v z d y) _⦋0⦌) :
    lift (SSet.const ((overObjects.base (localRestrict q v z y)
      (localValue q v z d y)).app _ w)) (𝟙 _) ≫ growTransformation c q v =
      lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ growTriples y z ≫ sectionValue w := by
  rw [growTransformation, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp,
    sectionValue, ← Category.assoc (lift _ _) (growTriples y z), comp_lift_assoc, comp_const,
    Category.comp_id]

omit [Quasicategory S] [Quasicategory K] in
/-- The arrow of an object at the triple, as an edge of sections over it. -/
theorem curve_pointValue (w : (comma q v z d y) _⦋0⦌) :
    arrowCurve w ≫ restriction q c rfl ≫ pointValue q _ =
      lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ arrowValue w := by
  rw [restriction_pointValue, comp_lift_assoc, Category.comp_id, arrowValue,
    lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc (arrowCurve w),
    stdSimplex.isTerminalObj₀.hom_ext (arrowCurve w ≫ stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _)]

omit [Quasicategory S] [Quasicategory K] in
/-- The arrow of the image of an object is the restricted arrow. -/
theorem arrowCurve_atTriple (w : (comma q v z d y) _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm ((atTriple c).app _ w)) =
      arrowCurve w ≫ restriction q c rfl := by
  rw [arrowCurve, Category.assoc, ← SSet.yonedaEquiv_symm_comp]
  exact congrArg (_ ≫ ·) (overObjects.homotopy_comp_mapSquare _)

omit [Quasicategory S] [Quasicategory K] in
/-- The object of the image of an object is the object. -/
theorem base_atTriple (w : (comma q v z d y) _⦋0⦌) :
    (overObjects.base _ _).app _ ((atTriple (q := q) (v := v) (d := d) c).app _ w) =
      (overObjects.base (localRestrict q v z y) (localValue q v z d y)).app _ w := by
  rw [← NatTrans.comp_app_apply]
  exact congrArg (fun φ => φ.app _ w) (show atTriple (q := q) (v := v) (d := d) c ≫
      overObjects.base _ _ = overObjects.base (localRestrict q v z y) (localValue q v z d y) from
    (Category.id_comp _).symm.trans ((overObjects.comp_mapSquare_base (𝟙 _)).trans
      ((Category.id_comp _).trans (Category.comp_id _))))

include hq in
/-- **An object is strongly final if its composite at an initial triple is Cartesian.** -/
theorem isStronglyFinal_of_isCartesianEdge (hc : leftAnodyne c) (w : (comma q v z d y) _⦋0⦌)
    {T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X} (hT : IsCompositeTriangle w c T)
    (hcart : SSet.IsCartesianEdge q (longEdge T)) : IsStronglyFinal w := by
  have := hq.1
  have hI : trivialFibrations (restriction q (identityArrows y)
      (rfl : identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v = _)) :=
    trivialFibrations_restriction_of_leftAnodyne hq (leftAnodyne_identityArrows y) rfl
  refine IsStronglyFinal.of_trivialFibration (trivialFibrations_atTriple hq c hc) ?_
  intro n τ hlast
  let C : SSet.QCat.{u} := ⟨sectionsOver q (tripleEnd y (𝟙 K) ≫ v),
    quasicategory_sectionsOver hq.1 _⟩
  let D : SSet.QCat.{u} := ⟨sectionsOver q (c ≫ tripleEnd y z ≫ z ≫ v),
    quasicategory_sectionsOver hq.1 _⟩
  let F : C ⟶ D := ObjectProperty.homMk (localRestrict q v z y ≫ restriction q c rfl)
  let j : D.obj ⟶ X := pointValue q _
  have : Mono j := mono_pointValue _
  have hhp := isCoCartesianTransformation_growTransformation (v := v) hq c
  let e := arrowEdgeAt c v
  let dc := (restriction q c (rfl : c ≫ tripleEnd y z ≫ z ≫ v = _)).app _ (localValue q v z d y)
  let r : (Δ[1] : SSet.{u}) ⟶ D.obj := arrowCurve w ≫ restriction q c rfl
  let σ : (Δ[2] : SSet.{u}) ⟶ X := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ T
  have hδ : ∀ i : Fin 3, stdSimplex.δ i ≫ σ =
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) ≫
        Δ[0] ◁ stdSimplex.δ i ≫ T := fun i => by
    rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc (stdSimplex.δ i), comp_lift,
      Category.comp_id]
    exact congrArg (fun t => lift t _ ≫ T) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨b', R', hb', hR', hR'₀, hR'₁⟩ := exists_extension_of_triangle (p := q) (C := C) (D := D)
    e (ι₀ ≫ growTransformation c q v) j
    ((pointValue_comp (q := q) _).trans ((congrArg (_ ≫ ·) (triple_comp c).symm).trans
      (comp_const _ _)))
    (fun {W} f hf => exists_comp_pointValue f (by rw [hf, ← triple_comp, comp_const]))
    F (growTransformation c q v) hhp rfl (ι₁_growTransformation c)
    (d := dc) (c := (overObjects.base (localRestrict q v z y) (localValue q v z d y)).app _ w)
    (σ := σ) (r := r)
    (by
      rw [Category.assoc, hT.over, lift_whiskerRight_assoc, compositeBase,
        lift_whiskerLeft_assoc, Category.id_comp]
      simp only [e, arrowEdgeAt, growEdge, Category.assoc, growTriples_end_assoc]
      rw [← Category.assoc (stdSimplex.σ 1), comp_lift, Category.comp_id, ← Category.assoc (stdSimplex.σ 1),
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.σ 1 ≫ stdSimplex.isTerminalObj₀.from _)
          (stdSimplex.isTerminalObj₀.from _)])
    (by rw [hδ, hT.first, lift_whiskerRight_assoc, growEdge_sectionValue])
    (by rw [hδ, hT.last, lift_whiskerRight_assoc, ← curve_pointValue c w, Category.assoc])
    (by rw [hδ]; exact hcart)
    (τ ≫ overObjects.base _ _) (overObjects.homotopy τ) (overObjects.ι₀_homotopy τ)
    (overObjects.ι₁_homotopy τ)
    (by rw [NatTrans.comp_app_apply, hlast, base_atTriple])
    (by
      have hH := congrArg (fun f => lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
        (𝟙 Δ[1]) ≫ overObjects.homotopy f)
        ((SSet.yonedaEquiv_symm_comp (boundaryVertex n (Fin.last (n + 1))) τ).trans
          (congrArg SSet.yonedaEquiv.symm hlast))
      simp only [overObjects.homotopy_comp, SSet.yonedaEquiv_symm_zero,
        whiskerRight_const_eq_snd, lift_snd_assoc, Category.id_comp] at hH
      rw [← SSet.yonedaEquiv_symm_zero ((atTriple c).app _ w), arrowCurve_atTriple] at hH
      exact hH)
    (fun f hf hfb => by
      obtain ⟨g, hg⟩ := exists_comp_pointValue (q := q)
        (u := identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v) f
        (by rw [hf, identityArrows_comp c |>.symm, comp_const])
      have := hI ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
      have sq : CommSq (τ ≫ overObjects.base _ _) ∂Δ[n + 1].ι
          (restriction q (identityArrows y) (rfl : identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v = _))
          g := ⟨by
        have := mono_pointValue (q := q) (identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v)
        rw [← cancel_mono (pointValue q (identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v))]
        rw [Category.assoc, Category.assoc, Category.assoc, hg, hfb, Category.assoc,
          ι₀_growTransformation]⟩
      exact ⟨sq.lift, sq.fac_left, by
        rw [ι₀_growTransformation, ← Category.assoc, sq.fac_right, hg]⟩)
  exact ⟨overObjects.mk b' R' hR'₀ hR'₁, overObjects.hom_ext
    (by rw [Category.assoc, overObjects.mk_base, hb'])
    (by rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hR'])⟩

include hq in
/-- **Final objects exist at a point with an initial triple** whose value of `d` is the target of
a Cartesian edge over the image of the arrow. -/
theorem exists_isStronglyFinal_of_isCartesianEdge (hc : leftAnodyne c) (g : X _⦋1⦌)
    (hgq : q.app _ g = SSet.yonedaEquiv (arrowEdgeAt c v))
    (hg₀ : X.δ 0 g = SSet.yonedaEquiv
      (lift (c ≫ tripleEnd y z) (SSet.const d) ≫ sectionFamily q _ _))
    (hg : SSet.IsCartesianEdge q g) :
    ∃ (w : (comma q v z d y) _⦋0⦌) (T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X),
      IsCompositeTriangle w c T ∧ SSet.IsCartesianEdge q (longEdge T) ∧ IsStronglyFinal w := by
  have := hq.1
  let C : SSet.QCat.{u} := ⟨sectionsOver q (tripleEnd y (𝟙 K) ≫ v),
    quasicategory_sectionsOver hq.1 _⟩
  let D : SSet.QCat.{u} := ⟨sectionsOver q (c ≫ tripleEnd y z ≫ z ≫ v),
    quasicategory_sectionsOver hq.1 _⟩
  let F : C ⟶ D := ObjectProperty.homMk (localRestrict q v z y ≫ restriction q c rfl)
  let j : D.obj ⟶ X := pointValue q _
  have : Mono j := mono_pointValue _
  have hhp := isCoCartesianTransformation_growTransformation (v := v) hq c
  let dc := (restriction q c (rfl : c ≫ tripleEnd y z ≫ z ≫ v = _)).app _ (localValue q v z d y)
  obtain ⟨x, σ, r, hσp, hσ₂, hσ₁, hσ₀, hr₁, hr₀⟩ := exists_triangle_of_arrow (p := q)
    (C := C) (D := D) (arrowEdgeAt c v) (ι₀ ≫ growTransformation c q v)
    (fun {W} f hf => by
      obtain ⟨g', hg'⟩ := exists_comp_pointValue (q := q)
        (u := identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v) f
        (by rw [hf, ← identityArrows_comp c, comp_const])
      have := trivialFibrations_restriction_of_leftAnodyne hq (leftAnodyne_identityArrows y)
        (rfl : identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v = _) (⊥ : W.Subcomplex).ι
        (MorphismProperty.monomorphisms.infer_property _)
      let b : ((⊥ : W.Subcomplex) : SSet.{u}) ⟶ sectionsOver q (tripleEnd y (𝟙 K) ≫ v) :=
        { app := fun k => TypeCat.ofHom fun y => y.2.elim
          naturality := fun k k' f => ConcreteCategory.hom_ext _ _ fun y => y.2.elim }
      have sq : CommSq b (⊥ : W.Subcomplex).ι
          (restriction q (identityArrows y) (rfl : identityArrows y ≫ tripleEnd y (𝟙 K) ≫ v = _))
          g' := ⟨SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun y => y.2.elim⟩
      exact ⟨sq.lift, by rw [ι₀_growTransformation, ← Category.assoc, sq.fac_right, hg']⟩)
    j (fun {W} f hf => exists_comp_pointValue f (by rw [hf, ← triple_comp, comp_const]))
    F (growTransformation c q v) hhp rfl (ι₁_growTransformation c) dc g hgq
    (by
      rw [hg₀]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, ← const_comp, ← const_comp,
        ← const_comp, Category.assoc, Category.assoc,
        ← Category.assoc (restriction q (tripleEnd y z) rfl), restriction_comp,
        restriction_pointValue, comp_lift_assoc, Category.comp_id,
        ← Category.assoc (SSet.const d : Δ[0] ⟶ _), stdSimplex.isTerminalObj₀.hom_ext
          ((SSet.const d : Δ[0] ⟶ _) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp])
  let u : (overObjects (localRestrict q v z y ≫ restriction q c rfl) dc) _⦋0⦌ :=
    SSet.yonedaEquiv (overObjects.mk (SSet.const x) (snd _ _ ≫ r)
      (by rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const, hr₁, const_comp]; rfl)
      (by rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const, hr₀]))
  have hu := Equiv.symm_apply_apply SSet.yonedaEquiv (overObjects.mk (SSet.const x) (snd _ _ ≫ r)
      (show ι₀ ≫ snd _ _ ≫ r = SSet.const x ≫ localRestrict q v z y ≫ restriction q c rfl by
        rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const, hr₁, const_comp]; rfl)
      (show ι₁ ≫ snd _ _ ≫ r = SSet.const dc by
        rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const, hr₀]))
  have := trivialFibrations_atTriple (q := q) (v := v) (d := d) hq c hc
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let b : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ comma q v z d y :=
    { app := fun k => TypeCat.ofHom fun y => y.2.elim
      naturality := fun k k' f => ConcreteCategory.hom_ext _ _ fun y => y.2.elim }
  have sq : CommSq b (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (atTriple (q := q) (v := v) (d := d) c) (SSet.yonedaEquiv.symm u) :=
    ⟨SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun y => y.2.elim⟩
  let w := SSet.yonedaEquiv sq.lift
  have hw : (atTriple c).app _ w = u := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  have hwx : (overObjects.base (localRestrict q v z y) (localValue q v z d y)).app _ w = x := by
    rw [← base_atTriple c w, hw, ← SSet.yonedaEquiv_comp, overObjects.mk_base,
      ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  have hwr : arrowCurve w ≫ restriction q c rfl = r := by
    rw [← arrowCurve_atTriple c w, hw, hu, overObjects.homotopy_mk, lift_snd_assoc,
      Category.id_comp]
  let T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X := snd _ _ ≫ σ
  have hs : ∀ W : SSet.{u}, (c ▷ W) = snd (Δ[0] : SSet.{u}) W ≫
      lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) := fun W => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hT : IsCompositeTriangle w c T := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, hσp, hs Δ[2], Category.assoc, compositeBase, lift_whiskerLeft_assoc,
        Category.id_comp]
      simp only [arrowEdgeAt, growEdge, Category.assoc, growTriples_end_assoc]
      rw [← Category.assoc (stdSimplex.σ 1), comp_lift, Category.comp_id,
        ← Category.assoc (stdSimplex.σ 1),
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.σ 1 ≫ stdSimplex.isTerminalObj₀.from _)
          (stdSimplex.isTerminalObj₀.from _)]
    · rw [whiskerLeft_snd_assoc, hσ₂, hs Δ[1], Category.assoc, ← growEdge_sectionValue, hwx]
    · rw [whiskerLeft_snd_assoc, hσ₀, hs Δ[1], Category.assoc, ← curve_pointValue c w,
        ← Category.assoc (arrowCurve w), hwr]
  have hlong : SSet.IsCartesianEdge q (longEdge T) := by
    rw [longEdge, whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp, hσ₁,
      Equiv.apply_symm_apply]
    exact hg
  exact ⟨w, T, hT, hlong, isStronglyFinal_of_isCartesianEdge hq c hc w hT hlong⟩

end Point

end LocalComma

end InfinityCat
