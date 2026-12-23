import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Canon.Lemmas.ClassicalLanglands.CurveBridge.QuasiCompact
import Canon.Lemmas.LanglandsSatake.Torus.FamilyFibre
import Canon.Lemmas.LanglandsSatake.Torus.StratumClosure
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SectionParts
import Canon.Lemmas.Unicity.Density
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Sections of the Beilinson–Drinfeld Grassmannian of a torus over different points

For points `a_j` of the affine Grassmannian of a torus `T` there is one section over `X^J` of the
Beilinson–Drinfeld Grassmannian that has the point `a_j` at the `j`-th coordinate of each tuple of
pairwise different points.  Over a domain of finite type every point of the Grassmannian with
everywhere different coordinates is a value of one of these sections.

## Main definitions and results

* `LanglandsSatake.sectionThrough`: the section through given points.
* `LanglandsSatake.exists_opens_isBlockSeparated_iff`: the tuples of different points are open.
* `LanglandsSatake.ext_of_map_eq`: points over a domain that agree at one rational point.
* `LanglandsSatake.exists_sectionPoint_eq_of_isDomain`,
  `LanglandsSatake.eq_of_sectionPoint_sectionThrough_eq`: the values of the sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

/-- A connected smooth scheme over an algebraically closed field is geometrically integral. -/
theorem AlgebraicGeometry.geometricallyIntegral_of_smooth {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] :
    GeometricallyIntegral f := by
  refine ⟨fun K _ y Z p q h => ?_⟩
  have : Smooth q := MorphismProperty.of_isPullback h ‹_›
  have := connectedSpace_pullback_of_isAlgClosed f y
  have : ConnectedSpace Z :=
    h.isoPullback.inv.homeomorph.surjective.connectedSpace h.isoPullback.inv.homeomorph.continuous
  have := LocallyOfFiniteType.isLocallyNoetherian q
  exact Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk (Scheme.isDomain_stalk_of_smooth q)

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] in
/-- The graphs of two maps to the curve are disjoint when the pair of them avoids the diagonal. -/
theorem disjoint_range_graph_iff {T : Over (Spec (CommRingCat.of k))} (ξ ξ' : T ⟶ X) :
    Disjoint (Set.range (graph ξ).left) (Set.range (graph ξ').left) ↔
      Set.range (lift ξ ξ').left ⊆ (diagonalComplement X : Set (X ⊗ X).left) := by
  have h : graph ξ ≫ X ◁ ξ' = lift ξ ξ' := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [graph]
  rw [Set.disjoint_left, Set.forall_mem_range, Set.range_subset_iff]
  refine forall_congr' fun t => ((mem_offGraph ξ' _).symm.trans ?_)
  exact Iff.of_eq (congrArg (fun f : T ⟶ X ⊗ X => f.left t ∈ diagonalComplement X) h)

variable (X) in
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] in
/-- The tuples of pairwise different points form an open part of a power of the curve. -/
theorem exists_opens_isBlockSeparated_iff (J : Type u) [Finite J] :
    ∃ U : (power X J).left.Opens, ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ power X J),
      IsBlockSeparated id x ↔ Set.range x.left ⊆ (U : Set (power X J).left) := by
  let g (p : J × J) : power X J ⟶ X ⊗ X := lift (coord (𝟙 _) p.1) (coord (𝟙 _) p.2)
  refine ⟨⟨⋂ p : {p : J × J // p.1 ≠ p.2}, (g p.1).left ⁻¹' (diagonalComplement X : Set _),
    isOpen_iInter_of_finite fun p => (diagonalComplement X).2.preimage (g p.1).left.continuous⟩,
    fun {T} x => ?_⟩
  have h (i j : J) : x ≫ g (i, j) = lift (coord x i) (coord x j) := by
    rw [comp_lift, ← coord_comp, ← coord_comp, Category.comp_id]
  have h' (i j : J) : Disjoint (Set.range (graph (coord x i)).left)
      (Set.range (graph (coord x j)).left) ↔
        ∀ t, x.left t ∈ (g (i, j)).left ⁻¹' (diagonalComplement X : Set _) := by
    rw [disjoint_range_graph_iff, ← h, Set.range_subset_iff]
    rfl
  refine ⟨fun hx => ?_, fun hx i j hij => (h' i j).2 fun t => Set.mem_iInter.1 (hx ⟨t, rfl⟩)
    ⟨(i, j), hij⟩⟩
  rintro _ ⟨t, rfl⟩
  exact Set.mem_iInter.2 fun p => (h' p.1.1 p.1.2).1 (hx p.1.1 p.1.2 p.2) t

/-- **Two points of the Grassmannian over a domain of finite type** with the same, everywhere
different coordinates are equal if they agree at one rational point. -/
theorem ext_of_map_eq {I : Type u} [Finite I] {R : CommAlgCat.{u} k} [IsDomain R]
    [Algebra.FiniteType k R] {y y' : (grassmannian X (torusScheme k M) I).obj R}
    (hx : Point.x y = Point.x y') (hy : IsBlockSeparated id (Point.x y))
    (φ : R ⟶ CommAlgCat.of k k)
    (h : (grassmannian X (torusScheme k M) I).map φ y =
      (grassmannian X (torusScheme k M) I).map φ y') : y = y' := by
  obtain ⟨x, c⟩ := y
  obtain ⟨x', c'⟩ := y'
  obtain rfl : x = x' := hx
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := geometricallyIntegral_of_smooth X.hom
  have : AlgebraicGeometry.IsIntegral (algSpecObj R).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of R)))
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsLocallyNoetherian (algSpecObj R).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of R)))
  have : AlgebraicGeometry.IsIntegral (X ⊗ algSpecObj R).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (pullback X.hom (algSpecObj R).hom))
  have : IsLocallyNoetherian (X ⊗ algSpecObj R).left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom (algSpecObj R).hom)
  let g : algSpecObj (CommAlgCat.of k k) ⟶ algSpecObj R := (algSpec (CommRingCat.of k)).map φ.op
  have hg : (X ◁ g).left ⁻¹ᵁ offGraphs x = offGraphs (g ≫ x) := by
    let := Fintype.ofFinite I
    rw [offGraphs, offGraphs, ClassicalLanglands.preimage_graphsComplementOpens]
    exact congrArg ClassicalLanglands.graphsComplementOpens
      (funext fun i => (coord_comp g x i).symm)
  have hs : lift (𝟙 X) (toUnit X ≫ algebraPoint k) ≫ X ◁ g =
      lift (𝟙 X) (toUnit X ≫ algebraPoint k ≫ g) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  refine congrArg (Point.mk x) (ext_of_fibreClass_eq (T := algSpecObj R) hy (algebraPoint k ≫ g) ?_)
  have h' : c.pullbackOpen (X ◁ g) (offGraphs_comp_le g x) =
      c'.pullbackOpen (X ◁ g) (offGraphs_comp_le g x) := eq_of_heq (Point.mk.inj h).2
  have key (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x))) :
      fibreClass c (algebraPoint k ≫ g) =
        (c.pullbackOpen (X ◁ g) (offGraphs_comp_le g x)).pullbackOpen
          (lift (𝟙 X) (toUnit X ≫ algebraPoint k)) (by rw [← hg, ← hs]; rfl) := by
    rw [TrivialisedTorsor.Class.pullbackOpen_pullbackOpen]
    exact TrivialisedTorsor.Class.pullbackOpen_congr c hs.symm _
  rw [key, key, h']

section Rational

variable {J : Type u} [Finite J] [IsIntegral X.left] [IsLocallyNoetherian X.left]

omit [Module.Finite ℤ M] in
/-- The loop classes of a value of a section are those of the section. -/
theorem loopClass_sectionPoint
    (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J)))))
    (x : algSpecObj (CommAlgCat.of k k) ⟶ power X J)
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    haveI := nonempty_preimage_offGraphs (Point.x (sectionPoint s x))
    haveI := nonempty_slice_offGraphs (algebraPoint k ≫ x)
    loopClass q (fibreClass (Point.cls (sectionPoint s x)) (algebraPoint k)) =
      loopClass q (fibreClass s (algebraPoint k ≫ x)) := by
  have := nonempty_preimage_offGraphs (Point.x (sectionPoint s x))
  have := nonempty_slice_offGraphs (algebraPoint k ≫ x)
  have hU : (lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ
        offGraphs (Point.x (sectionPoint s x)) =
      (lift (𝟙 X) (toUnit X ≫ algebraPoint k ≫ x)).left ⁻¹ᵁ offGraphs (𝟙 (power X J)) :=
    (congrArg (fun z => (lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ offGraphs z)
      (x_sectionPoint s x)).trans (preimage_offGraphs_algebraPoint x)
  rw [← loopClass_pullbackOpen q hU.le]
  refine congrArg (loopClass q) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).symm
  exact TrivialisedTorsor.Class.pullbackOpen_congr _
    ((slice_algebraPoint x).trans (Category.id_comp _).symm) _

/-- Two rational points of the Grassmannian over the same tuple are equal when they have the same
loop classes at its entries. -/
theorem ext_of_loopClass_coord {y y' : (grassmannian X (torusScheme k M) J).obj (CommAlgCat.of k k)}
    (hx : Point.x y = Point.x y')
    (h : ∀ j, haveI := nonempty_preimage_offGraphs (Point.x y)
      haveI := nonempty_preimage_offGraphs (Point.x y')
      loopClass (coord (algebraPoint k ≫ Point.x y) j) (fibreClass (Point.cls y) (algebraPoint k)) =
        loopClass (coord (algebraPoint k ≫ Point.x y) j)
          (fibreClass (Point.cls y') (algebraPoint k))) : y = y' := by
  obtain ⟨x, c⟩ := y
  obtain ⟨x', c'⟩ := y'
  obtain rfl : x = x' := hx
  have := nonempty_preimage_offGraphs x
  refine congrArg (Point.mk x)
    (ext_of_fibreClass_algebraPoint (class_ext_of_loopClass fun q hq => ?_))
  rw [preimage_offGraphs_algebraPoint,
    mem_preimage_slice_offGraphs_iff _ (IsLocalRing.closedPoint k)] at hq
  push Not at hq
  obtain ⟨j, hj⟩ := hq
  obtain rfl : q = coord (algebraPoint k ≫ x) j := LanglandsStatement.point_ext hj
  exact h j

end Rational

variable {J : Type u} [Finite J]

/-- The section over `X^J` of the Beilinson–Drinfeld Grassmannian of a torus with the points `a_j`
at the coordinates of the tuples of pairwise different points. -/
def sectionThrough (a : J → TorusGrassmannianPoints k M) :
    TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J)))) :=
  haveI := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  haveI := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  (existsUnique_loopClass_eq (X := X) a).choose

/-- The section has the given points at tuples of different points. -/
theorem loopClass_sectionThrough [IsIntegral X.left] [IsLocallyNoetherian X.left]
    (a : J → TorusGrassmannianPoints k M)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X J) (j : J)
    (hz : Function.Injective (coord z)) :
    haveI := nonempty_slice_offGraphs z
    loopClass (coord z j) (fibreClass (sectionThrough a) z) = a j :=
  (existsUnique_loopClass_eq (X := X) a).choose_spec.1 z j hz

/-- The section over `X²` through two points is their fusion section. -/
theorem isFusionSection_sectionThrough (a : ULift.{u} Bool → TorusGrassmannianPoints k M) :
    IsFusionSection (X := X) (a ⟨false⟩) (a ⟨true⟩) (sectionThrough a) := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  refine (isFusionSection_iff_loopClass _ _ _).2 fun z hne => ?_
  have hz : Function.Injective (coord z) := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]
  exact ⟨loopClass_sectionThrough a z _ hz, loopClass_sectionThrough a z _ hz⟩

omit [IsSeparated X.hom] [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] in
/-- The entries of a rational tuple with disjoint graphs are different. -/
theorem injective_coord_of_isBlockSeparated {x : algSpecObj (CommAlgCat.of k k) ⟶ power X J}
    (hx : IsBlockSeparated id x) : Function.Injective (coord (algebraPoint k ≫ x)) := by
  intro i j h
  by_contra hij
  have h' : coord x i = coord x j := by
    rwa [coord_comp, coord_comp, cancel_epi] at h
  have hd := hx i j hij
  rw [h'] at hd
  exact Set.disjoint_left.1 hd ⟨IsLocalRing.closedPoint k, rfl⟩ ⟨IsLocalRing.closedPoint k, rfl⟩

/-- Every rational point with different coordinates lies on one of these sections. -/
theorem exists_sectionPoint_sectionThrough_eq
    {y : (grassmannian X (torusScheme k M) J).obj (CommAlgCat.of k k)}
    (hy : IsBlockSeparated id (Point.x y)) :
    ∃ a : J → TorusGrassmannianPoints k M,
      sectionPoint (sectionThrough a) (Point.x y) = y := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := nonempty_preimage_offGraphs (Point.x y)
  let a (j : J) := loopClass (coord (algebraPoint k ≫ Point.x y) j)
    (fibreClass (Point.cls y) (algebraPoint k))
  refine ⟨a, (ext_of_loopClass_coord (x_sectionPoint (sectionThrough a) _).symm fun j => ?_).symm⟩
  rw [loopClass_sectionPoint]
  exact (loopClass_sectionThrough a _ j (injective_coord_of_isBlockSeparated hy)).symm

/-- Different sections have no common value at a tuple of different rational points. -/
theorem eq_of_sectionPoint_sectionThrough_eq {x : algSpecObj (CommAlgCat.of k k) ⟶ power X J}
    (hx : IsBlockSeparated id x) {a b : J → TorusGrassmannianPoints k M}
    (h : sectionPoint (X := X) (sectionThrough a) x = sectionPoint (sectionThrough b) x) :
    a = b := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have key (a : J → TorusGrassmannianPoints k M) (j : J) :
      haveI := nonempty_preimage_offGraphs (Point.x (sectionPoint (X := X) (sectionThrough a) x))
      loopClass (coord (algebraPoint k ≫ x) j) (fibreClass (Point.cls
        (sectionPoint (X := X) (sectionThrough a) x)) (algebraPoint k)) = a j := by
    rw [loopClass_sectionPoint]
    exact loopClass_sectionThrough a _ j (injective_coord_of_isBlockSeparated hx)
  have hcongr {y y' : (grassmannian X (torusScheme k M) J).obj (CommAlgCat.of k k)} (h : y = y')
      (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
      haveI := nonempty_preimage_offGraphs (Point.x y)
      haveI := nonempty_preimage_offGraphs (Point.x y')
      loopClass q (fibreClass (Point.cls y) (algebraPoint k)) =
        loopClass q (fibreClass (Point.cls y') (algebraPoint k)) := by
    subst h
    rfl
  exact funext fun j => (key a j).symm.trans ((hcongr h _).trans (key b j))

/-- **Over a domain of finite type** every point of the Grassmannian with everywhere different
coordinates is a value of one of the sections. -/
theorem exists_sectionPoint_eq_of_isDomain {R : CommAlgCat.{u} k} [IsDomain R]
    [Algebra.FiniteType k R] {y : (grassmannian X (torusScheme k M) J).obj R}
    (hy : IsBlockSeparated id (Point.x y)) :
    ∃ a : J → TorusGrassmannianPoints k M,
      sectionPoint (sectionThrough a) (Point.x y) = y := by
  obtain ⟨f, -⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (one_ne_zero (α := R))
  let φ : R ⟶ CommAlgCat.of k k := CommAlgCat.ofHom f
  obtain ⟨a, ha⟩ := exists_sectionPoint_sectionThrough_eq
    (y := (grassmannian X (torusScheme k M) J).map φ y) (hy.comp _)
  refine ⟨a, ext_of_map_eq (x_sectionPoint _ _) ?_ φ ((Point.map_map _ _ _).trans ha)⟩
  rwa [x_sectionPoint]

end LanglandsSatake

end
