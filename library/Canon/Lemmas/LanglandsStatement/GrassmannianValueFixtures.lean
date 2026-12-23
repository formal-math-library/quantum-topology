import Canon.DerivedGeometry.ClassicalDeRham
import Canon.LanglandsStatement.PerverseCrystal
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# Sheaves with one module for each algebra

A section of the family of modules over the algebras with coCartesian edges gives a sheaf on the
local Hecke spaces over each tuple whose parts have one position, and a crystal on a prestack is
constant for it when its value at each dg point is the section at the algebra.  The free modules
on no generators give the zero sheaf; a crystal constant for them vanishes at every point.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry

namespace LanglandsStatement.GrassmannianValueFixtures

variable {k : Type u} [Field k] [CharZero k]

/-- Over a vertex each part has one position. -/
theorem toFinPtd_vertex (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    SubOperation.toFinPtd (π := FactorisationOperad.toFinPtd) σ =
      (Functor.const _).obj (FinPtd.of 1) := by
  have hcard : ∀ x : SubOperation FactorisationOperad.toFinPtd σ, x.leaves.card = 1 := fun x => by
    obtain ⟨f, l, t, h₁, h₂, r⟩ := x
    obtain rfl : l = t := Fin.ext (by omega)
    rw [Finset.card_eq_one]
    refine ⟨r, Finset.ext fun a => ?_⟩
    rw [SubOperation.mem_leaves, Finset.mem_singleton,
      show σ.map (homOfLE (le_refl l)) = 𝟙 _ from σ.map_id _, positionMap_id]
    exact Option.some_inj
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (hcard x)) fun x y f => ?_
  obtain rfl : x = y := by
    obtain ⟨a, b, c, h₁, h₂, r⟩ := x
    obtain ⟨a', b', c', h₁', h₂', r'⟩ := y
    obtain rfl : a = a' := Fin.ext (by omega)
    obtain rfl : b = b' := Fin.ext (by omega)
    obtain rfl : c = c' := Fin.ext (by omega)
    have h := f.map_root
    rw [show σ.map (homOfLE f.last_le) = 𝟙 _ from σ.map_id _, positionMap_id] at h
    obtain rfl : r' = r := Option.some_injective _ h
    rfl
  rw [show f = 𝟙 x from Subsingleton.elim (α := SubOperation.Hom x x) _ _,
    CategoryTheory.Functor.map_id]
  exact congr_arg_heq (fun m : FinPtd.{u + 1} => 𝟙 m) (congrArg FinPtd.of (hcard x))

/-- A section of the modules over the algebras with coCartesian edges. -/
structure AlgebraSection (k : Type u) [CommRing k] where
  /-- The map to the family. -/
  map : DGAlgebra k ⟶ moduleFamily k
  toAlgebra : map ≫ moduleFamilyToAlgebra k = 𝟙 _
  toNFin : map ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)
  coCartesian : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (map.app _ e)

variable (k) in
/-- The zero modules. -/
def zeroModules : AlgebraSection k :=
  ⟨freeSection (PEmpty.elim : PEmpty.{u + 1} → ℤ), freeSection_toAlgebra _, freeSection_toNFin _,
    fun e => isCoCartesianEdge_freeSection _ e⟩

variable (k) in
/-- The algebras as modules over themselves. -/
def unitModules : AlgebraSection k :=
  ⟨unitSection k, unitSection_algebra k, unitSection_toNFin k, isCoCartesianEdge_unitSection⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (H X) in
/-- The sheaf of a section, over a vertex of the operators. -/
def sectionObject (s : AlgebraSection k) (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    (localHeckeSheaves k H X) _⦋0⦌ :=
  ⟨σ, pullback.snd _ _ ≫ pullback.snd _ _ ≫ s.map, by
    refine ⟨?_, fun e _ => ?_⟩
    · rw [moduleFamilyProj, comp_lift, Category.assoc, Category.assoc, s.toAlgebra,
        Category.assoc, Category.assoc, s.toNFin, Category.comp_id, partPoints.base]
      refine congrArg (lift _) ?_
      rw [SSet.comp_const, SSet.comp_const, toFinPtd_vertex]
      ext d x
      rfl
    · simp only [NatTrans.comp_app_apply]
      exact s.coCartesian _⟩

/-- A crystal whose modules are those of a section. -/
def IsConstant (s : AlgebraSection k) {Y : ClassicalPrestack k}
    (G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  (homVertexEquiv _ _).symm G.1.1.1 = Prestack.dgPoints.algebra Y.deRham ≫ s.map

/-- Pullback keeps it so. -/
theorem IsConstant.dmodPullback {s : AlgebraSection k} {Y Z : ClassicalPrestack k}
    {G : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant s G)
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    IsConstant s ((ClassicalPrestack.dmodPullback F).app _ G) := by
  let f := ClassicalPrestack.deRhamMap (k := k) F
  have hι : Prestack.pullback f ≫ (Prestack.QCohTensor Y.deRham).ι =
      (Prestack.QCohTensor Z.deRham).ι ≫
        (MonoidalClosed.pre (Prestack.dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} := rfl
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) G.1
  refine (congrArg (fun z => (homVertexEquiv _ _).symm z.1) e).trans ?_
  refine (homVertexEquiv_symm_pre_app (Prestack.dgPointsMap f) _).trans ?_
  refine (congrArg (Prestack.dgPointsMap f ≫ ·) h).trans ?_
  rw [← Category.assoc, Prestack.dgPointsMap_algebra]

/-- The structure crystal is constant for the algebras. -/
theorem isConstant_structureSheaf (Y : ClassicalPrestack k) :
    IsConstant (unitModules k) (Prestack.structureSheaf Y.deRham) :=
  Equiv.symm_apply_apply _ _

/-- A crystal constant for the algebras is the structure crystal. -/
theorem IsConstant.eq_structureSheaf {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant (unitModules k) G) :
    G = Prestack.structureSheaf Y.deRham := by
  refine Subtype.ext (Subtype.ext (Prod.ext
    ((homVertexEquiv _ _).symm.injective (h.trans (isConstant_structureSheaf Y).symm)) ?_))
  exact ((vertex_mem_fibre_iff _ _ _).1 G.2).trans
    ((vertex_mem_fibre_iff _ _ _).1 (Prestack.structureSheaf Y.deRham).2).symm

/-- The value of a constant crystal at a dg point. -/
theorem IsConstant.sectionValue_eq {s : AlgebraSection k} {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant s G)
    (y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionValue Y.deRham G y =
      s.map.app _ ((Prestack.dgPoints.algebra Y.deRham).app _ y) := by
  have e := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((Prestack.QCoh Y.deRham).ι ≫ (Prestack.QCohTensor Y.deRham).ι ≫ fst _ _) G
  have e' := congrArg (fun f : _ ⟶ moduleFamily k => f.app (op ⦋0⦌) y) (e.symm.trans h)
  refine Eq.trans ?_ e'
  refine congrArg (fun z => (Prestack.qcohEvaluation Y.deRham).app (op ⦋0⦌) (y, z)) ?_
  show G = (Prestack.QCoh Y.deRham : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op G
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- Zero modules have no homology. -/
theorem IsConstant.valueVanishes {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant (zeroModules k) G)
    (y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes Y G y n := by
  have e := h.sectionValue_eq y
  unfold ValueVanishes
  rw [e]
  intro _ a x _
  have hx : x = 0 := Finsupp.ext fun (i : PEmpty.{u + 1}) => i.elim
  rw [hx]
  exact zero_mem _

/-- Zero modules are supported in every set. -/
theorem IsConstant.isSupportedIn [IsAlgClosed k] {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant (zeroModules k) G)
    (Z : Set Y.obj) : IsSupportedIn Y G Z :=
  fun _ y _ _ n => h.valueVanishes y n

/-- Zero modules are no line. -/
theorem IsConstant.not_valueIsLine {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant (zeroModules k) G)
    (y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) : ¬ ValueIsLine Y G y := by
  have e := h.sectionValue_eq y
  rintro ⟨-, hl⟩
  revert hl
  rw [e]
  intro hl
  obtain ⟨x, -, hx, -⟩ := hl (show Fin _ from (0 : Fin 1))
  exact hx (by
    have hx0 : x = 0 := Finsupp.ext fun (i : PEmpty.{u + 1}) => i.elim
    rw [hx0]
    exact zero_mem _)

/-- A rational point has a chart of dimension zero. -/
theorem exists_point_over (Y : ClassicalPrestack k) (b : Y.obj)
    (hb : Nonempty (Y.p.obj b ≅ CommAlgCat.of k k)) :
    ∃ y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra Y.deRham).app _ y = algebraVertex (groundSemifree k) ∧
        Nonempty (deRhamPointObject Y y ≅ b) := by
  obtain ⟨e⟩ := hb
  let A := (toAnimated k).app (op ⦋0⦌) (algebraVertex (groundSemifree k))
  let R := ((animatedAlgebras.reducedPiZero k).app _ A : ComposableArrows _ 0).left
  have i : CommAlgCat.of k k ≅ R := CommAlgCat.isoMk
    (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
      (AlgEquiv.quotientBot k k)).symm.trans
      ((nilradicalQuotientEquiv (zeroHomologyGroundEquiv k).symm).trans
        (reducedPiZeroEquiv (algebraVertex (groundSemifree k)))))
  obtain ⟨b', φ, hφ⟩ := Y.exists_lift b (e ≪≫ i).hom
  have hb' : Y.p.obj b' = R := @IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ (e ≪≫ i).hom φ hφ
  have : IsIso φ := by
    have : IsIso (Y.p.map φ) := by
      rw [@IsHomLift.fac' _ _ _ _ Y.p _ _ _ _ (e ≪≫ i).hom φ hφ]
      infer_instance
    have := Y.isStronglyCocartesian φ
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map φ) φ
  exact ⟨⟨(⟨(ComposableArrows.mk₀ b', A), ComposableArrows.ext₀ hb'⟩,
    algebraVertex (groundSemifree k)), rfl⟩, rfl, ⟨(asIso φ).symm⟩⟩

end LanglandsStatement.GrassmannianValueFixtures

end
