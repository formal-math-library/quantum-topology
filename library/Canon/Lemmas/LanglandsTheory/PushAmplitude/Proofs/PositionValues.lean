import Canon.Lemmas.LanglandsTheory.PushAmplitude.LabelExtension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts
import Canon.Lemmas.LanglandsTheory.Spherical.Shapes

/-!
# Values at field points of one position over the generic point of the curve

Two field points of the Grassmannian of one point that are of the shape of one position after
extensions, at labels that come from no rational point, become points of one shape at one label
over a common extension, so a sheaf on the local Hecke space has values vanishing in the same
degrees at them.  So vanishing at smooth quasi-finite charts bounds the values at all points of
that position by the dimension of one model of such a point.  Conversely, bounds by position and
vanishing at constant labels give vanishing at charts when models of a position have bounded
dimension.

## Main results

* `LanglandsTheory.forall_homologyVanishes_of_common_label`: one position, labels agreeing;
* `LanglandsTheory.forall_homologyVanishes_iff_of_hasPositionShape`: one position, one vanishing;
* `LanglandsTheory.forall_homologyVanishes_of_positionModel`: from charts to the points of a
  position;
* `LanglandsTheory.valueVanishes_of_positions`: from the bounds by position to charts.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  ClassicalLanglands LanglandsStatement AlgebraicGeometry CartesianMonoidalCategory
open FactorisationOperation

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] in
/-- A point of the Grassmannian of one point has one label. -/
theorem subsingleton_label [IsProper X.hom] (A : RootedGrassmannianPoint k H X 0) :
    Subsingleton (Label A.point.chain.operation) := by
  rw [A.operation_eq]
  exact inferInstanceAs (Subsingleton (Fin 1))

omit [IsAlgClosed k] [CharZero k] in
/-- An algebra isomorphic to an algebraically closed field is local and its units are squares. -/
private theorem isLocalRing_and_isSquare_of_iso {A : CommAlgCat.{u} k} (L : Type u) [Field L]
    [Algebra k L] [IsAlgClosed L] (i : CommAlgCat.of k L ≅ A) :
    IsLocalRing A ∧ ∀ c : A, IsUnit c → IsSquare c := by
  let e : L ≃ₐ[k] A := CommAlgCat.algEquivOfIso i
  refine ⟨e.toRingEquiv.isLocalRing, fun c _ => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (e.symm c)
  exact ⟨e z, e.symm.injective (by rw [map_mul, e.symm_apply_apply, hz])⟩

variable (hH : HopfAlgebra.IsReductive k H) (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))

include hH in
/-- **Field points of one position whose labels agree in a common extension**: vanishing passes
from the one to the other. -/
theorem forall_homologyVanishes_of_common_label
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    (hR' : IsFieldAlgebra R')
    {y y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (hy' : (Prestack.dgPoints.algebra _).app _ y' = algebraVertex R')
    {c c' : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (m' : ClassicalPrestack.classicalPointAt y' ⟶ c')
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (f : (grassmannianGerbe k H X 0).p.obj c →ₐ[k] Ω)
    (f' : (grassmannianGerbe k H X 0).p.obj c' →ₐ[k] Ω)
    (hff' : ∀ i j, testHom (CommAlgCat.ofHom f) ≫ c.obj.point.chain.points i =
      testHom (CommAlgCat.ofHom f') ≫ c'.obj.point.chain.points j)
    (hs : HasPositionShape c.obj P l) (hs' : HasPositionShape c'.obj P l) {n : ℤ}
    (h : ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y').obj i
      ).toDGModule.HomologyVanishes n := by
  have := subsingleton_label c.obj
  have := subsingleton_label c'.obj
  let i₀ : Label c.obj.point.chain.operation :=
    labelMap (eqToHom (c.obj.operation_eq.trans c'.obj.operation_eq.symm)) 0
  have hff' := hff' i₀ 0
  obtain ⟨S, ε, z, z', d, d', ψ, ψ', e, e', hS, hz, hz', hψ, hψ'⟩ :=
    exists_common_fieldExtension hy hy' m m' Ω f f'
  let F := grassmannianRestriction M hM
  refine (forall_homologyVanishes_iff_of_fieldEdge F d' hy' hz' hR' hS n).2 ?_
  have hv : ValueVanishes _ F z n := by
    unfold ValueVanishes
    rw [tupleOf_sectionValue]
    exact (forall_homologyVanishes_iff_of_fieldEdge F d hy hz hR hS n).1 h
  let A := (ClassicalPrestack.classicalPointAt z).obj
  let B := (ClassicalPrestack.classicalPointAt z').obj
  have hA : IsLocalRing A.point.chain.algebra :=
    (isLocalRing_and_isSquare_of_iso Ω (ε ≪≫ eqToIso e)).1
  obtain ⟨hB, hsq⟩ := isLocalRing_and_isSquare_of_iso Ω (ε ≪≫ eqToIso e')
  have : IsLocalRing B.point.chain.algebra := hB
  have hp : ∀ i, B.point.chain.points i = testHom (eqToHom (e.symm.trans e')) ≫
      A.point.chain.points (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := by
    intro i
    rw [ψ.hom.hom.chain.points_eq, ψ'.hom.hom.chain.points_eq,
      Subsingleton.elim (labelMap ψ'.hom.hom.chain.operation i) 0,
      Subsingleton.elim (labelMap ψ.hom.hom.chain.operation _) i₀]
    refine (congrArg (fun φ => testHom φ ≫ _) hψ').trans (Eq.trans ?_
      (congrArg (fun φ => testHom _ ≫ testHom φ ≫ _) hψ).symm)
    simp only [PuncturedDiscData.testHom_comp, Category.assoc]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hff'.symm))).trans (Eq.symm ?_))
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) ((PuncturedDiscData.testHom_comp _ _).symm.trans
      (congrArg LanglandsStatement.testHom (eqToHom_trans _ _)))
  have : IsLocalRing (deRhamPointObject _ z).obj.point.chain.algebra := hA
  have : IsLocalRing (deRhamPointObject _ z').obj.point.chain.algebra := hB
  have hv' : ValueVanishes _ F z' n :=
    valueVanishes_grassmannianRestriction_of_hasPositionShape hH M hM (hz.trans hz'.symm) rfl rfl
      (eqToHom (e.symm.trans e')) ⟨_, rfl⟩ hsq hp (hasPositionShape_of_hom ψ.hom hs)
      (hasPositionShape_of_hom ψ'.hom hs') hv
  unfold ValueVanishes at hv'
  rwa [tupleOf_sectionValue] at hv'

include hH in
/-- One direction of `forall_homologyVanishes_iff_of_hasPositionShape`. -/
private theorem forall_homologyVanishes_of_hasPositionShape
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    (hR' : IsFieldAlgebra R')
    {y y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (hy' : (Prestack.dgPoints.algebra _).app _ y' = algebraVertex R')
    {c c' : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (m' : ClassicalPrestack.classicalPointAt y' ⟶ c')
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c))
    (hc' : IsField ((grassmannianGerbe k H X 0).p.obj c'))
    (hl : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c) (hl' : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c')
    (hs : HasPositionShape c.obj P l) (hs' : HasPositionShape c'.obj P l) {n : ℤ}
    (h : ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y').obj i
      ).toDGModule.HomologyVanishes n := by
  have := subsingleton_label c.obj
  have := subsingleton_label c'.obj
  let i₀ : Label c.obj.point.chain.operation :=
    labelMap (eqToHom (c.obj.operation_eq.trans c'.obj.operation_eq.symm)) 0
  obtain ⟨Ω, _, _, _, f, f', hff'⟩ := exists_extension_of_isField hc hc'
    (c.obj.point.chain.points i₀) (c'.obj.point.chain.points 0)
    (fun x hx => hl x fun i => (congrArg _ (Subsingleton.elim i i₀)).trans hx)
    (fun x hx => hl' x fun i => (congrArg _ (Subsingleton.elim i 0)).trans hx)
  exact forall_homologyVanishes_of_common_label hH M hM hR hR' hy hy' m m' Ω f f'
    (fun i j => by rw [Subsingleton.elim i i₀, Subsingleton.elim j 0]; exact hff') hs hs' h

include hH in
/-- **Field points of one position at labels over the generic point of the curve have values
vanishing in the same degrees.**  The position may appear after an extension. -/
theorem forall_homologyVanishes_iff_of_hasPositionShape
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    (hR' : IsFieldAlgebra R')
    {y y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (hy' : (Prestack.dgPoints.algebra _).app _ y' = algebraVertex R')
    {c c' : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (m' : ClassicalPrestack.classicalPointAt y' ⟶ c')
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c))
    (hc' : IsField ((grassmannianGerbe k H X 0).p.obj c'))
    (hl : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c) (hl' : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c')
    (hs : HasPositionShape c.obj P l) (hs' : HasPositionShape c'.obj P l) (n : ℤ) :
    (∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n) ↔
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y').obj i
      ).toDGModule.HomologyVanishes n :=
  ⟨forall_homologyVanishes_of_hasPositionShape hH M hM hR hR' hy hy' m m' hc hc' hl hl' hs hs',
    forall_homologyVanishes_of_hasPositionShape hH M hM hR' hR hy' hy m' m hc' hc hl' hl hs' hs⟩

include hH in
/-- **From charts to the field points of a position.**  If the values vanish above `s - d` at the
smooth quasi-finite charts of dimension `d` and one model of dimension `e` reaches injectively a
field point of the shape of `l` at a label from no rational point, they vanish above `s - e` at all
field points that are of the shape of `l` at such labels after an extension. -/
theorem forall_homologyVanishes_of_positionModel (s : ℤ)
    (hF : ∀ (d : ℕ) z, IsSmoothQuasiFiniteChart (grassmannianGerbe k H X 0) d z → ∀ n, s - d < n →
      ValueVanishes _ (grassmannianRestriction M hM) z n)
    {a b : (grassmannianGerbe k H X 0).obj} [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (hfin : HasFiniteRationalFibres _ a) {e : ℕ}
    (he : ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e) (φ : a ⟶ b)
    (hφ : Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom)
    (hb : IsField ((grassmannianGerbe k H X 0).p.obj b))
    (hlb : ∀ x, ¬ RootedGrassmannianPoint.IsAt x b) (hsb : HasPositionShape b.obj P l)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c))
    (hlc : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c) (hsc : HasPositionShape c.obj P l)
    {n : ℤ} (hn : s - e < n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  obtain ⟨S, z, ψ, χ, hS, hz, hψ⟩ := exists_fieldDGPoint hb
  refine (forall_homologyVanishes_iff_of_hasPositionShape hH M hM hS hR hz hy
    χ m hb hc hlb hlc hsb hsc n).1 ?_
  refine forall_homologyVanishes_of_model _ s hF hfin he hS hz (φ ≫ ψ) ?_ hn
  rw [(grassmannianGerbe k H X 0).p.map_comp]
  exact hψ.comp hφ

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A point over a field is at a rational point when a point under it is. -/
theorem isAt_of_hom {b c : (grassmannianGerbe k H X 0).obj}
    (hb : IsField ((grassmannianGerbe k H X 0).p.obj b))
    [Nontrivial ((grassmannianGerbe k H X 0).p.obj c)] (m : b ⟶ c)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (h : RootedGrassmannianPoint.IsAt x c) :
    RootedGrassmannianPoint.IsAt x b := fun i => by
  have := subsingleton_label b.obj
  have := subsingleton_label c.obj
  have : Nontrivial c.obj.point.chain.algebra := ‹_›
  let j : Label c.obj.point.chain.operation :=
    labelMap (eqToHom (c.obj.operation_eq.trans b.obj.operation_eq.symm)) i
  refine eq_of_testHom_comp_eq hb m.hom.hom.chain.map ?_
  refine ((congrArg (fun i => LanglandsStatement.testHom _ ≫ b.obj.point.chain.points i)
    (Subsingleton.elim i (labelMap m.hom.hom.chain.operation j))).trans
      ((m.hom.hom.chain.points_eq j).symm.trans (h j))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ x) ((congrArg LanglandsStatement.testHom
    (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans (PuncturedDiscData.testHom_comp _ _))

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **From the bounds by position to charts.**  If the values vanish at the field points at rational
labels and above `β l` at the others that are of the shape of a dominant `l` after an extension,
and if every model of dimension `e` reaching such a point injectively has `β l ≤ s - e`, they
vanish above
`s - d` at every smooth quasi-finite chart of dimension `d`. -/
theorem valueVanishes_of_positions (s : ℤ) (β : (Λ →+ ℤ) → ℤ)
    (hzero : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y) → ∀ (n : ℤ) i,
          ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes n)
    (hpos : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ (c : (grassmannianGerbe k H X 0).obj) (_ : ClassicalPrestack.classicalPointAt y ⟶ c)
          (l : Λ →+ ℤ), P.IsDominant l → IsField ((grassmannianGerbe k H X 0).p.obj c) →
          (∀ x, ¬ RootedGrassmannianPoint.IsAt x c) → HasPositionShape c.obj P l →
          ∀ n, β l < n → ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes n)
    (hdim : ∀ (a b : (grassmannianGerbe k H X 0).obj),
      IsDomain ((grassmannianGerbe k H X 0).p.obj a) →
      Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a) → HasFiniteRationalFibres _ a →
      ∀ (e : ℕ), ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e → ∀ φ : a ⟶ b,
        Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom →
        IsField ((grassmannianGerbe k H X 0).p.obj b) → (∀ x, ¬ RootedGrassmannianPoint.IsAt x b) →
        ∃ (c : (grassmannianGerbe k H X 0).obj) (_ : b ⟶ c) (l : Λ →+ ℤ),
          P.IsDominant l ∧ IsField ((grassmannianGerbe k H X 0).p.obj c) ∧
            HasPositionShape c.obj P l ∧ β l ≤ s - e)
    {d : ℕ} {z : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart (grassmannianGerbe k H X 0) d z) {n : ℤ} (hn : s - d < n) :
    ValueVanishes _ (grassmannianRestriction M hM) z n := by
  refine valueVanishes_of_models _ s (fun a ha hft hfin e he R hR y hy φ hφ j hj => ?_) hz hn
  by_cases hx : ∃ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y)
  · obtain ⟨x, hx⟩ := hx
    exact hzero R hR y hy x hx j
  have hb := isField_classicalPointAt hR hy
  obtain ⟨c, m, l, hl, hc, hsc, hle⟩ := hdim a _ ha hft hfin e he φ hφ hb fun x h => hx ⟨x, h⟩
  have := hc.nontrivial
  exact hpos R hR y hy c m l hl hc (fun x h => hx ⟨x, isAt_of_hom hb m h⟩) hsc j (hle.trans_lt hj)

end LanglandsTheory

end
