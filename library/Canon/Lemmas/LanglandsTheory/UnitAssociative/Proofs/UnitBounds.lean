import Canon.Lemmas.LanglandsTheory.CartanPosition.Orbit
import Canon.Lemmas.LanglandsTheory.Grassmannian.OrbitPoints
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitPoint
import Canon.Lemmas.LanglandsTheory.Proofs.PerverseShift
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionAttained
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# Bounds by position on the value of the trivial representation

A sheaf on the local Hecke space of one point that is perverse on the Grassmannian and is the delta
crystal at the unit over every rational point has, at the field points that are of the shape of a
dominant position `l` after an extension, no homology above `-⟨2ρ, l⟩`.  At rational labels it
has none at all unless `l = 0`, and then it is in degree zero: there the value is that at a
rational point of the orbit of `l`.  At the other labels the bound is that of perversity at the
charts, through a model of dimension `⟨2ρ, l⟩ + 1`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main results

* `LanglandsTheory.forall_homologyVanishes_of_isDeltaAtUnit`: the values at rational labels;
* `LanglandsTheory.forall_homologyVanishes_of_twoRho_lt`: the bound by position.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  ClassicalLanglands LanglandsStatement AlgebraicGeometry CartesianMonoidalCategory

namespace LanglandsTheory

/-- The ground algebra is a field algebra. -/
theorem isFieldAlgebra_groundSemifree (k : Type u) [Field k] :
    IsFieldAlgebra (groundSemifree k) :=
  ⟨(zeroHomologyGroundEquiv k).toMulEquiv.isField (Field.toIsField k),
    fun n hn => (isSmoothIntegral_ground k).discrete n hn⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- At a rational point of the orbit of `l` the delta crystal at the unit vanishes, unless
`l = 0` and the degree is zero. -/
theorem valueVanishes_fibreRestriction_of_mem_orbitPoints (hH : HopfAlgebra.IsReductive k H)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (hdelta : IsDeltaAtUnit P M hM x)
    {b : (grassmannianGerbeAt (H := H) x).obj} (hb : b ∈ pointsOver x (orbitPoints P x l))
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex (groundSemifree k))
    (i : deRhamPointObject _ y ≅ b) {n : ℤ} (hn : l ≠ 0 ∨ n ≠ 0) :
    ValueVanishes _ (fibreRestriction M hM x) y n := by
  obtain ⟨b₀, hb₀, -, hsupp, hline⟩ := hdelta
  by_cases hl : l = 0
  · subst hl
    obtain ⟨j⟩ := Grassmannian.nonempty_iso_of_mem_orbitPoints_zero hH P hb hb₀
    exact (hline y (isChart_ground _ hy) ⟨i ≪≫ j⟩).1 n (hn.resolve_left fun h => h rfl)
  refine hsupp 0 y (isChart_ground _ hy) (fun c ⟨j⟩ hk => ⟨fun φ => hl ?_⟩) n
  refine eq_of_mem_orbitPoints P hH (b := b₀) ?_ hb₀
  rw [mem_pointsOver_orbitPoints] at hb ⊢
  exact ⟨hb.1, hasPosition_of_hom P l (i.inv ≫ φ ≫ j.inv).hom.hom
    (nonempty_iso_of_mem_pointsOver hb₀) hb.2⟩

/-- **The values at rational labels**: at a field point that is of the shape of a dominant `l`
after an extension and has a rational label, the delta crystal at the unit has no homology, unless
`l = 0` and the degree is zero. -/
theorem forall_homologyVanishes_of_isDeltaAtUnit (hH : HopfAlgebra.IsReductive k H)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (hdelta : IsDeltaAtUnit P M hM x)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c)) (hx : RootedGrassmannianPoint.IsAt x c)
    (hl : P.IsDominant l) (hs : HasPositionShape c.obj P l) {n : ℤ} (hn : l ≠ 0 ∨ n ≠ 0) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  obtain ⟨b, hb⟩ := Grassmannian.exists_mem_orbitPoints hH P x hl
  obtain ⟨z, hz, ⟨i⟩⟩ :=
    GrassmannianValueFixtures.exists_point_over _ b (nonempty_iso_of_mem_pointsOver hb)
  let z' := (Prestack.dgPointsMap
    (ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion (H := H) x))).app _ z
  have hv := (valueVanishes_fibreRestriction_iff M hM x z n).1
    (valueVanishes_fibreRestriction_of_mem_orbitPoints hH hdelta hb hz i hn)
  unfold ValueVanishes at hv
  rw [tupleOf_sectionValue] at hv
  have hz' : (Prestack.dgPoints.algebra _).app _ z' = algebraVertex (groundSemifree k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra _) (op ⦋0⦌)) z).trans hz
  let _ : Field ((grassmannianGerbe k H X 0).p.obj c) := hc.toField
  let Ω := AlgebraicClosure ((grassmannianGerbe k H X 0).p.obj c : Type u)
  obtain ⟨e⟩ := nonempty_iso_of_mem_pointsOver hb
  let f : (grassmannianGerbe k H X 0).p.obj c →ₐ[k] Ω := IsScalarTower.toAlgHom k _ Ω
  let f' : (grassmannianGerbe k H X 0).p.obj b.obj →ₐ[k] Ω :=
    (Algebra.ofId k Ω).comp (CommAlgCat.algEquivOfIso e).toAlgHom
  refine forall_homologyVanishes_of_common_label hH M hM (isFieldAlgebra_groundSemifree k) hR
    hz' hy i.hom.hom m Ω f' f (fun p q => ?_)
    (hasPosition_iff_shape.1 (mem_pointsOver_orbitPoints.1 hb).2).2 hs hv
  rw [b.property p, hx q]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ x) ((PuncturedDiscData.testHom_comp _ _).symm.trans
    ((congrArg LanglandsStatement.testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
      (PuncturedDiscData.testHom_comp _ _)))

/-- **The bound by position**: above `-⟨2ρ, l⟩` there is no homology at the field points that are
of the shape of a dominant `l` after an extension. -/
theorem forall_homologyVanishes_of_twoRho_lt (hH : HopfAlgebra.IsReductive k H)
    (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit P M hM x)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c))
    (hl : P.IsDominant l) (hs : HasPositionShape c.obj P l) {n : ℤ} (hn : -(l P.twoRho) < n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  by_cases hx : ∃ x, RootedGrassmannianPoint.IsAt x c
  · obtain ⟨x, hx⟩ := hx
    refine forall_homologyVanishes_of_isDeltaAtUnit hH (hdelta x) hR hy m hc hx hl hs ?_
    by_cases h : l = 0
    · subst h
      exact Or.inr (ne_of_gt (by simpa using hn))
    · exact Or.inl h
  obtain ⟨N, hN, hperv⟩ := hperverse
  refine forall_homologyVanishes_of_position hH hl M hM 1 (fun d z hz j hj => ?_) hR hy m hc
    (fun x h => hx ⟨x, h⟩) hs (by omega)
  have h := (valueVanishes_iff_of_isShift _ (perverseShift 0) hN z (j - 1)).1
    (hperv.2 d z hz (j - 1) (by simp only [excludedDegrees, Set.mem_ofPred_eq]; omega))
  rwa [show j - 1 - perverseShift 0 = j by simp [perverseShift]] at h

end LanglandsTheory

end
