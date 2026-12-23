import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.LanglandsSatake.Torus.IndProjective
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.DiagonalLocus
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.SectionMaps
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.RationalSupport

/-!
# Supports of crystals over pairs of equal points

Let a functor of sets on algebras be ind-projective over a separated scheme locally of finite type
over a field.  Its points come from points over algebras of finite type, and two points agree on a
closed locus.  The Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` of a torus is such a functor, so a
crystal on it is supported over the diagonal exactly when it vanishes off the points with equal
coordinates.

## Main results

* `LanglandsStatement.exists_hom_setPrestack`,
  `LanglandsStatement.hasIsomorphismAlgebras_setPrestack`: ind-projective functors.
* `LanglandsStatement.isSupportedIn_equalPairs_iff`: crystals supported over the diagonal.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry LanglandsTheory
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus
open ClassicalLanglands.CurveBridge (quasiCompact_of_isSeparated)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open SatakeTheory.MainEquivalence (isSupportedIn_iff_mem_zeroCrystals)
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

section IndProjective

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {Y : Over (Spec (CommRingCat.of k))}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1}}

/-- The points of `F` over algebras isomorphic to `k` are its rational points. -/
theorem exists_iso_rationalPoint {b : (setPrestack F).obj}
    (h : Nonempty ((setPrestack F).p.obj b ≅ CommAlgCat.of k k)) :
    ∃ y, Nonempty (b ≅ (⟨CommAlgCat.of k k, y⟩ : (setPrestack F).obj)) := by
  obtain ⟨⟨A, x⟩, ⟨e⟩⟩ := b, h
  let e' : A ≅ CommAlgCat.of k k := e
  refine ⟨F.map e'.hom x, ⟨⟨CategoryOfElements.homMk _ _ e'.hom rfl,
    CategoryOfElements.homMk _ _ e'.inv ?_, ?_, ?_⟩⟩⟩
  · exact (F.map_comp_apply e'.hom e'.inv x).symm.trans (by rw [e'.hom_inv_id, F.map_id_apply])
  · exact CategoryOfElements.ext F _ _ e'.hom_inv_id
  · exact CategoryOfElements.ext F _ _ e'.inv_hom_id

variable (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)

include hp

/-- The points of an ind-projective functor come from points in algebras of finite type. -/
theorem exists_finiteType_map_eq [LocallyOfFiniteType Y.hom] {A : CommAlgCat.{u} k} (x : F.obj A) :
    ∃ (B : CommAlgCat.{u} k) (f : B ⟶ A) (y : F.obj B), Algebra.FiniteType k B ∧ F.map f y = x := by
  obtain ⟨J, _, _, Z, ι, hZ, hq⟩ := hp
  obtain ⟨j, ⟨z⟩, rfl⟩ := hZ.exists_preimage A x
  obtain ⟨q, hq', -⟩ := hq j
  have := hq'.locallyOfFiniteType
  obtain ⟨S, a, rfl⟩ := Scheme.exists_subalgebra_point (X := Z.obj j) z
  exact ⟨CommAlgCat.of k S.1, CommAlgCat.ofHom S.1.val, (ι j).app _ ⟨a⟩,
    S.1.fg_iff_finiteType.1 S.2, (NatTrans.naturality_apply (ι j) _ ⟨a⟩).symm⟩

/-- The points of an ind-projective functor come from points over algebras of finite type. -/
theorem exists_hom_setPrestack [LocallyOfFiniteType Y.hom] (b : (setPrestack F).obj) :
    ∃ a : (setPrestack F).obj, Algebra.FiniteType k ((setPrestack F).p.obj a) ∧
      Nonempty (a ⟶ b) :=
  have ⟨_, f, _, hB, h⟩ := exists_finiteType_map_eq hp b.2
  ⟨⟨_, _⟩, hB, ⟨CategoryOfElements.homMk _ _ f h⟩⟩

/-- The pairs of points of an algebra with the same image in an ind-projective functor are those of
a quotient of its tensor square. -/
theorem hasIsomorphismAlgebras_setPrestack [IsSeparated Y.hom] :
    HasIsomorphismAlgebras (setPrestack F) := by
  rintro ⟨A, x⟩ hA hft
  have hft' : Algebra.FiniteType k (A : Type u) := hft
  let i₁ : A ⟶ CommAlgCat.of k ((A : Type u) ⊗[k] (A : Type u)) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let i₂ : A ⟶ CommAlgCat.of k ((A : Type u) ⊗[k] (A : Type u)) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  obtain ⟨J, hJ⟩ := hp.exists_ideal_map_eq_iff (F.map i₁ x) (F.map i₂ x)
  let π := Ideal.Quotient.mkₐ k J
  have hP : Algebra.FiniteType k ((A : Type u) ⊗[k] (A : Type u)) := .trans hft' inferInstance
  refine ⟨⟨A, x⟩, 𝟙 _, hA, hft, Function.injective_id, fun x hx => ⟨x, hx, dvd_rfl⟩, _ ⧸ J,
    inferInstance, inferInstance, π.comp i₁.hom, π.comp i₂.hom,
    hP.of_surjective π Ideal.Quotient.mk_surjective, fun b φ ψ e => ?_, fun L _ _ r => ?_⟩
  · let r := Algebra.TensorProduct.productMap (φ.1 ≫ e.hom).hom (ψ.1 ≫ e.hom).hom
    have h₁ : i₁ ≫ CommAlgCat.ofHom r = φ.1 ≫ e.hom :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
    have h₂ : i₂ ≫ CommAlgCat.ofHom r = ψ.1 ≫ e.hom :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
    have hφ : F.map (φ.1 ≫ e.hom) x = F.map (ψ.1 ≫ e.hom) x :=
      (F.map_comp_apply φ.1 e.hom x).trans
        ((congrArg (F.map e.hom) (φ.2.trans ψ.2.symm)).trans (F.map_comp_apply ψ.1 e.hom x).symm)
    have hr := (hJ _ (CommAlgCat.ofHom r)).1 (by
      rwa [← F.map_comp_apply, ← F.map_comp_apply, h₁, h₂])
    exact ⟨k, inferInstance, inferInstance, Ideal.Quotient.liftₐ J r hr,
      (congrArg CommAlgCat.Hom.hom h₁).trans (AlgHom.ext fun _ => rfl),
      (congrArg CommAlgCat.Hom.hom h₂).trans (AlgHom.ext fun _ => rfl)⟩
  · have hr := (hJ _ (CommAlgCat.ofHom (r.comp π))).2 fun a ha =>
      (congrArg r (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero r)
    rw [← F.map_comp_apply, ← F.map_comp_apply] at hr
    exact ⟨L, inferInstance, inferInstance, AlgHom.id k L, ⟨CommAlgCat.of k L, _⟩,
      CategoryOfElements.homMk _ _ (i₁ ≫ CommAlgCat.ofHom (r.comp π)) rfl,
      CategoryOfElements.homMk _ _ (i₂ ≫ CommAlgCat.ofHom (r.comp π)) hr.symm, rfl, rfl, rfl⟩

end IndProjective

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- **The crystals on `Gr_{T,X²}` supported over the diagonal** of `X²` are those that vanish off
the points with equal coordinates. -/
theorem isSupportedIn_equalPairs_iff
    {K : (Prestack.QCoh (pairPrestack M X).deRham : SSet.{u + 1}) _⦋0⦌} :
    IsSupportedIn (pairPrestack M X) K (rationalPoints (equalPairs M X)) ↔
      K ∈ zeroCrystals (pairPrestack M X) (avoiding _ (equalLocus M X)) := by
  have hX := smoothSeparatedFiniteType_power X
  have := hX.1
  have := hX.2.1
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have := quasiCompact_of_isSeparated X.hom
  have hp := isIndProjectiveOnAlgebras_torus (M := M) (X := X) (ULift.{u} Bool)
  refine isSupportedIn_iff_mem_zeroCrystals cutOut_equalLocus
    (fun a _ => exists_hom_setPrestack hp a) (hasIsomorphismAlgebras_setPrestack hp) ?_
    fun b hb hk => ?_
  · rintro _ ⟨y, hy, rfl⟩ -
    exact mem_equalLocus_iff.2 hy
  · obtain ⟨y, ⟨i⟩⟩ := exists_iso_rationalPoint hk
    exact ⟨_, ⟨y, mem_equalLocus_iff.1 (mem_equalLocus_of_hom i.hom hb), rfl⟩, ⟨i⟩⟩

end LanglandsStatement

end
