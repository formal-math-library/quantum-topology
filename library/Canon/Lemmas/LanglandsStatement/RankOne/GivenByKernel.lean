import Canon.Lemmas.FurtherTheory.IntegralTransform.KernelValue
import Canon.Lemmas.InfinityCat.Monadicity.RestrictionComonadic
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.LanglandsTheory.RankOne.UnderlyingSheaves
import Canon.Lemmas.LanglandsTheory.RightAdjointUnique
import Canon.Lemmas.LanglandsSpectral.CF.RightAdjointOnFibres
import Canon.Lemmas.LanglandsStatement.TensorWith
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Functors with a given kernel

The functor that an integral transform assigns to a sheaf `P` on `Y × W` is `M ↦ p_*(q^* M ⊗ P)` on
sheaves.  This formula determines the underlying functor up to equivalence.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `DerivedGeometry.Prestack.isTransformBy_of_isIntegralTransform`: the value at `P`.
* `DerivedGeometry.Prestack.surjective_associativeUnderlying`: every sheaf is a kernel.
* `DerivedGeometry.Prestack.IsTransformBy.areNaturallyEquivalent`: uniqueness.
* `DerivedGeometry.Prestack.isImageOf_of_areNaturallyEquivalent`: images of sheaves depend on the
  underlying functor only.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

/-- Values of a right adjoint of `π` are values of a right adjoint of a map isomorphic to `π`. -/
theorem IsRightAdjointOn.of_isIso {X C D C' D' : SSet.{u}} {π : C ⟶ D} {π' : C' ⟶ D'} {T : X ⟶ D}
    {R : X ⟶ C} (h : IsRightAdjointOn π T R) (a : C ⟶ C') (b : D ⟶ D') [IsIso a] [IsIso b]
    (hab : π ≫ b = a ≫ π') : IsRightAdjointOn π' (T ≫ b) (R ≫ a) := by
  refine LanglandsSpectral.isRightAdjointOn_of_fullInclusions (a := inv a) (b := inv b) (π := π) ?_
    (isFullInclusion_of_isIso (asIso a).symm) (isFullInclusion_of_isIso (asIso b).symm) ?_
  · rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, hab]
  · simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h

open DerivedGeometry in
/-- The tensor product of two variables gives the tensor products with a sheaf. -/
theorem isTensorWith_of_isTensorProduct {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    {T : (Prestack.QCoh Z : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : (⟨_, _, hZ⟩ : SymmetricMonoidalInfinityCategory.{u + 1}).IsTensorProduct T)
    {A : SSet.{u + 1}} (Q : A ⟶ (Prestack.QCoh Z : SSet.{u + 1}))
    (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    IsTensorWith x Q (Q ≫ lift (𝟙 _) (SSet.const x) ≫ T) := by
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  obtain ⟨W, hW⟩ := hZ.exists_family_of_members (G := G) hG ![Q, SSet.const x]
  refine ⟨W, F, G 0, G 1, hF, hG 0, hG 1, hW 0, hW 1, (hFG.comp_left W).trans ?_⟩
  rw [comp_lift_assoc, comp_lift_assoc, Category.comp_id, comp_const]
  exact ((hW 0).prod_lift (hW 1)).comp_right T

end LanglandsStatement

namespace DerivedGeometry.Prestack

/-- A product with one variable fixed, transported along an isomorphism. -/
theorem comp_lift_const_conj {X Y Y' A B : SSet.{u}} (s : X ⟶ Y) {π : Y ⟶ A} {π' : Y' ⟶ B}
    (a : A ⟶ B) (b : Y ⟶ Y') [IsIso a] (h : π ≫ a = b ≫ π') (x : A _⦋0⦌) (T : B ⊗ B ⟶ B) :
    ((s ≫ π) ≫ lift (𝟙 _) (SSet.const x) ≫ (a ⊗ₘ a) ≫ T ≫ inv a) ≫ a =
      ((s ≫ b) ≫ π') ≫ lift (𝟙 _) (SSet.const (a.app _ x)) ≫ T := by
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, lift_map_assoc, Category.id_comp,
    comp_lift_assoc, comp_const, const_comp, h]

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W : Prestack k}

/-- Every sheaf underlies an object of the monoidal infinity-category of sheaves. -/
theorem surjective_associativeUnderlying (Y : Prestack k) :
    Function.Surjective ((associativeUnderlying (qcohProj Y)).app (op ⦋0⦌)) := fun P => by
  have := isIso_associativeUnderlying (qcohProj Y)
  exact ⟨(inv (associativeUnderlying (qcohProj Y))).app _ P, by
    rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id, NatTrans.id_app, id_apply]⟩

/-- **The value at `P` of an integral transform** is `M ↦ p_*(q^* M ⊗ P)` on sheaves. -/
theorem isTransformBy_of_isIntegralTransform
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcohProj (prod Y W))) : SSet.{u + 1}) ⟶
      cocontinuousLinearFunctors.{u} (associativeMonoidal (pointMonoidal k)) _ _}
    (hΦ : IsIntegralTransform.{u} (associativeMonoidal (pointMonoidal k))
      (associativeMonoidal (qcohProj Y)) (monoidalPullback (toPoint Y))
      (monoidalPullback (toPoint W)) (monoidalPullback (prod.fst Y W))
      (monoidalPullback (prod.snd Y W)) (monoidalPullback_proj (prod.snd Y W)) Φ)
    (K : (deltaUnderlying 1 (associativeMonoidal (qcohProj (prod Y W))) : SSet.{u + 1}) _⦋0⦌) :
    IsTransformBy ((associativeUnderlying _).app _ K)
      ((homVertexEquiv _ _).symm (Φ.app _ K).1) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hZ := isSymmetricMonoidal_qcohProj hq (prod Y W)
  have := hZ
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq W
  have := isSymmetricMonoidal_qcohProj hq (point k)
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct ⟨_, _, hZ⟩
  have := isIso_associativeUnderlying (qcohProj W)
  have := isIso_associativeUnderlying (qcohProj (prod Y W))
  let aE := associativeUnderlying (qcohProj (prod Y W))
  obtain ⟨hF, hc⟩ := (vertex_mem_fullSubcomplex_iff _).1 (Φ.app _ K).2.2
  have hp := InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj (point k))
  obtain ⟨SY, hSY, -⟩ := exists_isEquivalence_tensoredUnderlying_source hp
    (InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj Y)) hΦ.1.1
  obtain ⟨SW, hSW, -⟩ := exists_isEquivalence_tensoredUnderlying_source hp
    (InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj W)) hΦ.2.1.1
  obtain ⟨t, ht, hR⟩ := FurtherTheory.IntegralTransform.exists_isRightAdjointOn_kernel hΦ
    hT₀.isMonoidalProduct hSY hSW K hF
  -- pullback of sheaves, from the associative and from the commutative structure
  have hpb : ∀ {A B : Prestack k} (f : A ⟶ B),
      InfinityCat.fibreMap (monoidalPullback f) (monoidalPullback_proj f)
          (NDelta.corolla.{u + 1} 1) ≫ associativeUnderlying (qcohProj A) =
        associativeUnderlying (qcohProj B) ≫ underlyingPullback f := fun {A B} f => by
    refine (cancel_mono (QCoh A).ι).1 ?_
    simp only [associativeUnderlying, underlyingPullback, InfinityCat.fibreMap, Category.assoc,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    rw [monoidalPullback_fst]
  have hs : ∀ {A : Prestack k} {S : (tensoredUnderlying (associativeMonoidal (pointMonoidal k))
        (tensoredQCohAlgebra A) : SSet.{u + 1}) ⟶ deltaUnderlying 1 (associativeMonoidal
          (qcohProj A))}, S ≫ (deltaUnderlying 1 (associativeMonoidal (qcohProj A))).ι =
        (tensoredUnderlying _ _).ι ≫ leftModuleOfFunctor.source _ _ →
      (S ≫ associativeUnderlying (qcohProj A)) ≫ (QCoh A).ι =
        Subcomplex.ι _ ≫ tensoredQCoh.sheaf A := fun {A S} h => by
    rw [Category.assoc, associativeUnderlying, Subcomplex.lift_ι, reassoc_of% h]
    rfl
  refine ⟨hF, SY ≫ associativeUnderlying (qcohProj Y), SW ≫ associativeUnderlying (qcohProj W),
    t ≫ aE, hs hSY, hs hSW, hc, ?_, hR.of_isIso (associativeUnderlying (qcohProj W)) aE (hpb _)⟩
  refine (LanglandsStatement.isTensorWith_of_isTensorProduct hZ hT₀ _ _).congr hZ
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _) ?_
  exact comp_lift_const_conj _ aE _ (hpb (prod.fst Y W)) K T₀ ▸ ht.comp_right aE

variable {F F' : tensoredQCoh Y ⟶ tensoredQCoh W}
  (hF : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
    (tensoredQCohAlgebra W) F)
  (hF' : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
    (tensoredQCohAlgebra W) F')

/-- **Functors with the same kernel have the same underlying functor** up to equivalence. -/
theorem IsTransformBy.areNaturallyEquivalent {P : (QCoh (prod Y W) : SSet.{u + 1}) _⦋0⦌}
    (h : IsTransformBy P F) (h' : IsTransformBy P F') :
    AreNaturallyEquivalent hF.underlying hF'.underlying := by
  have := quasicategory_dgAlgebra k
  have hZ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (prod Y W)
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (QCoh (prod Y W) : SSet.{u + 1}) := quasicategory_fibre (qcohProj _) _
  obtain ⟨S, hS, hSe⟩ := LanglandsTheory.RankOne.exists_isEquivalence_underlying_tensoredQCoh W
  have := hSe.1
  have := hSe.2.1
  obtain ⟨_, s, d, T, hs, hd, -, hT, hR⟩ := h
  obtain ⟨_, s', d', T', hs', hd', -, hT', hR'⟩ := h'
  obtain rfl : s = s' := (cancel_mono _).1 (hs.trans hs'.symm)
  obtain rfl : d = d' := (cancel_mono _).1 (hd.trans hd'.symm)
  obtain rfl : S = d := (cancel_mono _).1 (hS.trans hd.symm)
  exact hSe.cancel_right (LanglandsTheory.areNaturallyEquivalent_of_isRightAdjointOn
    (hT.unique hZ hT' (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)) hR hR')

/-- Linear functors with equivalent underlying functors have the same images of sheaves. -/
theorem isImageOf_of_areNaturallyEquivalent
    (h : AreNaturallyEquivalent hF.underlying hF'.underlying)
    {s : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {d : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hs : IsImageOf F s d) :
    IsImageOf F' s d := by
  obtain ⟨S, hS, hSe⟩ := LanglandsTheory.RankOne.exists_isEquivalence_underlying_tensoredQCoh W
  have := hSe.2.1
  obtain ⟨-, b, s', d', hb, hd, i, ⟨j⟩⟩ := hs
  have hSv : ∀ x, (S.app (op ⦋0⦌) x).1 = (tensoredQCoh.sheaf W).app _ x.1 := fun x =>
    congrArg (fun f : _ ⟶ (QCohTensor W : SSet.{u + 1}) => f.app (op ⦋0⦌) x) hS
  obtain ⟨e, he⟩ := (h.comp_right S).exists_edge b
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  have hd' : S.app _ (hF.underlying.app _ b) = d' := Subtype.ext ((hSv _).trans hd)
  refine ⟨hF', b, s', S.app _ (hF'.underlying.app _ b), hb,
    (hSv (hF'.underlying.app _ b)).symm, i, ⟨?_⟩⟩
  exact (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm ≪≫
    eqToIso (congrArg hoObj hd') ≪≫ j

end DerivedGeometry.Prestack

end
