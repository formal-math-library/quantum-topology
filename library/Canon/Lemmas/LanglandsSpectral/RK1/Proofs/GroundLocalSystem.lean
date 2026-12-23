import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ShiftDeformationTransports
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Points over the ground field

The multiplicative group is reductive and connected, the ground field carries the trivial bundle
with trivial connection, and every point of a prestack over the ground field is the value of a
section, the ground field being initial among animated algebras.

## Main results

* `LanglandsSpectral.isReductive_multiplicative`, `LanglandsSpectral.exists_section_app_eq`,
  `LanglandsSpectral.exists_fieldBundle_ground`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
open scoped TensorProduct LaurentPolynomial

noncomputable section

namespace LanglandsSpectral

section Multiplicative

open HopfPoint HopfAlgebra

variable (k : Type u) [Field k]

/-- The multiplicative group is reductive. -/
theorem isReductive_multiplicative : HopfAlgebra.IsReductive k (AddMonoidAlgebra k ℤ) := by
  refine ⟨gm_smooth k, ⟨⟨isHopfIdeal_ker_counit _ _, smooth_quotient_ker_counit _ _,
    connectedSpace_quotient_ker_counit _ _, fun R _ _ g h hh => ?_⟩, fun h hh => ?_⟩,
    fun J hJ => ?_⟩
  · rw [(forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
    exact (forall_mem_ker_counit_iff 1).2 rfl
  · rw [eq_counitAlgHom_of_forall_mem_ker hh]
    intro b
    refine ⟨1, ?_⟩
    rw [pow_one]
    change HopfPoint.translate _ b - b = 0
    rw [translate_counit]
    exact sub_self b
  · have := hJ.1.smooth
    have : Algebra.FiniteType (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] k[T;T⁻¹]) :=
      Algebra.FiniteType.baseChange _
    exact ker_counit_le_of_forall_eq_counit hJ.1.isHopfIdeal fun h hh =>
      gm_eq_counit_of_forall_exists_pow h (hJ.2 h hh)

/-- The multiplicative group is connected. -/
theorem connectedSpace_multiplicative :
    ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra k ℤ)) :=
  inferInstance

end Multiplicative

/-- The constant algebra of the ground ring is strongly initial. -/
theorem isStronglyInitial_constantVertex_ground {k : Type u} [CommRing k] :
    IsStronglyInitial (constantVertex (CommAlgCat.of k k)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex (constantVertex (CommAlgCat.of k k)) rfl
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 hj
  let I' := I.ofEq (hom' := j) rfl
  exact (isStronglyInitial_ofAlgebraFunctor_ground (k := k)).of_invStruct (e := I'.inv)
    { inv := j, homInvId := I'.invHomId, invHomId := I'.homInvId }

/-- **A point over the ground ring is the value of a section.** -/
theorem exists_section_app_eq {k : Type u} [Field k] (Y : Prestack k) (x : Y.points _⦋0⦌)
    (hx : Y.proj.app _ x = constantVertex (CommAlgCat.of k k)) :
    ∃ s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Y.obj, groundValue s = x := by
  have key : ∀ {b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}, IsStronglyInitial b →
      Y.proj.app _ x = b → ∃ f : (animatedAlgebras k : SSet.{u + 1}) ⟶ Y.points,
        f ≫ Y.proj = 𝟙 _ ∧ f.app _ b = x := fun {b} hb hxb =>
    SSet.leftFibrations.exists_map_of_isStronglyInitial (q := Y.proj) Y.property
      (𝟙 _) hb x (hxb.trans (by simp))
  obtain ⟨f, hf, hfx⟩ := key isStronglyInitial_constantVertex_ground hx
  exact ⟨Over.homMk f hf, hfx⟩

/-- **A bundle with connection over the ground field exists**: the trivial one. -/
theorem exists_fieldBundle_ground {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] :
    ∃ A₀ : (LanglandsStatement.fieldBundles X H).FullSubcategory,
      A₀.1.toBunPoint.algebra = CommAlgCat.of k k := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have : Flat G.hom := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    ((RingHom.flat_algebraMap_iff (R := k) (S := H)).mpr inferInstance)
  have : LocallyOfFinitePresentation G.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let S := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let P₀ : SchemeTorsor G S := SchemeTorsor.trivial G S
  let m : SchemeTorsor.MapOver (snd X S) (P₀.pullback (snd X S)) P₀ := .ofPullback _ _
  have w : ∀ p : Scheme.diagonalNeighbourhood.firstOver X ⟶ X,
      snd (Scheme.diagonalNeighbourhood.firstOver X) S ≫ 𝟙 S = (p ▷ S) ≫ snd X S := fun p => by
    rw [Category.comp_id, whiskerRight_snd]
  refine ⟨⟨{
    toBunPoint := ⟨CommAlgCat.of k k, P₀.pullback (snd X S)⟩
    connection :=
      { iso := (m.exists_commutes _ (w _) (w _) (Iso.refl _)).choose
        iso_diag := (m.exists_commutes _ (w _) (w _) (Iso.refl _)).choose_spec.isIdOnSection
          (d := 𝟙 S) (by rw [Category.comp_id, whiskerRight_snd]) (Category.comp_id _)
          (Category.comp_id _) _ _ ?_ } }, Field.toIsField k⟩, rfl⟩
  exact Category.comp_id _

end LanglandsSpectral

end
