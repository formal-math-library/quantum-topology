import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Grassmannian.Position
import Canon.Lemmas.LanglandsTheory.Tori.PositionUnique
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# A point with a position on a torus, and a change of algebras

For a torus every cocharacter is the position of a rational point, which then has no other
position, so in particular not the opposite one.  Every point of the Grassmannian has an image
along every map of algebras, so there are morphisms over maps that are no isomorphisms.

## Main results

* `LanglandsTheory.Grassmannian.exists_hasPosition_not_neg`: position `l` and not `-l`.
* `LanglandsTheory.Grassmannian.exists_hom_map`: a morphism over any map of algebras.
* `LanglandsTheory.Grassmannian.exists_hasPosition_not_neg_multiplicative`: the multiplicative
  group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open scoped LaurentPolynomial TensorProduct

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Every point of the Grassmannian moves along every map of algebras** by a morphism over
it. -/
theorem exists_hom_map (hH : HopfAlgebra.IsReductive k H) {n : ℕ}
    (A : RootedGrassmannianPoint k H X n)
    {R : CommAlgCat.{u} k} (f : A.point.chain.algebra ⟶ R) :
    ∃ (B : RootedGrassmannianPoint k H X n) (φ : A ⟶ B) (e : B.point.chain.algebra = R),
      φ.hom.chain.map ≫ eqToHom e = f := by
  obtain ⟨B, φ, hφ⟩ := (hasBaseChanges_point hH A).1 f
  have e : B.point.chain.algebra = R :=
    @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ f φ hφ
  have h := @IsHomLift.fac _ _ _ _ _ _ _ _ _ f φ hφ
  exact ⟨B, φ, e, (h.trans (Category.id_comp _)).symm⟩

/-- **For a torus a point has a position and not the opposite one.** -/
theorem exists_hasPosition_not_neg (hH : HopfAlgebra.IsReductive k H) {Λ : Type u}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)
    (hT : Function.Injective P.torus) {l : Λ →+ ℤ} (hl : l ≠ 0)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ A : RootedGrassmannianPoint k H X 0, A.HasPosition P l ∧ ¬ A.HasPosition P (-l) := by
  obtain ⟨A, -, hA⟩ := exists_hasPosition P l hH x
  refine ⟨A, hA, fun h => hl ?_⟩
  have e := position_unique hT hA h
  refine AddMonoidHom.ext fun m => ?_
  have := DFunLike.congr_fun e m
  simp only [AddMonoidHom.neg_apply] at this
  simp only [AddMonoidHom.zero_apply]
  omega

section Multiplicative

open HopfPoint HopfAlgebra ClassicalLanglands.MultiplicativeGroup

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The multiplicative group is reductive. -/
theorem isReductive_multiplicativeGroup (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    HopfAlgebra.IsReductive k (AddMonoidAlgebra k ℤ) := by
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

/-- **On the multiplicative group every non-zero exponent is the position of a point, which has
not the opposite position.** -/
theorem exists_hasPosition_not_neg_multiplicative {l : ℤ →+ ℤ} (hl : l ≠ 0)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ A : RootedGrassmannianPoint k (AddMonoidAlgebra k ℤ) X 0,
      A.HasPosition (borelTorus k) l ∧ ¬ A.HasPosition (borelTorus k) (-l) := by
  have : ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra k ℤ)) := inferInstance
  have : Algebra.FiniteType k (AddMonoidAlgebra k ℤ) := inferInstance
  exact exists_hasPosition_not_neg (isReductive_multiplicativeGroup k) (borelTorus k)
    Function.injective_id hl x

end Multiplicative

end LanglandsTheory.Grassmannian

end
