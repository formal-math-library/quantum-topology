import Canon.Lemmas.LanglandsSatake.SmoothOfDimension
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.RingTheory.AffineDimension.Basic

/-!
# The relative dimension of the action and of the projection

The ambient over a smooth domain is the product of the ambient with its spectrum, so the projection
is smooth of the dimension of the domain; the map of a family is an automorphism followed by the
projection, so has the same relative dimension.

## Main results

* `LanglandsSatake.exists_smoothOfRelativeDimension_ambientAction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

/-- Polynomials over an algebra smooth of a relative dimension have that relative dimension over
polynomials. -/
theorem locally_isStandardSmoothOfRelativeDimension_map {σ : Type u} (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] {d : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap R S)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (MvPolynomial.map (σ := σ) (algebraMap R S)) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
  exact (RingHom.locally_isStableUnderBaseChange
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange d))
    R S (MvPolynomial σ R) (MvPolynomial σ S) h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The projection from the ambient over an algebra has the relative dimension of the algebra. -/
theorem smoothOfRelativeDimension_projection (K : Type u) [CommRing K] [Algebra k K] {d : ℕ}
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    SmoothOfRelativeDimension d (ρ.ambientProjection N K).left := by
  let ι := Σ (e : ρ.AmbientDim N), {J : ∀ j, Fin (e j) → ρ.Slots j N //
    ∀ j, Function.Injective (J j)}
  let U : ι → (ρ.latticeAmbient N K).left.Opens := fun i =>
    haveI := ρ.isOpenImmersion_standardChart N K i.2.2
    (ρ.standardChart N K i.2.2).opensRange
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} d) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} d)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)) inferInstance
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} d) U (top_le_iff.1 fun x _ => ?_)).2 fun i => ?_
  · obtain ⟨e, J, hJ, hx⟩ := ρ.exists_mem_range_standardChart N K x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨e, J, hJ⟩, hx⟩
  · have := ρ.isOpenImmersion_standardChart N K i.2.2
    have := ρ.isOpenImmersion_standardChart N k i.2.2
    change SmoothOfRelativeDimension d ((U i).ι ≫ (ρ.ambientProjection N K).left)
    rw [← (ρ.standardChart N K i.2.2).isoOpensRange_inv_comp, Category.assoc,
      MatrixRealisation.standardChart_projection]
    have : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (σ := Grassmannian.ProductVariables i.2.1) (algebraMap k K)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} d)] at h ⊢
      exact locally_isStandardSmoothOfRelativeDimension_map k K h
    have h₁ : SmoothOfRelativeDimension (d + 0) (Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (σ := Grassmannian.ProductVariables i.2.1) (algebraMap k K))) ≫
          ρ.standardChart N k i.2.2) := inferInstance
    have h₂ : SmoothOfRelativeDimension (0 + (d + 0))
        ((ρ.standardChart N K i.2.2).isoOpensRange.inv ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.map (σ := Grassmannian.ProductVariables i.2.1) (algebraMap k K))) ≫
            ρ.standardChart N k i.2.2) := inferInstance
    rwa [zero_add, add_zero] at h₂

/-- The map of a family over an algebra has the relative dimension of the algebra. -/
theorem smoothOfRelativeDimension_familyAction {J : Type u} [CommRing J] [Algebra k J] {d : ℕ}
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k J))))
    (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) J) (hC : ∀ j, ∃ D, C j * D = 1) :
    SmoothOfRelativeDimension d (ρ.familyAction N C hC).left := by
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨C j, hD' j⟩
  let θ := ρ.ambientMap N (RingHom.id J) C hC
  let θ' := ρ.ambientMap N (RingHom.id J) D hDi
  have hθ : ∀ (A B : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) J) (hA : ∀ j, ∃ E, A j * E = 1)
      (hB : ∀ j, ∃ E, B j * E = 1), (∀ j, A j * B j = 1) →
      ρ.ambientMap N (RingHom.id J) A hA ≫ ρ.ambientMap N (RingHom.id J) B hB = 𝟙 _ := by
    intro A B hA hB h
    have e : ∀ j, A j * (B j).map (RingHom.id J) = 1 := fun j => by
      rw [RingHom.coe_id, Matrix.map_id, h j]
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩]
    exact (ρ.ambientMap_congr N rfl (funext e) _ fun j => ⟨1, mul_one 1⟩).trans
      (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)
  have : IsIso θ := ⟨θ', hθ C D hC hDi hD, hθ D C hDi hC hD'⟩
  have hfac : (ρ.familyAction N C hC).left = θ ≫ (ρ.ambientProjection N J).left := by
    change ρ.ambientMap N (algebraMap k J) C hC = _
    rw [MatrixRealisation.ambientProjection_left_eq_ambientMap]
    have e : ∀ j, C j * (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) J).map (RingHom.id J) = C j :=
      fun j => by rw [RingHom.coe_id, Matrix.map_id, mul_one]
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨D j, by rw [e j, hD j]⟩]
    exact ρ.ambientMap_congr N (RingHom.id_comp _).symm (funext fun j => (e j).symm) _ _
  rw [hfac]
  have := smoothOfRelativeDimension_projection ρ N J h
  have h₂ : SmoothOfRelativeDimension (0 + d) (θ ≫ (ρ.ambientProjection N J).left) := inferInstance
  rwa [zero_add] at h₂

omit ρ N in
/-- The spectrum of the jets of a smooth group with domain of functions is smooth of one relative
dimension. -/
theorem exists_smoothOfRelativeDimension_jets [IsAlgClosed k] [IsDomain H] [Algebra.Smooth k H]
    (n : ℕ) : ∃ d : ℕ, SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H n)))) := by
  let J := JetAlgebra k H n
  have := JetAlgebra.isDomain_of_smooth k H n
  have := JetAlgebra.smooth k H n
  obtain ⟨d, -, hd⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := J)
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k J))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
    exact RingHom.smooth_algebraMap.2 inferInstance
  have : IrreducibleSpace (Spec (CommRingCat.of J)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum J))
  exact ⟨d, smoothOfRelativeDimension_of_dimension (m := d)
    (Spec.map (CommRingCat.ofHom (algebraMap k J)))
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim J).trans hd)⟩

/-- The action and the projection of the jets of a smooth group with domain of functions are smooth
of one relative dimension. -/
theorem exists_smoothOfRelativeDimension_ambientAction [IsAlgClosed k] [IsDomain H]
    [Algebra.Smooth k H] :
    ∃ d : ℕ, SmoothOfRelativeDimension d (ρ.ambientAction N).left ∧
      SmoothOfRelativeDimension d (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left := by
  obtain ⟨d, h⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * N)
  exact ⟨d, smoothOfRelativeDimension_familyAction ρ N h (fun j => ρ.jetMatrix j N)
      fun j => ρ.jetMatrix_rightInverse j N,
    smoothOfRelativeDimension_projection ρ N _ h⟩

end LanglandsSatake

end
