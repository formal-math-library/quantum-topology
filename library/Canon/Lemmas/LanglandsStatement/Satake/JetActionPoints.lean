/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The action of the jets on closed points

The action is an automorphism of the ambient over the jets followed by the projection, so it is
smooth.  A closed point of the ambient over the jets lies on the slice of a rational jet, where
the action is a translation; every rational jet is the jet of an arc.

## Main results

* `MatrixRealisation.smooth_familyAction`, `MatrixRealisation.smooth_ambientAction`
* `AlgebraicGeometry.ArcGroup.exists_jetPoint_eq`
* `MatrixRealisation.exists_familySlice_eq`, `MatrixRealisation.exists_jetSlice_eq`: closed
  points lie on slices.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.ArcGroup

/-- Every rational jet of a smooth group is the jet of an arc. -/
theorem exists_jetPoint_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {m : ℕ} (φ : JetAlgebra k H m →ₐ[k] k) :
    ∃ h : ArcGroup k H k, jetPoint h m = φ := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨1, JetAlgebra.algHom_ext fun _ n hn => absurd hn n.not_lt_zero⟩
  obtain ⟨ψ, hψ⟩ := ArcCoordinateRing.exists_comp_ofJet hm φ
  let g : H →ₐ[k] PowerSeries k :=
    (PowerSeries.mapAlgHom ψ).comp (ArcCoordinateRing.universalArc k H)
  refine ⟨HopfAlgebra.Points.ofAlgHom k H g, JetAlgebra.algHom_ext fun a n hn => ?_⟩
  rw [jetPoint_coordinate _ hn, ← hψ, AlgHom.comp_apply, ArcCoordinateRing.ofJet_coordinate a hn,
    show (HopfAlgebra.Points.ofAlgHom k H g).val.ofConv a = g a from rfl, AlgHom.comp_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, ArcCoordinateRing.coeff_universalArc]
  rfl

end AlgebraicGeometry.ArcGroup

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The map of a family over a smooth algebra is smooth: it is an automorphism followed by the
projection. -/
theorem smooth_familyAction {J : Type u} [CommRing J] [Algebra k J] [Algebra.Smooth k J]
    (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) J) (hC₀ : ∀ j, ∃ D, C j * D = 1) :
    Smooth (ρ.familyAction N C hC₀).left := by
  choose D hD using id hC₀
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hC : ∀ j, ∃ E, C j * E = 1 := fun j => ⟨D j, hD j⟩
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
    rw [ambientProjection_left_eq_ambientMap]
    have e : ∀ j, C j * (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) J).map (RingHom.id J) = C j :=
      fun j => by rw [RingHom.coe_id, Matrix.map_id, mul_one]
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨D j, by rw [e j, hD j]⟩]
    exact ρ.ambientMap_congr N (RingHom.id_comp _).symm (funext fun j => (e j).symm) _ _
  rw [hfac]
  have := ρ.smooth_projection N J
  infer_instance

/-- The action is smooth. -/
theorem smooth_ambientAction [Algebra.Smooth k H] : Smooth (ρ.ambientAction N).left :=
  haveI := JetAlgebra.smooth k H (2 * N)
  ρ.smooth_familyAction N (fun j => ρ.jetMatrix j N) fun j => ρ.jetMatrix_rightInverse j N

variable [IsAlgClosed k]

/-- A closed point of the ambient over an algebra of finite type is on the slice of a rational
point. -/
theorem exists_familySlice_eq {K : Type u} [CommRing K] [Algebra k K] [Algebra.FiniteType k K]
    {y : (ρ.latticeAmbient N K).left} (hy : IsClosed ({y} : Set (ρ.latticeAmbient N K).left)) :
    ∃ φ : K →ₐ[k] k, (ρ.familySlice N φ).left ((ρ.ambientProjection N K).left y) = y := by
  obtain ⟨d, J, hJ, P, rfl⟩ := ρ.exists_mem_range_standardChart N K y
  have := ρ.isOpenImmersion_standardChart N K hJ
  have hP : P.asIdeal.IsMaximal := by
    have := hy.preimage (ρ.standardChart N K hJ).continuous
    rw [← Set.image_singleton, Set.preimage_image_eq _
      (ρ.standardChart N K hJ).isOpenEmbedding.injective] at this
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).1 this
  have : Algebra.FiniteType k (MvPolynomial (Grassmannian.ProductVariables J) K) :=
    Algebra.FiniteType.trans (S := K) inferInstance inferInstance
  obtain ⟨χ, hχ⟩ : ∃ χ : MvPolynomial (Grassmannian.ProductVariables J) K →ₐ[k] k,
      RingHom.ker χ = P.asIdeal := by
    let := Ideal.Quotient.field P.asIdeal
    have : Algebra.FiniteType k (MvPolynomial (Grassmannian.ProductVariables J) K ⧸ P.asIdeal) :=
      inferInstance
    have : Module.Finite k (MvPolynomial (Grassmannian.ProductVariables J) K ⧸ P.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing _ _
    let e := AlgEquiv.ofBijective (Algebra.ofId k
        (MvPolynomial (Grassmannian.ProductVariables J) K ⧸ P.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k P.asIdeal), by
      ext a
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]⟩
  let φ : K →ₐ[k] k := χ.comp (IsScalarTower.toAlgHom k K _)
  refine ⟨φ, ?_⟩
  let : Algebra K k := φ.toRingHom.toAlgebra
  rw [← Scheme.Hom.comp_apply (ρ.standardChart N K hJ), ρ.standardChart_projection,
    Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (ρ.standardChart N k hJ)]
  change (ρ.standardChart N k hJ ≫
    ρ.ambientMap N (algebraMap K k) (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩)) _ = _
  rw [ρ.standardChart_ambientMap_one, Scheme.Hom.comp_apply]
  refine congrArg (ρ.standardChart N K hJ) ?_
  have hg : ∀ f, χ (MvPolynomial.map (algebraMap k K)
      (MvPolynomial.map (algebraMap K k) f)) = χ f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C, MvPolynomial.map_C,
        show MvPolynomial.C (algebraMap k K (algebraMap K k a)) =
          algebraMap k (MvPolynomial (Grassmannian.ProductVariables J) K) (algebraMap K k a) from
            (IsScalarTower.algebraMap_apply k K _ _).symm, AlgHom.commutes]
      rfl
    | add f g hf hg => simp [hf, hg]
    | mul_X f v hf => simp [hf]
  refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
  show MvPolynomial.map (algebraMap k K) (MvPolynomial.map (algebraMap K k) f) ∈ P.asIdeal ↔
    f ∈ P.asIdeal
  rw [← hχ, RingHom.mem_ker, RingHom.mem_ker, hg]

/-- A closed point of the ambient over the jets is on the slice of a rational jet. -/
theorem exists_jetSlice_eq [Algebra.Smooth k H]
    {y : (ρ.latticeAmbient N (JetAlgebra k H (2 * N))).left}
    (hy : IsClosed ({y} : Set (ρ.latticeAmbient N (JetAlgebra k H (2 * N))).left)) :
    ∃ φ : JetAlgebra k H (2 * N) →ₐ[k] k,
      (ρ.jetSlice N φ).left ((ρ.ambientProjection N (JetAlgebra k H (2 * N))).left y) = y :=
  haveI := JetAlgebra.smooth k H (2 * N)
  ρ.exists_familySlice_eq N hy

end LanglandsStatement.MatrixRealisation

end
