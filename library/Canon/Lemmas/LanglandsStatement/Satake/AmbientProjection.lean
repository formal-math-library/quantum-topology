/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.ArcDomain
import Canon.Lemmas.LanglandsStatement.Satake.AmbientActionCharts
import Canon.Lemmas.LanglandsStatement.Satake.JetSpaceSmooth
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The projection of the lattice ambient varieties

On standard charts the projection from the ambient over an algebra is the base change of
polynomials.  So for a smooth algebra it is smooth, and for a domain its fibre over a rational
point is irreducible; the jets of a connected smooth group form a domain.

## Main results

* `MatrixRealisation.standardChart_ambientMap_one`, `MatrixRealisation.standardChart_projection`.
* `MatrixRealisation.smooth_projection`, `MatrixRealisation.isPreirreducible_preimage_projection`.
* `MatrixRealisation.smooth_ambientProjection`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology

/-- Polynomials over a smooth algebra are smooth over polynomials. -/
theorem RingHom.smooth_map_algebraMap {σ : Type*} (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] :
    (MvPolynomial.map (σ := σ) (algebraMap R S)).Smooth := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
  refine RingHom.smooth_algebraMap.2 ?_
  exact Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv R (MvPolynomial σ R) S (MvPolynomial σ S))

namespace AlgebraicGeometry.JetAlgebra

/-- The jets of any order of a smooth domain over an algebraically closed field form a domain. -/
theorem isDomain_of_smooth (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [IsDomain H]
    [Algebra k H] [Algebra.Smooth k H] (m : ℕ) : IsDomain (JetAlgebra k H m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hb : Function.Bijective (algebraMap k (JetAlgebra k H 0)) := by
      have h : Ideal.span (jetRelations k H 0) = ⊥ :=
        Ideal.span_eq_bot.2 fun p ⟨n, hn, _⟩ => absurd hn n.not_lt_zero
      exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).2 h).comp
        (MvPolynomial.C_injective _ _ |> fun h' => ⟨h', MvPolynomial.C_surjective _⟩)
    exact (RingEquiv.ofBijective _ hb).symm.toMulEquiv.isDomain k
  · exact isDomain hm

end AlgebraicGeometry.JetAlgebra

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : Type u) [CommRing K] [Algebra k K]

/-- On standard charts the map of the unit matrices is the base change of polynomials. -/
theorem standardChart_ambientMap_one (K₀ K' : Type u) [CommRing K₀] [CommRing K'] [Algebra K₀ K']
    {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j)) :
    ρ.standardChart N K' hJ ≫
        ρ.ambientMap N (algebraMap K₀ K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap K₀ K'))) ≫
        ρ.standardChart N K₀ hJ := by
  let := (MvPolynomial.map (σ := Grassmannian.ProductVariables J) (algebraMap K₀ K')).toAlgebra
  rw [standardChart, standardChart,
    ρ.ambientPoint_ambientMap N (algebraMap K₀ K') _ _
      (IsScalarTower.algebraMap_eq K₀ K' (MvPolynomial (Grassmannian.ProductVariables J) K')).symm
      _ J J _ fun j => by
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
        exact ρ.isUnit_det_productNormal N K' hJ j]
  rw [show Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap K₀ K'))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.mapAlgHom (σ := Grassmannian.ProductVariables J)
        (Algebra.ofId K₀ K')).toRingHom) from rfl,
    ρ.map_ambientPoint (K := K₀) N _ _ _ _ fun j => ρ.isUnit_det_map_productNormal N K₀ hJ _ j]
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  congr 1
  funext j
  exact (Grassmannian.map_productNormal J hJ _ (Grassmannian.productNormal_submatrix hJ j)
    fun p => by rw [Grassmannian.productNormal_apply J j p.1 p.2.2]; simp).symm

/-- On a standard chart the projection is the base change of polynomials. -/
theorem standardChart_projection {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) :
    ρ.standardChart N K hJ ≫ (ρ.ambientProjection N K).left =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k K))) ≫
        ρ.standardChart N k hJ :=
  ρ.standardChart_ambientMap_one N k K hJ

attribute [local instance] AlgebraicGeometry.isZariskiLocalAtSource_smooth in
/-- The projection from the ambient over a smooth algebra is smooth. -/
theorem smooth_projection [Algebra.Smooth k K] :
    Smooth (ρ.ambientProjection N K).left := by
  let ι := Σ (d : ρ.AmbientDim N), {J : ∀ j, Fin (d j) → ρ.Slots j N //
    ∀ j, Function.Injective (J j)}
  let U : ι → (ρ.latticeAmbient N K).left.Opens := fun i =>
    haveI := ρ.isOpenImmersion_standardChart N K i.2.2
    (ρ.standardChart N K i.2.2).opensRange
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{u}) U
    (top_le_iff.1 fun x _ => ?_)).2 fun i => ?_
  · obtain ⟨d, J, hJ, hx⟩ := ρ.exists_mem_range_standardChart N K x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨d, J, hJ⟩, hx⟩
  · have := ρ.isOpenImmersion_standardChart N K i.2.2
    have := ρ.isOpenImmersion_standardChart N k i.2.2
    change Smooth ((U i).ι ≫ (ρ.ambientProjection N K).left)
    rw [← (ρ.standardChart N K i.2.2).isoOpensRange_inv_comp, Category.assoc,
      standardChart_projection]
    have : Smooth (Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (σ := Grassmannian.ProductVariables i.2.1) (algebraMap k K)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
      exact RingHom.smooth_map_algebraMap k K
    infer_instance

/-- The fibre of the projection over a closed point is irreducible if the algebra is a domain. -/
theorem isPreirreducible_preimage_projection [IsAlgClosed k] [IsDomain K]
    {x : (ρ.latticeAmbient N k).left} (hx : IsClosed ({x} : Set (ρ.latticeAmbient N k).left)) :
    IsPreirreducible ((ρ.ambientProjection N K).left ⁻¹' {x}) := by
  obtain ⟨d, J, hJ, q, rfl⟩ := ρ.exists_mem_range_standardChart N k x
  have := ρ.isOpenImmersion_standardChart N k hJ
  have := ρ.isOpenImmersion_standardChart N K hJ
  have hq : q.asIdeal.IsMaximal := by
    have := hx.preimage (ρ.standardChart N k hJ).continuous
    rw [← Set.image_singleton, Set.preimage_image_eq _
      (ρ.standardChart N k hJ).isOpenEmbedding.injective] at this
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 this
  obtain ⟨c, hc⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hq
  let ev : MvPolynomial (Grassmannian.ProductVariables J) K →+* K :=
    MvPolynomial.eval fun v => algebraMap k K (c v)
  have hev : Function.Surjective ev := fun a => ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩
  let g : MvPolynomial (Grassmannian.ProductVariables J) k →+*
      MvPolynomial (Grassmannian.ProductVariables J) K := MvPolynomial.map (algebraMap k K)
  have hq' : ∀ f, f ∈ q.asIdeal ↔ MvPolynomial.eval c f = 0 := fun f => by
    rw [hc, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  have hfib : (ρ.ambientProjection N K).left ⁻¹' {ρ.standardChart N k hJ q} =
      ρ.standardChart N K hJ '' Set.range (PrimeSpectrum.comap ev) := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ : y ∈ Set.range (ρ.standardChart N K hJ) := by
        refine (ρ.projection_mem_range_standardChart N k hJ y).1 ⟨q, ?_⟩
        rw [← ambientProjection_left_eq_ambientMap]
        exact hy.symm
      have hzq : PrimeSpectrum.comap g z = q := by
        refine (ρ.standardChart N k hJ).isOpenEmbedding.injective ?_
        refine Eq.trans ?_ hy
        exact congrArg (fun φ : _ ⟶ (ρ.latticeAmbient N k).left => φ z)
          (ρ.standardChart_projection N K hJ).symm
      refine ⟨z, ?_, rfl⟩
      refine (range_comap_of_surjective _ ev hev).ge ?_
      show RingHom.ker ev ≤ z.asIdeal
      have hX : ∀ f, f - MvPolynomial.C (ev f) ∈ z.asIdeal := fun f => by
        induction f using MvPolynomial.induction_on with
        | C a => simp [ev]
        | add f f' hf hf' =>
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem hf hf'
        | mul_X f v hf =>
          have hv : MvPolynomial.X v - MvPolynomial.C (algebraMap k K (c v)) ∈ z.asIdeal := by
            have : (MvPolynomial.X v - MvPolynomial.C (c v) :
                MvPolynomial (Grassmannian.ProductVariables J) k) ∈ q.asIdeal :=
              (hq' _).2 (by simp)
            rw [← hzq] at this
            have h' : g (MvPolynomial.X v - MvPolynomial.C (c v)) ∈ z.asIdeal := this
            simpa [g] using h'
          rw [show f * MvPolynomial.X v - MvPolynomial.C (ev (f * MvPolynomial.X v)) =
              (f - MvPolynomial.C (ev f)) * MvPolynomial.X v + MvPolynomial.C (ev f) *
                (MvPolynomial.X v - MvPolynomial.C (algebraMap k K (c v))) by simp [ev]; ring]
          exact add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ hv)
      intro f hf
      simpa [RingHom.mem_ker.1 hf] using hX f
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine (congrArg (fun φ : _ ⟶ (ρ.latticeAmbient N k).left => φ (PrimeSpectrum.comap ev p))
        (ρ.standardChart_projection N K hJ)).trans ?_
      refine congrArg (ρ.standardChart N k hJ) ?_
      show PrimeSpectrum.comap g (PrimeSpectrum.comap ev p) = q
      refine PrimeSpectrum.ext (hq.eq_of_le
        (PrimeSpectrum.comap g (PrimeSpectrum.comap ev p)).2.ne_top fun f hf => ?_).symm
      show ev (g f) ∈ p.asIdeal
      have he : ev (g f) = algebraMap k K (MvPolynomial.eval c f) := by
        simp only [ev, g, MvPolynomial.eval_map]
        exact MvPolynomial.eval₂_comp (algebraMap k K) c f |>.symm
      rw [he, (hq' f).1 hf, map_zero]
      exact zero_mem _
  rw [hfib]
  refine IsPreirreducible.image ?_ _ (ρ.standardChart N K hJ).continuous.continuousOn
  have h := (PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum K)).image _
    (PrimeSpectrum.continuous_comap ev).continuousOn
  rwa [Set.image_univ] at h

/-- The projection from the ambient over the jets is smooth. -/
theorem smooth_ambientProjection [Algebra.Smooth k H] :
    Smooth (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left :=
  haveI := JetAlgebra.smooth k H (2 * N)
  ρ.smooth_projection N _

end LanglandsStatement.MatrixRealisation

end
