/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperators
import Canon.Lemmas.KTheory.Banach.EuclideanPeriodicity
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Suspensions in odd degree of finite-dimensional algebras and of compact operators

In a finite-dimensional algebra with a unit adjoined spectra are finite, so the suspensions in
odd degree have zero equivariant `K_0`.  Functions vanishing at infinity with values in the
compact operators are uniformly approximated by their compressions to finite-dimensional
invariant subspaces, so by continuity the same holds for a projective action on the compact
operators, with no assumption on the Hilbert space.

## Main results

* `KTheory.AlgAction.k0_zeroAtInfty_euclidean_odd_eq_zero_of_finiteDimensional`: the
  finite-dimensional case.
* `KTheory.IsCompactOperatorModel.isLimitCone_zeroAtInfty`: functions with values in the corners.
* `KTheory.IsCompactOperatorModel.k0_zeroAtInfty_euclidean_odd_eq_zero`: the compact operators.
-/

open Filter InnerProductSpace
open scoped ZeroAtInfty Topology

namespace KTheory

section Finite

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [FiniteDimensional ℂ A]

/-- A matrix over a finite-dimensional algebra with a unit adjoined has finite spectrum. -/
theorem finite_spectrum_matrix_unitization {n : ℕ}
    (g : Matrix (Fin n) (Fin n) (Unitization ℂ A)) : (spectrum ℂ g).Finite := by
  have : Module.Finite ℂ (Unitization ℂ A) :=
    Module.Finite.of_surjective ((Algebra.linearMap ℂ (Unitization ℂ A)).coprod
        (Unitization.inrNonUnitalAlgHom ℂ A : A →ₗ[ℂ] Unitization ℂ A))
      fun x => ⟨(x.fst, x.snd), by ext <;> simp [Unitization.algebraMap_eq_inl]⟩
  exact (Module.End.finite_spectrum
    (Algebra.lmul ℂ (Matrix (Fin n) (Fin n) (Unitization ℂ A)) g)).subset fun z hz hu => hz <| by
      obtain ⟨u, hu⟩ := hu
      have hbij : Function.Bijective fun M => (algebraMap ℂ _ z - g) * M := by
        have h : (fun M => (algebraMap ℂ _ z - g) * M) = (u : Module.End ℂ _) := by
          rw [hu]
          funext M
          simp [sub_mul, Algebra.algebraMap_eq_smul_one]
        rw [h]
        exact (Module.End.isUnit_iff _).1 u.isUnit
      obtain ⟨b, hb⟩ := hbij.2 1
      refine ⟨⟨algebraMap ℂ _ z - g, b, hb, hbij.1 ?_⟩, rfl⟩
      simp only [← mul_assoc, hb, one_mul, mul_one]

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [CompleteSpace A] (α : AlgAction G A)

/-- The suspension of a finite-dimensional algebra has zero `K_0`. -/
theorem k0_zeroAtInfty_real_eq_zero_of_finiteDimensional (x : (α.zeroAtInfty ℝ).k0) : x = 0 :=
  α.k0_zeroAtInfty_real_eq_zero
    (fun _ g _ _ => (finite_spectrum_matrix_unitization g).countable) x

/-- The suspensions in odd degree of a finite-dimensional algebra have zero `K_0`. -/
theorem k0_zeroAtInfty_euclidean_odd_eq_zero_of_finiteDimensional [IsTopologicalGroup G] (k : ℕ)
    (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin (2 * k + 1)))).k0) : x = 0 :=
  α.k0_zeroAtInfty_euclidean_odd_eq_zero_of_real
    α.k0_zeroAtInfty_real_eq_zero_of_finiteDimensional k x

end AlgAction

end Finite

/-- The inclusion of a subalgebra in a larger one preserves the norm. -/
theorem norm_inclusion {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    {S T : NonUnitalSubalgebra ℂ A} (h : S ≤ T) (a : S) :
    ‖NonUnitalSubalgebra.inclusion h a‖ = ‖a‖ := rfl

namespace IsCompactOperatorModel

variable {E : Type*} [Group E] [TopologicalSpace E] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {W : E →* (𝓗 →L[ℂ] 𝓗)} {H : Type*} [Group H] [TopologicalSpace H]
  {α : AlgAction H A} {q : E →* H} {χ : E → ℂ} (hM : IsCompactOperatorModel α q χ W ev)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
include hM in
/-- An element has a compression to an invariant subspace. -/
theorem exists_compression (V : FiniteInvariant W) (a : A) :
    ∃ b ∈ corner ev V, ev b = V.1.starProjection * ev a * V.1.starProjection := by
  have hPP : V.1.starProjection * V.1.starProjection = V.1.starProjection :=
    (Submodule.isIdempotentElem_starProjection V.1).eq
  obtain ⟨b, hb⟩ := hM.exists_eq (V.1.starProjection * ev a * V.1.starProjection)
    (((hM.isCompactOperator a).clm_comp V.1.starProjection).comp_clm V.1.starProjection)
  refine ⟨b, mem_corner.2 ⟨?_, ?_⟩, hb⟩
  · rw [hb, ← mul_assoc, ← mul_assoc, hPP]
  · rw [hb, mul_assoc, hPP]

/-- The compression to an invariant subspace. -/
noncomputable def compression (V : FiniteInvariant W) (a : A) : corner ev V :=
  ⟨(hM.exists_compression V a).choose, (hM.exists_compression V a).choose_spec.1⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The operator of a compression. -/
theorem ev_compression (V : FiniteInvariant W) (a : A) :
    ev (hM.compression V a) = V.1.starProjection * ev a * V.1.starProjection :=
  (hM.exists_compression V a).choose_spec.2

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The compressions do not increase distances. -/
theorem norm_compression_sub_le (V : FiniteInvariant W) (a b : A) :
    ‖hM.compression V a - hM.compression V b‖ ≤ ‖a - b‖ := by
  rw [show ‖hM.compression V a - hM.compression V b‖ =
    ‖(hM.compression V a : A) - hM.compression V b‖ from rfl, ← hM.norm_map, ← hM.norm_map (a - b),
    map_sub, map_sub, hM.ev_compression, hM.ev_compression, ← sub_mul, ← mul_sub]
  have hP := V.1.starProjection_norm_le
  calc ‖V.1.starProjection * (ev a - ev b) * V.1.starProjection‖
      ≤ ‖V.1.starProjection‖ * ‖ev a - ev b‖ * ‖V.1.starProjection‖ := norm_mul₃_le
    _ ≤ 1 * ‖ev a - ev b‖ * 1 := by gcongr
    _ = ‖ev a - ev b‖ := by ring

/-- The compression of a function vanishing at infinity. -/
noncomputable def compressFun {X : Type*} [TopologicalSpace X] (V : FiniteInvariant W)
    (f : C₀(X, A)) : C₀(X, corner ev V) :=
  ⟨⟨fun x => hM.compression V (f x),
    (LipschitzWith.of_dist_le_mul (f := hM.compression V) (K := 1) fun a b => by
      simpa [dist_eq_norm] using hM.norm_compression_sub_le V a b).continuous.comp
      (map_continuous f)⟩, by
    have h0 : hM.compression V 0 = 0 :=
      Subtype.ext (hM.injective_ev (by simp [hM.ev_compression]))
    refine squeeze_zero_norm (fun x => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (zero_at_infty f))
    simpa [h0] using hM.norm_compression_sub_le V (f x) 0⟩

variable [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Functions vanishing at infinity with values in the compact operators are the limit of those
with values in the corners. -/
theorem isLimitCone_zeroAtInfty (X : Type*) [TopologicalSpace X] :
    AlgAction.IsLimitCone (fun V : FiniteInvariant W => C₀(X, corner ev V)) (α.zeroAtInfty X)
      (fun V => (hM.cornerAction V).zeroAtInfty X)
      (fun {_ _} h => ZeroAtInftyContinuousMap.mapValues X
        (NonUnitalSubalgebra.inclusion (corner_mono h))
        (Continuous.subtype_mk continuous_subtype_val _))
      (fun _ => ZeroAtInftyContinuousMap.mapValues X (NonUnitalSubalgebraClass.subtype _)
        continuous_subtype_val) where
  directed := FiniteInvariant.directed
  equivariant_map h := AlgAction.IsEquivariant.mapValues
    (AlgAction.isEquivariant_inclusion (hM.coe_cornerAction _) (hM.coe_cornerAction _)
      (corner_mono h)) _
  equivariant_cone V := AlgAction.IsEquivariant.mapValues
    (α := hM.cornerAction V) (β := α) (f := NonUnitalSubalgebraClass.subtype (corner ev V))
    (fun g a => hM.coe_cornerAction V g a) _
  continuous_cone _ := ZeroAtInftyContinuousMap.continuous_mapValues X _ _
  map_map h h' f := ZeroAtInftyContinuousMap.ext fun x =>
    NonUnitalSubalgebra.inclusion_inclusion (corner_mono h) (corner_mono h') (f x)
  cone_map h f := ZeroAtInftyContinuousMap.ext fun x =>
    NonUnitalSubalgebra.coe_inclusion (corner_mono h) (f x)
  norm_map_le h f := ZeroAtInftyContinuousMap.norm_le_of_forall (norm_nonneg f) fun x =>
    (norm_inclusion (corner_mono h) (f x)).trans_le (f.norm_apply_le_norm x)
  exists_norm_map_lt V f ε h := by
    refine ⟨V, le_rfl, lt_of_le_of_lt ?_ h⟩
    exact ZeroAtInftyContinuousMap.norm_le_of_forall (norm_nonneg _) fun x =>
      ZeroAtInftyContinuousMap.norm_apply_le_norm (ZeroAtInftyContinuousMap.mapValues X
        (NonUnitalSubalgebraClass.subtype (corner ev V)) continuous_subtype_val f) x
  dense f ε hε := by
    classical
    have h4 : (0 : ℝ) < ε / 4 := by positivity
    obtain ⟨t, -, htf, hnet⟩ := Metric.finite_approx_of_totallyBounded
      ((zero_at_infty f).isCompact_insert_range_of_cocompact (map_continuous f)).totallyBounded
      _ h4
    choose V₀ hV₀ using fun a : A => exists_forall_norm_compress_lt hM.continuous_rep
      hM.isometry_rep (hM.isCompactOperator a) h4
    obtain ⟨U, hU⟩ : ∃ U : FiniteInvariant W, ∀ a ∈ htf.toFinset, V₀ a ≤ U := by
      refine Finset.induction_on htf.toFinset ⟨V₀ 0, by simp⟩ fun a s _ ⟨U, hU⟩ => ?_
      obtain ⟨U', hUU', haU'⟩ := FiniteInvariant.directed U (V₀ a)
      exact ⟨U', fun b hb => (Finset.mem_insert.1 hb).elim (fun h => h ▸ haU')
        fun h => (hU b h).trans hUU'⟩
    refine ⟨U, hM.compressFun U f, ?_⟩
    refine lt_of_le_of_lt (ZeroAtInftyContinuousMap.norm_le_of_forall (C := 3 * (ε / 4))
      (by positivity) fun x => ?_) (by linarith)
    obtain ⟨a, hat, hax⟩ := Set.mem_iUnion₂.1 (hnet (Set.mem_insert_of_mem _ ⟨x, rfl⟩))
    rw [Metric.mem_ball, dist_eq_norm] at hax
    show ‖(hM.compression U (f x) : A) - f x‖ ≤ _
    have h₁ : ‖(hM.compression U a : A) - a‖ < ε / 4 := by
      rw [← hM.norm_map, map_sub, hM.ev_compression]
      exact hV₀ a U (hU a (htf.mem_toFinset.2 hat))
    have h₂ : ‖(hM.compression U (f x) : A) - hM.compression U a‖ ≤ ‖f x - a‖ :=
      hM.norm_compression_sub_le U (f x) a
    calc ‖(hM.compression U (f x) : A) - f x‖
        = ‖((hM.compression U (f x) : A) - hM.compression U a) +
            ((hM.compression U a : A) - a) + (a - f x)‖ := by congr 1; abel
      _ ≤ ‖f x - a‖ + ‖(hM.compression U a : A) - a‖ + ‖a - f x‖ :=
          (norm_add₃_le).trans (by gcongr)
      _ ≤ 3 * (ε / 4) := by rw [norm_sub_rev a]; linarith

variable [IsTopologicalGroup H] [CompactSpace H] [CompleteSpace A]

include hM in
/-- The suspension of the compact operators with a projective action has zero `K_0`. -/
theorem k0_zeroAtInfty_real_eq_zero (x : (α.zeroAtInfty ℝ).k0) : x = 0 := by
  have : ∀ V : FiniteInvariant W, CompleteSpace (corner ev V) := hM.completeSpace_corner
  have : Nonempty (FiniteInvariant W) := ⟨⟨⊥, inferInstance, fun e v hv => by simp_all⟩⟩
  obtain ⟨V, y, rfl⟩ := (hM.isLimitCone_zeroAtInfty ℝ).exists_k0Map_eq x
  let L : corner ev V →ₗ[ℂ] Matrix (Fin V.dim) (Fin V.dim) ℂ :=
    { toFun := compressHom ev V
      map_add' := map_add (compressHom ev V)
      map_smul' := map_smul (compressHom ev V) }
  have : FiniteDimensional ℂ (corner ev V) :=
    FiniteDimensional.of_injective L (hM.compressHom_bijective V).1
  rw [(hM.cornerAction V).k0_zeroAtInfty_real_eq_zero_of_finiteDimensional y, map_zero]

include hM in
/-- The suspensions in odd degree of the compact operators with a projective action have zero
`K_0`. -/
theorem k0_zeroAtInfty_euclidean_odd_eq_zero (k : ℕ)
    (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin (2 * k + 1)))).k0) : x = 0 :=
  α.k0_zeroAtInfty_euclidean_odd_eq_zero_of_real hM.k0_zeroAtInfty_real_eq_zero k x

end IsCompactOperatorModel

end KTheory
