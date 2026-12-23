/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
# Finite vectors in a continuous representation on a Banach space

A compact group acts on the square integrable functions on itself by translations, and those in
finite-dimensional invariant subspaces are dense. In a continuous representation on a Banach space a
function `f` and a vector `v` give the vector `∫ f(g) g v`, which is near `v` if `f` is concentrated
near the unit. So the vectors in finite-dimensional invariant subspaces are dense there too.

## Main results

* `KTheory.exists_mem_finiteDimensional_norm_sub_lt`: finite vectors are dense.
-/

open MeasureTheory
open scoped ENNReal

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G)

/-- The translations of square integrable functions on a group. -/
noncomputable def translations [μ.IsMulLeftInvariant] : G →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun g := LinearMap.mkContinuous
    { toFun := fun f => DomMulAct.mk g⁻¹ • f
      map_add' := fun f f' => smul_add _ f f'
      map_smul' := fun c f => smul_comm _ c f } 1 fun f => by simp
  map_one' := by
    ext1 f
    simp
  map_mul' g h := by
    ext1 f
    simp [mul_smul]

/-- The values of a translate. -/
theorem translations_ae_eq [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 2 μ) :
    translations μ g f =ᵐ[μ] fun h => f (g⁻¹ * h) :=
  DomMulAct.smul_Lp_ae_eq _ _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Square integrable functions are integrated against a square integrable map. -/
theorem exists_forall_eq_integral_smul {x : G → V} (hx : MemLp x 2 μ) :
    ∃ Φ : Lp ℂ 2 μ →L[ℂ] V, ∀ f : Lp ℂ 2 μ,
      Integrable (fun g => f g • x g) μ ∧ Φ f = ∫ g, f g • x g ∂μ := by
  let B : ℂ →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.lsmul ℂ ℂ
  refine ⟨(B.lpPairing μ 2 2).flip hx.toLp, fun f =>
    ⟨memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (Lp.memLp f) hx), ?_⟩⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp] with g hg
  rw [hg]
  rfl

variable [CompactSpace G] {τ : G →* (V →L[ℂ] V)}

/-- A function `f` and the orbit of a vector `v` give the vector `∫ f(g) g v`. -/
theorem exists_orbitIntegral [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (hτ : ∀ v, Continuous fun g => τ g v) (v : V) :
    ∃ Φ : Lp ℂ 2 μ →L[ℂ] V, (∀ f : Lp ℂ 2 μ, Φ f = ∫ g, f g • τ g v ∂μ) ∧
      ∀ g f, τ g (Φ f) = Φ (translations μ g f) := by
  have hmem : MemLp (fun g => τ g v) 2 μ :=
    (hτ v).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨Φ, hΦ⟩ := exists_forall_eq_integral_smul μ hmem
  refine ⟨Φ, fun f => (hΦ f).2, fun h f => ?_⟩
  rw [(hΦ _).2, (hΦ _).2, ← (τ h).integral_comp_comm (hΦ f).1,
    ← integral_mul_left_eq_self (fun g => translations μ h f g • τ g v) h]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_mul_left μ h).quasiMeasurePreserving.ae_eq_comp
    (translations_ae_eq μ h f)] with g hg
  have hg' : translations μ h f (h * g) = f g := hg.trans (by simp)
  rw [hg', map_smul, map_mul]
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
/-- **Finite vectors are dense.** In a continuous representation of a compact group on a Banach
space every vector is near one that lies in a finite-dimensional invariant subspace. -/
theorem exists_mem_finiteDimensional_norm_sub_lt (hτ : ∀ v, Continuous fun g => τ g v) (v : V)
    {ε : ℝ} (hε : 0 < ε) : ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧
      (∀ g, ∀ w ∈ W, τ g w ∈ W) ∧ ∃ w ∈ W, ‖w - v‖ < ε := by
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hfact : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨Φ, hΦ, hτΦ⟩ := exists_orbitIntegral μ hτ v
  -- a function whose vector is near `v`
  obtain ⟨f, hf⟩ : ∃ f, ‖Φ f - v‖ ≤ ε / 2 := by
    obtain ⟨U, hU, hUo, h1⟩ := mem_nhds_iff.1 ((hτ v).continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds (τ 1 v) (half_pos hε)))
    have hUpos : μ U ≠ 0 := (hUo.measure_pos μ ⟨1, h1⟩).ne'
    refine ⟨indicatorConstLp 2 hUo.measurableSet (measure_ne_top μ U) ((μ.real U : ℂ)⁻¹), ?_⟩
    have h := (convex_closedBall (τ 1 v) (ε / 2)).set_average_mem Metric.isClosed_closedBall hUpos
      (measure_ne_top μ U) ((ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun g hg => hU hg))
      ((hτ v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    rw [map_one, one_apply_eq_self, mem_closedBall_iff_norm, setAverage_eq] at h
    refine le_of_eq_of_le (congrArg (‖· - v‖) ?_) h
    rw [hΦ, ← integral_smul, ← integral_indicator hUo.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hUo.measurableSet)
      (hμs := measure_ne_top μ U) (c := ((μ.real U : ℂ)⁻¹))] with g hg
    rw [hg]
    by_cases hgU : g ∈ U
    · rw [Set.indicator_of_mem hgU, Set.indicator_of_mem hgU, ← Complex.ofReal_inv,
        Complex.coe_smul]
    · rw [Set.indicator_of_notMem hgU, Set.indicator_of_notMem hgU, zero_smul]
  obtain ⟨F, f', hf', hff'⟩ : ∃ F : FiniteInvariant (translations μ), ∃ f' ∈ F.1,
      ‖Φ f' - Φ f‖ < ε / 2 := by
    have hd := topologicalClosure_iSup_finiteInvariant (W := translations μ)
      (fun f => (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const)
      fun g f => DomMulAct.norm_smul_Lp _ _
    obtain ⟨_, ⟨f', hf', rfl⟩, h⟩ := Metric.mem_closure_iff.1 (map_mem_closure Φ.continuous
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hd f) (Set.mapsTo_image Φ _)) _ (half_pos hε)
    obtain ⟨F, hF⟩ :=
      (Submodule.mem_iSup_of_directed _ fun a b => FiniteInvariant.directed a b).1 hf'
    exact ⟨F, f', hF, by rwa [← dist_eq_norm, dist_comm]⟩
  refine ⟨F.1.map Φ.toLinearMap, inferInstance, ?_, Φ f', ⟨f', hf', rfl⟩, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨translations μ g x, F.2.2 g x hx, (hτΦ g x).symm⟩
  · calc ‖Φ f' - v‖ ≤ ‖Φ f' - Φ f‖ + ‖Φ f - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith

omit [MeasurableSpace G] [BorelSpace G] in
/-- Finitely many vectors are near combinations of vectors on which the group acts by a continuous
matrix representation. -/
theorem exists_matrixRepresentation_norm_sub_lt (hτ : ∀ v, Continuous fun g => τ g v) {n : ℕ}
    (v : Fin n → V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (ρ : G →* Matrix (Fin k) (Fin k) ℂ) (b : Fin k → V) (a : Matrix (Fin k) (Fin n) ℂ),
      Continuous ρ ∧ (∀ g l, τ g (b l) = ∑ m, ρ g m l • b m) ∧
        ∀ j, ‖∑ l, a l j • b l - v j‖ < ε := by
  choose W hWf hWτ w hwW hw using fun j => exists_mem_finiteDimensional_norm_sub_lt hτ (v j) hε
  let U : Submodule ℂ V := ⨆ j, W j
  have hUτ : ∀ g, U ≤ U.comap (τ g).toLinearMap := fun g => iSup_le fun j x hx =>
    (le_iSup W j) (hWτ j g x hx)
  let b := Module.finBasis ℂ U
  let ρ : G →* Module.End ℂ U :=
    { toFun := fun g => (τ g).toLinearMap.restrict (hUτ g)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by simp) }
  have hb : ∀ x : U, (x : V) = ∑ l, b.repr x l • (b l : V) := fun x =>
    (congrArg Subtype.val (b.sum_repr x)).symm.trans (Submodule.coe_sum _ _ _)
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ, fun l => b l,
    Matrix.of fun l j => b.repr ⟨w j, le_iSup W j (hwW j)⟩ l, ?_, fun g l => ?_, fun j => ?_⟩
  · refine continuous_matrix fun i j => ?_
    have h : ∀ g, (LinearMap.toMatrixAlgEquiv b) (ρ g) i j = b.coord i (ρ g (b j)) := fun g =>
      LinearMap.toMatrixAlgEquiv_apply b (ρ g) i j
    exact ((b.coord i).continuous_of_finiteDimensional.comp
      ((hτ (b j)).subtype_mk fun g => hUτ g (b j).2)).congr fun g => (h g).symm
  · refine (hb (ρ g (b l))).trans (Finset.sum_congr rfl fun m _ => ?_)
    exact congrArg (· • (b m : V)) (LinearMap.toMatrixAlgEquiv_apply b (ρ g) m l).symm
  · exact (congrArg (‖· - v j‖) (hb ⟨w j, le_iSup W j (hwW j)⟩).symm).trans_lt (hw j)

end KTheory
