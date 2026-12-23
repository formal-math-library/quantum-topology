/-
Quadratic differentials on a punctured surface are bounded.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Sheet
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# Quadratic differentials are bounded

On a punctured surface with a complete hyperbolic metric of finite area, a continuous function that
is bounded near every puncture is bounded. The norm `|φ| y²` of a holomorphic quadratic differential
tends to zero at the punctures, so it is bounded.

## Main results

* `FurtherNotions.WeilPetersson.exists_forall_of_horoball`: uniform bounds.
* `FurtherNotions.WeilPetersson.exists_bound_of_horoball`: functions bounded near the punctures.
* `FurtherNotions.WeilPetersson.exists_bound`: quadratic differentials.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups ModularForm Pointwise

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → Sbar} {g n : ℕ}

/-- **Uniform bounds on a punctured surface**: a property of points and bounds that is invariant,
and holds near every point and on a horoball at every puncture with some bound, holds everywhere
with one bound. -/
theorem exists_forall_of_horoball (hu : IsUniformization Δ p)
    (hι : Surface.IsPuncturedSurface ι g n) {P : ℍ → ℝ → Prop} (hP : ∀ z, Monotone (P z))
    (hinv : ∀ γ ∈ Δ, ∀ z C, P z C → P (γ • z) C) (hloc : ∀ z, ∃ C, ∀ᶠ w in 𝓝 z, P w C)
    (hcusp : ∀ v ∉ Set.range ι, ∃ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c ∧
      ∃ Y C : ℝ, ∀ z ∈ cuspHoroball c Y, P z C) : ∃ C, ∀ z, P z C := by
  have : CompactSpace Sbar := hι.1.compactSpace
  have hlift {z w : ℍ} (h : p w = p z) {C : ℝ} (hw : P w C) : P z C := by
    obtain ⟨γ, hγ, rfl⟩ := (hu.2.2.2 w z).1 h
    exact hinv γ hγ w C hw
  choose c hc Y C hC using hcusp
  -- near every point of the closed surface there is a bound
  have hnear (v : Sbar) : ∃ N ∈ 𝓝 v, ∃ B : ℝ, ∀ z, ι (p z) ∈ N → P z B := by
    by_cases hv : v ∈ Set.range ι
    · obtain ⟨s, rfl⟩ := hv
      obtain ⟨z₀, rfl⟩ := hu.2.1.surjective s
      obtain ⟨B, hB⟩ := hloc z₀
      refine ⟨_, hι.2.1.isOpenMap.image_mem_nhds (hu.2.2.1.isOpenMap.image_mem_nhds hB), B,
        fun z hz => ?_⟩
      obtain ⟨-, ⟨w, hw, rfl⟩, hwz⟩ := hz
      exact hlift (hι.2.1.injective hwz) hw
    · obtain ⟨N, hN, hNv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((hc v hv).image_mem_nhdsWithin (Y v hv))
      refine ⟨N, hN, C v hv, fun z hz => ?_⟩
      obtain ⟨u, hu', huz⟩ := hNv ⟨hz, fun h => hv ⟨p z, h⟩⟩
      exact hlift (hι.2.1.injective huz) (hC v hv u hu')
  choose N hN B hB using hnear
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover N fun v _ => hN v
  obtain ⟨M, hM⟩ := (T.image B).bddAbove
  refine ⟨M, fun z => ?_⟩
  obtain ⟨v, hv, hz⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (ι (p z))))
  exact hP z (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem B hv))) (hB v z hz)

/-- A continuous invariant function that is bounded on a horoball at every puncture is bounded. -/
theorem exists_bound_of_horoball (hu : IsUniformization Δ p) (hι : Surface.IsPuncturedSurface ι g n)
    {f : ℍ → ℝ} (hf : Continuous f) (hinv : ∀ γ ∈ Δ, ∀ z, f (γ • z) = f z)
    (hcusp : ∀ v ∉ Set.range ι, ∃ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c ∧
      ∃ Y C : ℝ, ∀ z ∈ cuspHoroball c Y, f z ≤ C) : ∃ C, ∀ z, f z ≤ C :=
  exists_forall_of_horoball hu hι (P := fun z C => f z ≤ C) (fun _ _ _ h h' => h'.trans h)
    (fun γ hγ z _ h => (hinv γ hγ z).trans_le h)
    (fun z => ⟨f z + 1, (hf.continuousAt.eventually_lt continuousAt_const (by simp)).mono
      fun _ h => h.le⟩) hcusp

/-- The translation by `1` is parabolic and fixes infinity. -/
theorem isParabolic_trans_one : ((trans 1 : SL(2, ℝ)) : GL (Fin 2) ℝ).IsParabolic ∧
    ((trans 1 : SL(2, ℝ)) : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
  refine ⟨⟨?_, ?_⟩, OnePoint.smul_infty_eq_self_iff.2 (by simp [trans_apply])⟩
  · rintro ⟨x, hx⟩
    have := congr($hx 0 1)
    simp [trans_apply] at this
  · norm_num [Matrix.discr_fin_two, trans_apply]

omit [TopologicalSpace S] in
/-- In a cusp coordinate the translation by `1` is a deck transformation. -/
theorem conj_trans_mem_deckGroup {v : Sbar} {c : SL(2, ℝ)}
    (hc : IsCuspChart (deckGroup p) (ι ∘ p) v c) : c * trans 1 * c⁻¹ ∈ deckGroup p := by
  obtain ⟨γ, hγ, h⟩ := hc.exists_trans
  intro z
  have := h (c⁻¹ • z)
  rw [smul_inv_smul] at this
  rw [mul_smul, mul_smul, ← this]
  exact hγ z

omit [TopologicalSpace S] in
/-- In a cusp coordinate infinity is a cusp. -/
theorem isCusp_infty_of_isCuspChart {v : Sbar} {c : SL(2, ℝ)}
    (hc : IsCuspChart (deckGroup p) (ι ∘ p) v c) :
    IsCusp OnePoint.infty (ConjAct.toConjAct (c : GL (Fin 2) ℝ)⁻¹ •
      (deckGroup p).map Matrix.SpecialLinearGroup.toGL) := by
  refine ⟨(trans 1 : SL(2, ℝ)), ?_, isParabolic_trans_one⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  exact ⟨_, conj_trans_mem_deckGroup hc, by simp⟩

/-- The deck transformations form a discrete group of matrices. -/
theorem discreteTopology_map_deckGroup (hu : IsUniformization Δ p) :
    DiscreteTopology ((deckGroup p).map Matrix.SpecialLinearGroup.toGL) := by
  have := discreteTopology_deckGroup hu.2.2.1
  exact (Matrix.SpecialLinearGroup.isEmbedding_toGL.homeomorphImage
    (deckGroup p : Set SL(2, ℝ))).discreteTopology

/-- **The norm of a holomorphic quadratic differential is bounded.** -/
theorem exists_bound (hp : IsFiniteAreaUniformization p) (hι : Surface.IsPuncturedSurface ι g n)
    (φ : QuadraticDifferential p) : ∃ C, ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ C := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hu := isUniformization_deckGroup hΔ
  have := discreteTopology_map_deckGroup hΔ
  have hφ : Continuous φ := φ.holo'.continuous
  obtain ⟨C, hC⟩ := exists_bound_of_horoball hu hι (f := fun z => ‖petersson 4 φ φ z‖)
    (petersson_continuous 4 hφ hφ).norm
    (fun γ hγ z => SlashInvariantFormClass.norm_petersson_smul (f := φ) (f' := φ)
      (Subgroup.mem_map_of_mem _ hγ)) fun v hv => by
    obtain ⟨c, hc⟩ := hu.exists_isCuspChart hι (sheet_spec hΔ).1 (sheet_spec hΔ).2.image_eq
      (volume_sheet_lt_top hp) hv
    have := Fact.mk (isCusp_infty_of_isCuspChart hc)
    have hz := (CuspFormClass.zero_at_infty (CuspForm.translate φ
      (c : GL (Fin 2) ℝ))).petersson_isZeroAtImInfty_left 4 _ (CuspForm.translate φ c)
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 (hz (Metric.ball_mem_nhds 0 one_pos))
    refine ⟨c, hc, Y, 1, fun z hz => ?_⟩
    have hzY := (mem_ball_zero_iff.1 (hY (c⁻¹ • z) hz.le)).le
    have hcz : (c : GL (Fin 2) ℝ) • c⁻¹ • z = z := smul_inv_smul c z
    change ‖petersson 4 (φ ∣[(4 : ℤ)] (c : GL (Fin 2) ℝ)) (φ ∣[(4 : ℤ)] (c : GL (Fin 2) ℝ)) _‖ ≤ 1
      at hzY
    rw [petersson_slash, hcz, norm_mul, norm_σ] at hzY
    simpa using hzY
  refine ⟨√C, fun z => Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (hC z))⟩
  simp only [petersson, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos z.im_pos]
  norm_cast
  ring

end FurtherNotions.WeilPetersson
