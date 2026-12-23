/-
Fredholm operators on an open manifold made invertible inside a compact set.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Stabilising inside a compact set

The further unknowns and equations which make a Fredholm operator on twisted functions invertible
may be chosen to live in one of the sets of an exhaustion of the manifold.

## Main definition

* `FurtherProofs.PropertyP.LivesIn K B C`: the unknowns and equations only concern the set `K`.

## Main result

* `FurtherProofs.PropertyP.exists_livesIn`: the existence.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter Manifold
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

section Lp

variable {M G W : Type*} [Group G] [MulAction G M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace M] {μ : Measure M} {r : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {K : ℕ → Set M}

/-- Square integrable functions which vanish off a set of an exhaustion are dense. -/
theorem dense_vanishing (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKG : ∀ n (g : G) x, g • x ∈ K n ↔ x ∈ K n) (hKu : ∀ x, ∃ n, x ∈ K n) :
    ∃ D : Submodule ℝ ↥(twistedLp r W₀ 2 μ), Dense (D : Set ↥(twistedLp r W₀ 2 μ)) ∧
      ∀ F ∈ D, ∃ n, ∀ᵐ x ∂μ, x ∉ K n → F.1 x = 0 := by
  let D : Submodule ℝ ↥(twistedLp r W₀ 2 μ) :=
    { carrier := {F | ∃ n, ∀ᵐ x ∂μ, x ∉ K n → F.1 x = 0}
      add_mem' := by
        rintro F F' ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨max n m, ?_⟩
        filter_upwards [hn, hm, Lp.coeFn_add F.1 F'.1] with x h1 h2 h3 hx
        refine h3.trans ?_
        rw [Pi.add_apply, h1 fun h => hx (hK (le_max_left _ _) h),
          h2 fun h => hx (hK (le_max_right _ _) h), add_zero]
      zero_mem' := ⟨0, by
        filter_upwards [Lp.coeFn_zero W 2 μ] with x hx _ using hx⟩
      smul_mem' := by
        rintro c F ⟨n, hn⟩
        refine ⟨n, ?_⟩
        filter_upwards [hn, Lp.coeFn_smul c F.1] with x h1 h2 hx
        exact h2.trans (by rw [Pi.smul_apply, h1 hx, smul_zero]) }
  refine ⟨D, fun F => ?_, fun F hF => hF⟩
  obtain ⟨F', hF, hF'⟩ := F.2
  have hmem (n : ℕ) : MemLp ((K n).indicator F.1) 2 μ := (Lp.memLp F.1).indicator (hKm n)
  have hc (n : ℕ) : IsCarried r W₀ ((K n).indicator F') := by
    refine ⟨fun x => ?_, fun g x => ?_⟩
    · by_cases hx : x ∈ K n
      · rw [indicator_of_mem hx]
        exact hF'.mem x
      · rw [indicator_of_notMem hx]
        exact W₀.zero_mem
    · by_cases hx : x ∈ K n
      · rw [indicator_of_mem hx, indicator_of_mem ((hKG n g x).2 hx), hF'.smul]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hKG n g x).1 hx), map_zero]
  have hf (n : ℕ) : (hmem n).toLp _ =ᵐ[μ] (K n).indicator F' := by
    filter_upwards [(hmem n).coeFn_toLp, hF] with x h1 h2
    by_cases hx : x ∈ K n
    · rw [h1, indicator_of_mem hx, indicator_of_mem hx, h2]
    · rw [h1, indicator_of_notMem hx, indicator_of_notMem hx]
  refine mem_closure_of_tendsto (f := fun n => ⟨_, _, hf n, hc n⟩) (b := atTop) ?_
    (Eventually.of_forall fun n => ⟨n, ?_⟩)
  · refine tendsto_subtype_rng.2 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_)
    have hsub (n : ℕ) : MemLp (fun x => (hmem n).toLp _ x - F.1 x) 2 μ :=
      (Lp.memLp _).sub (Lp.memLp _)
    have hlim : Tendsto (fun n => ∫ x, ‖(hmem n).toLp _ x - F.1 x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero M ℝ]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖F.1 x‖ ^ 2)
        (fun n => (hsub n).1.norm.pow 2) (Lp.memLp F.1).norm.integrable_sq (fun n => ?_) ?_
      · filter_upwards [(hmem n).coeFn_toLp] with x hx
        rw [hx, norm_pow, norm_norm]
        by_cases h : x ∈ K n
        · simp [indicator_of_mem h]
        · simp [indicator_of_notMem h]
      · filter_upwards [ae_all_iff.2 fun n => (hmem n).coeFn_toLp] with x hx
        obtain ⟨m, hm⟩ := hKu x
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hn
        simp [hx n, indicator_of_mem (hK hn hm)]
    have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hlim)
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => Eq.trans ?_
      ((hsub n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top).symm
    simp [Real.sqrt_eq_rpow]
  · filter_upwards [(hmem n).coeFn_toLp] with x h1 hx
    rw [h1, indicator_of_notMem hx]

end Lp

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The further unknowns and equations only concern the set `K`. -/
structure LivesIn (K : Set M) (B : U →L[ℝ] TwistedLp s W₀ 2 (frameVolume e))
    (C : TwistedJets r V₀ he →L[ℝ] X) : Prop where
  ae_eq_zero (u : U) : ∀ᵐ x ∂frameVolume e, x ∉ K → (B u).1 x = 0
  eq_zero (J : TwistedJets r V₀ he) : (∀ᵐ x ∂frameVolume e, x ∈ K → J.1.1 x = 0) → C J = 0

/-- **Every Fredholm operator becomes invertible** by finitely many unknowns and equations which
only concern one of the sets of an exhaustion. -/
theorem exists_livesIn [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W]
    {K : ℕ → Set M} (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKG : ∀ n (g : G) x, g • x ∈ K n ↔ x ∈ K n)
    (hKu : ∀ x, ∃ n, x ∈ K n)
    {T : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)} (hT : IsFredholm T) :
    ∃ (n l m : ℕ) (B : (Fin l → ℝ) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e))
      (C : TwistedJets r V₀ he →L[ℝ] Fin m → ℝ), LivesIn (K n) B C ∧
        (stabilised T B C).IsInvertible := by
  obtain ⟨D, hD, hD0⟩ := dense_vanishing (r := s) (W₀ := W₀) (μ := frameVolume e) hK hKm hKG hKu
  let D' : Submodule ℝ (TwistedJets r V₀ he →L[ℝ] ℝ) :=
    { carrier := {φ | ∃ n, ∀ J : TwistedJets r V₀ he,
        (∀ᵐ x ∂frameVolume e, x ∈ K n → J.1.1 x = 0) → φ J = 0}
      add_mem' := by
        rintro φ φ' ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨max n m, fun J hJ => ?_⟩
        rw [add_apply, hn J (hJ.mono fun x hx h => hx (hK (le_max_left _ _) h)),
          hm J (hJ.mono fun x hx h => hx (hK (le_max_right _ _) h)), add_zero]
      zero_mem' := ⟨0, fun J _ => rfl⟩
      smul_mem' := by
        rintro c φ ⟨n, hn⟩
        exact ⟨n, fun J hJ => by rw [smul_apply, hn J hJ, smul_zero]⟩ }
  have hR (n : ℕ) (f : Lp (V × (ι → V)) 2 (frameVolume e)) :
      LpToLpRestrictCLM M _ ℝ (frameVolume e) 2 (K n) f = 0 ↔
        ∀ᵐ x ∂frameVolume e, x ∈ K n → f x = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero, ← ae_restrict_iff' (hKm n)]
    exact ⟨(LpToLpRestrictCLM_coeFn ℝ (K n) f).symm.trans, (LpToLpRestrictCLM_coeFn ℝ _ f).trans⟩
  have hsep (J : TwistedJets r V₀ he) (hJ : ∀ φ ∈ D', φ J = 0) : J = 0 := by
    have h1 (n : ℕ) : ∀ᵐ x ∂frameVolume e, x ∈ K n → J.1.1 x = 0 := by
      by_contra h3
      obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (mt (hR n _).1 h3)
      refine hψ (hJ (ψ ∘L LpToLpRestrictCLM M _ ℝ (frameVolume e) 2 (K n) ∘L
        (frameSobolevJets V he).subtypeL ∘L (twistedJets r V₀ he).subtypeL) ⟨n, fun J' hJ' => ?_⟩)
      exact (congrArg ψ ((hR n J'.1.1).2 hJ')).trans (map_zero ψ)
    refine Subtype.ext (Subtype.ext ((Lp.eq_zero_iff_ae_eq_zero).2 ?_))
    filter_upwards [ae_all_iff.2 h1] with x h2
    obtain ⟨n, hn⟩ := hKu x
    exact h2 n hn
  obtain ⟨l, m, b, c, hb, hc, h⟩ :=
    exists_isInvertible_stabilised hT hD (D' := D') fun J _ hJ => hsep J hJ
  choose p hp using fun i => hD0 _ (hb i)
  choose p' hp' using hc
  obtain ⟨n, hn⟩ := ((finite_range p).union (finite_range p')).bddAbove
  refine ⟨n, l, m, _, _, ⟨fun u => ?_, fun J hJ => funext fun i => hp' i J ?_⟩, h⟩
  · rw [sum_apply]
    refine Finset.sum_induction _ (fun F : TwistedLp s W₀ 2 (frameVolume e) =>
      ∀ᵐ x ∂frameVolume e, x ∉ K n → F.1 x = 0) (fun F F' h1 h2 => ?_) ?_ fun i _ => ?_
    · filter_upwards [h1, h2, Lp.coeFn_add F.1 F'.1] with x h1 h2 h3 hx
      exact h3.trans (by rw [Pi.add_apply, h1 hx, h2 hx, add_zero])
    · filter_upwards [Lp.coeFn_zero W 2 (frameVolume e)] with x hx _ using hx
    · filter_upwards [hp i, Lp.coeFn_smul (u i) (b i).1] with x h1 h2 hx
      exact h2.trans (by rw [Pi.smul_apply, h1 fun h => hx (hK (hn (.inl ⟨i, rfl⟩)) h), smul_zero])
  · exact hJ.mono fun x hx h => hx (hK (hn (.inr ⟨i, rfl⟩)) h)

end Operators

end FurtherProofs.PropertyP
