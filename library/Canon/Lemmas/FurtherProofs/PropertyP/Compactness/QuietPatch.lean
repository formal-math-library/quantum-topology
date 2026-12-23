/-
Families of connections which are close to models on the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patches
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Tame

/-!
# Patches on the ends

A family of connections which are close to one of finitely many models on the ends has a patch there
along an ultrafilter.

## Main results

* `FurtherProofs.PropertyP.exists_isPatch_of_isQuiet`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

/-- **Patches on quiet ends.** -/
theorem exists_isPatch_of_isQuiet {l : Ultrafilter κ} (hq : ∀ g, q g ≠ 0)
    (hA : ∀ n, IsConnection I q (A n)) (hτ : Continuous τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    (h𝓑 : 𝓑.Finite) (h𝓑c : ∀ B ∈ 𝓑, ∀ i, Continuous (B i)) {t : ℝ}
    (h𝓑b : ∀ B ∈ 𝓑, ∃ K : ℝ, ∀ i x, t < τ x → ‖B i x‖ ≤ K) {δ : ℝ≥0}
    (h : ∀ᶠ n in l, IsQuiet he q τ 𝓑 (A n) t δ) :
    ∃ F, IsPatch he q l A F {x | t < τ x} ∅ (2 * δ) := by
  classical
  set U : Set M := {x | t < τ x} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const hτ
  set r : (Fin 4 → M → ℍ[ℝ]) → κ → (M → ℍ[ℝ]) → Prop := fun B n w =>
    (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
      ‖toForm (gaugeTransform e w (A n) - B) x‖ ≤ δ) ∧ ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm (toForm (gaugeTransform e w (A n) - B)) p ((frameVolume e).restrict U) ≤ δ with hr
  -- one model for most members of the family
  obtain ⟨B, hB, hBn⟩ : ∃ B ∈ 𝓑, ∀ᶠ n in l, ∃ w, IsTwisted q w ∧ r B n w := by
    refine (Ultrafilter.finite_biUnion_mem_iff h𝓑).1 ?_
    filter_upwards [h] with n hn
    obtain ⟨B, hB, h1⟩ := hn.exists_near
    exact mem_iUnion₂.2 ⟨B, hB, h1⟩
  obtain ⟨K, hK⟩ := h𝓑b B hB
  have hex : ∀ n, ∃ w, IsTwisted q w ∧ ((∃ w, IsTwisted q w ∧ r B n w) → r B n w) := fun n => by
    by_cases h : ∃ w, IsTwisted q w ∧ r B n w
    · exact h.imp fun w hw => ⟨hw.1, fun _ => hw.2⟩
    · exact ⟨1, fun g x => by simp [hq g], fun h' => absurd h' h⟩
  choose F hFt hF using hex
  replace hBn : ∀ᶠ n in l, r B n (F n) := hBn.mono hF
  have hD : ∀ m n, toForm (gaugeTransform e (F m) (A m) - gaugeTransform e (F n) (A n)) =
      toForm (gaugeTransform e (F m) (A m) - B) - toForm (gaugeTransform e (F n) (A n) - B) := by
    intro m n
    simp only [toForm_sub, sub_sub_sub_cancel_right]
  have hle : ∀ m, r B m (F m) → ∀ n, r B n (F n) → ∀ x ∈ U,
      ‖toForm (gaugeTransform e (F m) (A m) - gaugeTransform e (F n) (A n)) x‖ ≤ 2 * δ := by
    intro m hm n hn x hx
    rw [hD, two_mul]
    exact norm_sub_le_of_le (hm.1 x hx).2.2 (hn.1 x hx).2.2
  refine ⟨F, hUo, fun g x hx => hx.trans_eq (hτG g x).symm, hFt, hBn.mono fun n hn x hx =>
    ⟨(hn.1 x hx).1, (hn.1 x hx).2.1⟩, fun x hx => isTame_of_bounded (hUo.mem_nhds hx.1) (K := δ + K)
    (hBn.mono fun n hn y hy => ⟨(hn.1 y hy).1, (hn.1 y hy).2.1, fun i => ?_⟩),
    ⟨_, hBn, fun m hm n hn p hp => ?_⟩, ⟨_, hBn, fun m hm n hn D _ hDU => ⟨2 * δ, fun x hx =>
      hle m hm n hn x (hDU hx)⟩⟩, ∅, isCompact_empty, _, hBn, fun m hm n hn x hx => ?_⟩
  · have h1 := (PiLp.norm_apply_le (toForm (gaugeTransform e (F n) (A n) - B) y) i).trans
      (hn.1 y hy).2.2
    have h2 := norm_add_le_of_le h1 (hK i y hy)
    rwa [toForm_apply, Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at h2
  · have hm' : ∀ n, r B n (F n) → AEStronglyMeasurable (toForm (gaugeTransform e (F n) (A n) - B))
        ((frameVolume e).restrict U) := fun n hn =>
      ((continuousOn_toForm_gaugeTransform he hUo (fun x hx => ⟨(hn.1 x hx).1, (hn.1 x hx).2.1⟩)
        (hA n)).sub ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi (h𝓑c B hB))).continuousOn).aestronglyMeasurable hUo.measurableSet
    rw [hD, two_mul]
    refine (eLpNorm_sub_le (hm' m hm) (hm' n hn) ?_).trans (add_le_add (hm.2 p hp) (hn.2 p hp))
    rcases hp with rfl | rfl <;> norm_num
  · have h1 := hle m hm n hn x hx.1
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

end FurtherProofs.PropertyP
