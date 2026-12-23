/-
Pushing framed links along the axis of a tube.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherNotions.FlatCrossing.Ambient

/-!
# Pushing framed links along a tube

An isotopy in a tube pushes the points over a compact part of the plane that lie above one height
beyond another height.

## Main results

* `FurtherNotions.FlatCrossing.exists_push`
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- A point of an open set of the line that contains an interval is moved from one end of the
interval to the other by a family of increasing maps supported in the set. -/
theorem exists_isSupportedFamily_strictMono {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (h : Icc a b ⊆ U) :
    ∃ Φ : ℝ → ℝ → ℝ, Manifold.IsSupportedFamily U Φ ∧ Φ 1 a = b ∧ StrictMono (Φ 1) := by
  have hC : Icc a b ⊆ connectedComponentIn U a :=
    isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.2 hab) h
  obtain ⟨Φ, hΦ, hΦab⟩ := Manifold.exists_isSupportedFamily_apply_eq hU.connectedComponentIn
    isPreconnected_connectedComponentIn (hC (left_mem_Icc.2 hab)) (hC (right_mem_Icc.2 hab))
  refine ⟨Φ, hΦ.mono (connectedComponentIn_subset U a), hΦab,
    ((hΦ.contDiff 1).continuous.strictMono_of_inj (hΦ.bijective 1).1).resolve_right fun h => ?_⟩
  obtain ⟨-, -, -, C, hC, -, hid⟩ := hΦ
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hfix : ∀ x, R < x → Φ 1 x = x := fun x hx => hid 1 x fun hxC => by
    have := hR hxC
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (le_abs_self x).not_gt (this.trans_lt hx)
  have := h (show R + 1 < R + 2 by linarith)
  rw [hfix _ (by linarith), hfix _ (by linarith)] at this
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Pushing along a tube.**  Over a compact part `K` of the plane, the points above the height `a`
are pushed beyond the height `b` by an isotopy in the tube. -/
theorem exists_push [T2Space M] {O : Set (ℂ × ℝ)} (hO : IsOpen O) {T : ℂ × ℝ → M}
    (hT : IsTubes I O fun _ : Unit => T) {K : Set ℂ} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    (hKO : K ×ˢ Icc a b ⊆ O) :
    ∃ (C : Set (ℂ × ℝ)) (G : M ≃ₘ^∞⟮I, I⟯ M), IsCompact C ∧ C ⊆ O ∧ (∀ x ∉ T '' C, G x = x) ∧
      (∀ v ∈ K, ∀ z, a ≤ z → (v, z) ∈ O → ∃ z', b ≤ z' ∧ G (T (v, z)) = T (v, z')) ∧
      ∀ L L' : FramedLink I M, (L' : Set M) = G '' (L : Set M) → MovesIn (T '' C) L L' := by
  obtain ⟨V, U, hV, hU, hKV, habU, hVU⟩ := generalized_tube_lemma hK isCompact_Icc hO hKO
  obtain ⟨Φ, hΦ, hΦab, hΦm⟩ := exists_isSupportedFamily_strictMono hU hab habU
  obtain ⟨β, hβ, -, hβ1, C', hC', hC'V, hβ0⟩ := Manifold.exists_contDiff_eq_one_near hK hV hKV
  have hΘ := (hΦ.fibre_snd hβ hC' hC'V hβ0).mono hVU
  obtain ⟨ψ, hψ, hoff, hon⟩ := hΘ.exists_isFixingIsotopy hO (hT.isLocalDiffeomorphAt ())
    (hT.injOn ()) fun q hq => hT.isInteriorPoint () hq
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hΘ
  have hfix : ∀ t, ∀ x ∉ T '' C, ψ t x = x := fun t x hx => by
    by_cases hxO : x ∈ T '' O
    · obtain ⟨q, hq, rfl⟩ := hxO
      exact (hon t q hq).trans (congrArg T (hid t q fun h => hx (mem_image_of_mem _ h)))
    · exact hoff t x hxO
  refine ⟨C, ψ 1, hC, hCO, hfix 1, fun v hv z hz hvz => ⟨Φ 1 z, hΦab ▸ hΦm.monotone hz, ?_⟩,
    fun L L' => movesIn_of_isFixingIsotopy hψ hfix⟩
  rw [hon 1 _ hvz]
  simp only [hβ1.self_of_nhdsSet v hv, mul_one]

end FurtherNotions.FlatCrossing
