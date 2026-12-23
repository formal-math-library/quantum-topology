/-
The necks of a tight pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EndLayer
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ThinNecks

/-!
# The necks of a tight pair

A thin child along the sheet of the levels between lies in one layer, and there the layer sheet is a
sheet of necks in the class of the first sheet.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_necks`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- On a connected set a function without values at a whole number and a half is near one whole
number. -/
private theorem exists_forall_abs_sub_lt {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {W : X → ℝ} (hW : ContinuousOn W S) {x : X} (hx : x ∈ S)
    (h : ∀ y ∈ S, ∀ i : ℤ, W y ≠ i + 1 / 2) : ∃ i : ℤ, ∀ y ∈ S, |W y - i| < 1 / 2 := by
  refine ⟨round (W x), fun y hy => not_le.1 fun hle => ?_⟩
  obtain ⟨z, hz, hz1⟩ := hS.intermediate_value hx hy (hW.sub continuousOn_const).abs
    ⟨abs_sub_round (W x), hle⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 (show |W z - round (W x)| = 1 / 2 from hz1)
    with h1 | h1
  · exact h z hz (round (W x)) (by linarith)
  · exact h z hz (round (W x) - 1) (by push_cast; linarith)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {δ : ℝ}
  {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

/-- **The necks of a tight pair.**  In the thin children along the sheet of the levels between the
class of the first sheet is that of a sheet of necks. -/
theorem IsTightPair.exists_necks (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hs : P.sutures.Nonempty) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P',
      P.IsChildOfWidth (levelMap fun x => levelClip (k + l) (levelFun w v φ ψ x)) ε P' →
      ∃ (σ : N → ℂ) (θ : N → ℝ), P'.IsSheet σ ∧ ContinuousOn θ P'.side ∧
        (∀ x ∈ P'.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧
        ∀ x ∈ P'.sheet σ, IsNeck P' (connectedComponentIn (P'.sheet σ) x) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation oN
  obtain ⟨w₁, hw₁, hL⟩ := h.exists_isLayerSheet oN hP hs
  obtain ⟨w₂, hw₂, hF⟩ := h.mem_filledBand_of_isParallelToFilled hN
  obtain ⟨w₃, hw₃, hpath⟩ := h.exists_isLevelPath
  obtain ⟨w₄, hw₄, hlev⟩ := h.exists_levels
  refine ⟨min (min w₁ w₂) (min (min w₃ w₄) (1 / 4)), by positivity, fun w hw => ?_⟩
  obtain ⟨hw0, hw⟩ := hw
  simp only [lt_min_iff] at hw
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hw
  set W : N → ℝ := fun x => levelClip (k + l) (levelFun w v φ ψ x) with hWdef
  have hU := h.isLiftedPair.contMDiff_levelFun hw0 h5.le
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W := (contDiff_levelClip _).contMDiff.comp hU
  have ht : P.AreLevelsTransversal W :=
    areLevelsTransversal_levelClip (hlev w ⟨hw0, h4⟩).1 hU.continuous
  obtain ⟨Φ, u, hΦ⟩ := hpath w ⟨hw0, h3⟩
  have h0 : ∀ x ∈ P.sutures, levelMap W x ≠ 1 := fun x hx hx1 => h.notMem_Ioo_of_suture hx (by
    have := hΦ.mem_Ioo_of_rim 0 x ⟨hx.1, by rw [hΦ.zero_eq]; exact hx1⟩
    exact_mod_cast this)
  choose! σ θ hθ hσ hσW using hL w ⟨hw0, h1⟩ W hWdef (hF w ⟨hw0, h2⟩)
  filter_upwards [(eventually_all_finite (finite_Icc (0 : ℤ) (k + l))).2 fun i hi =>
    (hσW i hi).eventually_isNeck hN hW ht h0] with ε hε P' hc
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  have hx₀' : x₀ ∈ P'.side := hside ▸ mem_connectedComponentIn hx₀
  have hsub : P'.side ⊆ P.side := fun x hx =>
    show 0 ≤ P.height x from le_of_lt (hc.side_subset hx).1
  -- the child lies in one layer
  obtain ⟨i, hi⟩ := exists_forall_abs_sub_lt (hside ▸ isPreconnected_connectedComponentIn)
    hW.continuous.continuousOn hx₀' fun y hy i hyi =>
      (hc.side_subset hy).2 ⟨hsub hy, levelMap_eq_one_iff.2 ⟨i, hyi⟩⟩
  have hik : i ∈ Icc (0 : ℤ) (k + l) := by
    obtain ⟨h6, h7⟩ := levelClip_mem_Icc (k + l) (levelFun w v φ ψ x₀)
    obtain ⟨h8, h9⟩ := abs_lt.1 (hi x₀ hx₀')
    have h10 : ((-1 : ℤ) : ℝ) < i := by push_cast; linarith
    have h11 : (i : ℝ) < ((k + l : ℕ) + 1 : ℤ) := by push_cast at h7 ⊢; linarith
    have h12 := Int.cast_lt.1 h10
    have h13 := Int.cast_lt.1 h11
    rw [mem_Icc]
    omega
  obtain ⟨hsheet, hneck⟩ := hε i hik P' hc fun y hy => (hi y hy).le
  exact ⟨σ i, θ i, hsheet, (hθ i hik).mono hsub, fun x hx => hσ i hik x (hsub hx), hneck⟩

end FurtherTheorems.ZeroSurgery

end
