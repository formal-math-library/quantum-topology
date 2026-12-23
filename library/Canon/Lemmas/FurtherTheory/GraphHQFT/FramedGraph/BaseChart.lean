/-
Coordinates at the base of a coupon.
-/
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.CouponBoxes
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.EndPush

/-!
# Coordinates at the base of a coupon

The coordinates around a coupon are turned, so that the coupon is on one side of the first axis.

## Main definitions and results

* `FurtherTheory.GraphHQFT.FramedGraph.IsBaseChart`: such coordinates.
* `FurtherTheory.GraphHQFT.FramedGraph.HasBoxes.exists_isBaseChart`: their existence.
* `FurtherTheory.GraphHQFT.FramedGraph.IsBaseChart.exists_lift`: curves in these coordinates.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ}
  {F : κ → ℝ × ℝ × ℝ → W.W}

variable (Ω) in
/-- The map `E` is a system of coordinates on `U` in which the coupon `c` is the square on one side
of the first axis and the framing points along the third one. -/
structure IsBaseChart (c : κ) (E : ℝ × ℝ × ℝ → W.W) (U : Set (ℝ × ℝ × ℝ)) : Prop where
  isOpen : IsOpen U
  baseSquare_subset : baseSquare ⊆ U
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ E
  injOn : InjOn E U
  isLocalDiffeomorphAt : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ E p
  notMem_boundary : ∀ p ∈ U, E p ∉ (𝓡∂ (2 + 1)).boundary W.W
  image : E '' baseSquare = Ω.coupon c '' couponSquare
  framing : ∀ p, chartCoords (spaceVelocity E p (0, 0, 1)) = chartCoords (Ω.framing (E p))

/-- The coordinates of a coupon, seen from its base `top`. -/
def fromBase (top : Bool) :
    (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun p := (p.1, if top then 1 + p.2.1 else -p.2.1, p.2.2)
  invFun p := (p.1, if top then p.2.1 - 1 else -p.2.1, p.2.2)
  left_inv p := by cases top <;> simp
  right_inv p := by cases top <;> simp
  contMDiff_toFun := ContDiff.contMDiff (by cases top <;> simp <;> fun_prop)
  contMDiff_invFun := ContDiff.contMDiff (by cases top <;> simp <;> fun_prop)

theorem mem_baseSquare_iff {top : Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ baseSquare ↔ fromBase top p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := by
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  cases top
  · exact and_comm.trans (and_congr neg_nonneg.symm neg_le)
  · exact and_congr neg_le_iff_add_nonneg' (add_le_iff_nonpos_right 1).symm

/-- Coordinates around a coupon give coordinates at each base. -/
theorem HasBoxes.exists_isBaseChart (hF : Ω.HasBoxes F) (c : κ) (top : Bool) :
    ∃ U, Ω.IsBaseChart c (F c ∘ fromBase top) U := by
  obtain ⟨U, hU, hsU, hi, hb⟩ := hF.exists_injOn c
  refine ⟨fromBase top ⁻¹' U, hU.preimage (fromBase top).continuous,
    fun p hp => hsU (mem_baseSquare_iff.1 hp), (hF.contMDiff c).comp (fromBase top).contMDiff,
    fun p hp q hq he => (fromBase top).injective (hi hp hq he),
    fun p hp => ((fromBase top).isLocalDiffeomorph p).comp (𝓡∂ (2 + 1)) W.W
      (isLocalDiffeomorphAt_of_isPositiveFrame (hF.contMDiff c) (hb _ hp).2),
    fun p hp => (hb _ hp).1, ?_, fun p => ?_⟩
  · ext x
    refine ⟨fun ⟨p, hp, h⟩ => ?_, fun ⟨q, hq, h⟩ => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_baseSquare_iff (top := top).1 hp
      refine ⟨((fromBase top p).1, (fromBase top p).2.1), ⟨h₁, h₂⟩, ?_⟩
      rw [← hF.apply_zero c _ ⟨h₁, h₂⟩, ← h, ← mem_singleton_iff.1 h₃]
      rfl
    · refine ⟨(fromBase top).symm (q.1, q.2, 0), (mem_baseSquare_iff (top := top)).2 ?_, ?_⟩
      · rw [(fromBase top).apply_symm_apply]
        exact ⟨hq.1, hq.2, rfl⟩
      · rw [Function.comp_apply, (fromBase top).apply_symm_apply, hF.apply_zero c q hq, h]
  · have h₁ : HasFDerivAt (fun z : ℝ => (p.1, p.2.1, z))
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) p.2.2 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have h₂ := ((((hF.contMDiff c).comp (fromBase top).contMDiff).mdifferentiable (by simp)
      p).hasMFDerivAt).comp p.2.2 h₁.hasMFDerivAt
    have h₃ := hF.isMIntegralCurve c (fromBase top p).1 (fromBase top p).2.1 p.2.2
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
      (hasMFDerivAt_unique h₂ h₃)).trans (one_smul ℝ _)

/-- A curve that starts at a point with coordinates is smooth in the coordinates near the
beginning. -/
theorem IsBaseChart.exists_lift {c : κ} {E : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)}
    (hE : Ω.IsBaseChart c E U) {γ : ℝ → W.W}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ γ (Icc 0 1)) {p : ℝ × ℝ × ℝ} (hp : p ∈ U)
    (h₀ : γ 0 = E p) :
    ∃ a : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ a ∧ a 0 = p ∧ ∀ᶠ τ in 𝓝[≥] 0, γ τ = E (a τ) := by
  obtain ⟨Φ, hpΦ, hΦ⟩ := hE.isLocalDiffeomorphAt p hp
  have hc : ContinuousWithinAt γ (Icc 0 1) 0 := hγ.continuousOn 0 (left_mem_Icc.2 zero_le_one)
  have ht : ∀ᶠ τ in 𝓝[≥] (0 : ℝ), γ τ ∈ Φ.target := by
    rw [← nhdsWithin_Icc_eq_nhdsGE (zero_lt_one' ℝ)]
    exact hc.eventually_mem (Φ.open_target.mem_nhds (by
      rw [h₀, hΦ hpΦ]; exact Φ.map_source hpΦ))
  obtain ⟨η, hη : 0 < η, hη'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (ht.and (Icc_mem_nhdsGE (zero_lt_one' ℝ)))
  have hs : ContDiffOn ℝ ∞ (Φ.symm ∘ γ) (Icc 0 η) := contMDiffOn_iff_contDiffOn.1
    (Φ.contMDiffOn_invFun.comp (hγ.mono fun τ hτ => (hη' hτ).2) fun τ hτ => (hη' hτ).1)
  obtain ⟨a₁, h₁, h₁'⟩ := Skein.KRel.exists_contDiff_extension_Icc hη hs.fst
  obtain ⟨a₂, h₂, h₂'⟩ := Skein.KRel.exists_contDiff_extension_Icc hη hs.snd.fst
  obtain ⟨a₃, h₃, h₃'⟩ := Skein.KRel.exists_contDiff_extension_Icc hη hs.snd.snd
  have ha : ∀ τ ∈ Icc 0 η, (a₁ τ, a₂ τ, a₃ τ) = Φ.symm (γ τ) := fun τ hτ =>
    Prod.ext (h₁' τ hτ) (Prod.ext (h₂' τ hτ) (h₃' τ hτ))
  refine ⟨fun τ => (a₁ τ, a₂ τ, a₃ τ), h₁.prodMk (h₂.prodMk h₃), ?_, ?_⟩
  · refine (ha 0 ⟨le_rfl, hη.le⟩).trans ?_
    rw [h₀, hΦ hpΦ]
    exact Φ.left_inv hpΦ
  · filter_upwards [Icc_mem_nhdsGE hη] with τ hτ
    have h₄ : Φ.symm (γ τ) ∈ Φ.source := Φ.map_target (hη' hτ).1
    rw [ha τ hτ, hΦ h₄]
    exact (Φ.right_inv (hη' hτ).1).symm

end FurtherTheory.GraphHQFT.FramedGraph
