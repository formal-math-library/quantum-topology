/-
The first piece as a side of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosureField

/-!
# The first piece as a side of the closed manifold

The height of a thin cut along a Seifert surface is continued over the closed manifold of the knot
by a negative constant on the torus part.

## Main results

* `FurtherProofs.PropertyP.exists_closedHeight`
* `FurtherProofs.PropertyP.isCompactSide_closedHeight`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The squared distance of the angle from `1` is at most four. -/
theorem cutGauge_le (hX : IsSurfaceExterior F τ E φ) {x : SphereThree} (hx : 0 ≤ E.height x) :
    Piece.cutGauge φ x ≤ 4 := by
  rw [Piece.cutGauge, Complex.normSq_eq_norm_sq]
  have h := (norm_sub_le (φ x) 1).trans_eq (by rw [hX.isSheet.norm_eq_one x hx, norm_one])
  nlinarith [norm_nonneg (φ x - 1)]

/-- **The height on the closed manifold.** It is that of the cut where the exterior is at least
`ε / 8` high, negative elsewhere, and constant next to the rest of the torus part. -/
theorem exists_closedHeight (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Closed T → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ x : exteriorInterior T, ε / 8 ≤ E.height x →
        h ((gluing T).inl x) = E.cutHeight φ ε x) ∧
      (∀ x : exteriorInterior T, E.height x < ε / 8 → h ((gluing T).inl x) ≤ -(ε / 2)) ∧
      ∀ p ∉ range (gluing T).inl, h =ᶠ[𝓝 p] fun _ => -ε := by
  set ι := (gluing T).inl
  have hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun x =>
    (gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) x
  have hι : Injective ι := (gluing T).inl_injective
  have hh := E.isCompactSide.contMDiff
  have hmem := mem_exteriorInterior_iff T hX hT
  have hκ : 0 < ε / 8 := by positivity
  let ρ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s / (ε / 8) - 1)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρ0 : ∀ s, s ≤ ε / 8 / 2 → ρ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hκ]; linarith)
  have hρ1 : ∀ s, ε / 8 ≤ s → ρ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hκ]; linarith)
  let f : exteriorInterior T → ℝ := fun x => ρ (E.height x) * E.height x
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    ((hρ.contMDiff.comp hh).mul hh).comp contMDiff_subtype_val
  have hK : IsCompact {x : exteriorInterior T | ε / 8 / 2 ≤ E.height x} := by
    rw [Subtype.isCompact_iff, show {x : exteriorInterior T | ε / 8 / 2 ≤ E.height x} =
      Subtype.val ⁻¹' {x | ε / 8 / 2 ≤ E.height x} from rfl, image_preimage_eq_of_subset]
    · exact (isClosed_le continuous_const hh.continuous).isCompact
    · rw [Subtype.range_coe_subtype]
      exact fun x (hx : ε / 8 / 2 ≤ E.height x) => (hmem x).2 (by linarith)
  have h0 : ∀ x ∉ {x : exteriorInterior T | ε / 8 / 2 ≤ E.height x}, f x = 0 := fun x hx => by
    simp only [f, hρ0 _ (not_le.1 hx).le, zero_mul]
  set H : Closed T → ℝ := extend ι f 0
  have hHι : ∀ x, H (ι x) = f x := fun x => hι.extend_apply _ _ x
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := Manifold.contMDiff_extend_zero hιd hι hf hK h0
  refine ⟨fun p => Piece.cutGauge (closedAngle T φ) p * H p - ε,
    ((Piece.contMDiff_cutGauge (contMDiff_closedAngle T hX hT)).mul hH).sub contMDiff_const,
    fun x hx => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · show Piece.cutGauge φ x * H (ι x) - ε = Piece.cutGauge φ x * E.height x - ε
    rw [hHι]
    simp only [f, hρ1 _ hx, one_mul]
  · have h1 := (hmem x).1 x.2
    have h2 : f x ≤ ε / 8 := by
      have h3 : ρ (E.height x) ≤ 1 := Real.smoothTransition.le_one _
      have h4 : 0 ≤ ρ (E.height x) := Real.smoothTransition.nonneg _
      simp only [f]
      nlinarith
    have h3 : 0 ≤ f x := mul_nonneg (Real.smoothTransition.nonneg _) h1.le
    have h4 := cutGauge_le hX h1.le
    have h5 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
    show Piece.cutGauge φ x * H (ι x) - ε ≤ _
    rw [hHι]
    nlinarith
  · filter_upwards [(hK.image hιd.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩] with y hy
    have : H y = 0 := by
      by_cases h : y ∈ range ι
      · obtain ⟨q, rfl⟩ := h
        rw [hHι]
        exact h0 q fun hq => hy ⟨q, hq, rfl⟩
      · exact extend_apply' _ _ _ h
    simp [this]

/-- The side of the continued height is compact and regular when that of the cut is. -/
theorem isCompactSide_closedHeight (hX : IsSurfaceExterior F τ E φ) {ε : ℝ} (hε : 0 < ε)
    (hc : Chartwise.IsCompactSide (E.cutHeight φ ε)) {h : Closed T → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hin : ∀ x : exteriorInterior T, ε / 8 ≤ E.height x →
      h ((gluing T).inl x) = E.cutHeight φ ε x)
    (hlow : ∀ x : exteriorInterior T, E.height x < ε / 8 → h ((gluing T).inl x) ≤ -(ε / 2))
    (hout : ∀ p ∉ range (gluing T).inl, h =ᶠ[𝓝 p] fun _ => -ε) :
    Chartwise.IsCompactSide h := by
  refine ⟨hh, fun p hp h0 => ?_, (isClosed_le continuous_const hh.continuous).isCompact⟩
  by_cases hr : p ∈ range (gluing T).inl
  · obtain ⟨x, rfl⟩ := hr
    have hx : ε / 8 < E.height x := by
      by_contra! hx
      rcases hx.lt_or_eq with h1 | h1
      · linarith [hlow x h1]
      · have h2 := hin x h1.ge
        have h3 := cutGauge_le hX (x := x) (by linarith)
        have h4 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
        rw [hp, Piece.cutHeight, h1] at h2
        nlinarith
    have hxc : E.cutHeight φ ε x = 0 := (hin x hx.le).symm.trans hp
    refine hc.regular x hxc ?_
    have h1 : h ∘ (gluing T).inl =ᶠ[𝓝 x] fun y : exteriorInterior T => E.cutHeight φ ε y := by
      filter_upwards [((E.isCompactSide.contMDiff.continuous.comp
        continuous_subtype_val).continuousAt.eventually_const_lt hx)] with y hy
      exact hin y hy.le
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : exteriorInterior T => E.cutHeight φ ε y) x = 0 := by
      rw [← h1.mfderiv_eq, mfderiv_comp x (hh.mdifferentiableAt (by simp))
        (((gluing T).contMDiff_inl (isSmooth_gluing T) x).mdifferentiableAt (by simp)), h0]
      exact ContinuousLinearMap.zero_comp _
    have h3 := mfderiv_comp x (hc.contMDiff.mdifferentiableAt (by simp) (x := (x : SphereThree)))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h3
    exact (show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (E.cutHeight φ ε) x = _ from h3.symm).trans h2
  · have := (hout p hr).self_of_nhds
    simp only [hp] at this
    linarith

end FurtherProofs.PropertyP

end
