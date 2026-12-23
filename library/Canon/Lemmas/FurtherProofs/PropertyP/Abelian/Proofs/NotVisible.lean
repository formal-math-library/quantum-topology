/-
Fibres which are not visible since the flat connections are abelian.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Block
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Proofs.Count
import Canon.Lemmas.FurtherProofs.PropertyP.End.NotVisible
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.RootCover
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CoverComponents

/-!
# Fibres in manifolds with abelian flat connections

If the flat connections on the covering of two functions, the first of them constant, are abelian,
then no fibre of positive complexity is visible.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.not_isVisible_one`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open InstantonFloer.Closed (Form OrientedFrame chernSimons starCurvature)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] {E u : N → ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {R : RootData (Fin 2) N}
  [MeasurableSpace R.Cover] [BorelSpace R.Cover] {o : Manifold.Orientation (𝓡 3) R.Cover}
  {e : OrientedFrame o} {n : Counting} {c : TwistedSpace → ℝ} {α : ℝ} {x₀ : R.Cover}

/-- **Fibres are not visible** if the flat connections on the covering are abelian. -/
theorem CountsSolutions.not_isVisible_one (hn : CountsSolutions n c) (hi : IsInvariant n)
    (hα : 0 < α * complexity E) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {v : N → ℍ[ℝ]} (hv : IsNormalField f E v) (h0 : R.toFun 0 = 1) (hu : IsCircleMap u)
    (he : e.toFun = R.liftFrame f) (hx₀ : R.root 0 x₀ = 1)
    (hOc : IsClopen {p : R.Cover | R.root 0 p = 1})
    (hO : IsPreconnected (angleCover {p : R.Cover | R.root 0 p = 1}
      ![fun p => u (R.proj p), R.root 1, fun p => E (R.proj p)] x₀))
    (hlev : ∀ B, IsConnection (𝓡 3) pairTwist B → (∀ x i, starCurvature e B i x = 0) →
      ∃ k : ℤ, chernSimons e B = 4 * k)
    (hab : ∀ A, IsConnection (𝓡 3) pairTwist A → (∀ x i, starCurvature e A i x = 0) →
      ∃ (B : Form R.Cover) (t : Fin 3 → ℝ), IsConnection (𝓡 3) pairTwist B ∧
        IsGaugeEquivalent e.toFun pairTwist A B ∧
          IsAbelianOn e.toFun {p : R.Cover | R.root 0 p = 1}
            ![fun p => u (R.proj p), R.root 1, fun p => E (R.proj p)] x₀ B t) :
    ¬ IsVisible n α N 1 (R.toFun 1) E := by
  rintro ⟨_, _, _, H, hV⟩
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ := hV f hf v hv
  obtain ⟨Ψ, hΨ, hpos, hΨj, hΨs⟩ := hj.exists_isCylinderMap H (R := R) h0 rfl
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) R.Cover
  have hE : IsCircleMap E := (H.hole _ List.mem_cons_self).2
  have ht : IsTwist e.toFun pairTwist := he ▸ R.isTwist f
  set c' : Fin 3 → R.Cover → ℂ := ![fun p => u (R.proj p), R.root 1, fun p => E (R.proj p)]
  have h0' : ∀ p, R.root 0 p = 1 ∨ R.root 0 p = -1 := fun p =>
    sq_eq_one_iff.1 ((RootData.root_sq 0 p).trans (congrFun h0 _))
  obtain ⟨W, ε, hε, hW⟩ := exists_blockWeights (c := c') e.isFrame ht (fun i => by
      fin_cases i
      exacts [hu.contMDiff.comp RootData.contMDiff_proj, RootData.contMDiff_root H.right.contMDiff,
        hE.contMDiff.comp RootData.contMDiff_proj]) (fun i => by
      fin_cases i
      exacts [fun p => hu.norm_eq_one _, fun p => (pow_eq_one_iff_of_nonneg (norm_nonneg _)
        two_ne_zero).1 ((norm_pow _ _).symm.trans ((congrArg norm (RootData.root_sq 1 p)).trans
          (H.right.norm_eq_one _))),
        fun p => hE.norm_eq_one _])
    hx₀ hOc hO (g := ![-1, 1]) (fun p => by
      show R.root 0 _ = 1 ↔ ¬ R.root 0 p = 1
      rcases h0' p with h | h <;> norm_num [h]) fun p => ⟨rfl, by
      show R.root 1 _ ^ 2 = R.root 1 p ^ 2
      simp, rfl⟩
  have hval : ∀ (F : {E : N → ℂ // IsCircleMap E}) (p : ℝ × R.Cover), p.1 ∈ Ioo (0 : ℝ) 1 →
      (H.angle hf hj F).1 (Ψ p) = F.1 (R.proj p.2) := fun F p hp => by
    obtain ⟨z, hz, hzb⟩ := hΨj p hp
    show Function.extend j (fun x => F.1 ((H.cylinder hf).base x).2) 0 _ = _
    rw [hz, hj.isPart.injective.extend_apply, hzb]
  let V : Fin 3 → {E : N → ℂ // IsCircleMap E} :=
    ![⟨_, hu.pow 2⟩, ⟨_, H.right⟩, ⟨_, (hu.pow 2).mul H.right⟩]
  have hW' : ∀ β, IsConnection (𝓡 3) pairTwist β → (∀ i k y, curvature e.isFrame β i k y = 0) →
      ∀ A : Fin 3 → Form R.Cover, (∀ j, IsConnection (𝓡 3) pairTwist (A j) ∧
        ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∀ i y,
          ‖gaugeTransform e.toFun u (A j) i y - β i y‖ ≤ ε) →
      ∀ (z : Fin 3 → ℂ) (x : Fin 3 → R.Cover), (∀ j, z j ^ 4 = blockMap c' j (x j) ∧
        1 / 2 ≤ ‖E (R.proj (x j)) - 1‖) → ∃ j, (W j).sum pairTwist (A j) (z j) (x j) ≠ 0 := by
    intro β hβ hβ0 A hA
    obtain ⟨_, t, hB, ⟨w, hw, rfl⟩, hBt⟩ := hab β hβ fun x i => hβ0 _ _ x
    refine hW _ t hB hBt A fun j => ⟨(hA j).1, ?_⟩
    obtain ⟨u, hu, hA'⟩ := (hA j).2
    refine ⟨u * w, mul_mem hu hw, fun i y => (le_of_eq ?_).trans (hA' i y)⟩
    rw [gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hu)]
    have h1 : gaugeTransform e.toFun w (gaugeTransform e.toFun u (A j)) i y -
        gaugeTransform e.toFun w β i y =
          (w y)⁻¹ * (gaugeTransform e.toFun u (A j) i y - β i y) * w y := by
      simp only [gaugeTransform, mul_sub, sub_mul]
      abel
    rw [h1, norm_mul, norm_mul, norm_inv, hw.2.1, inv_one, one_mul, mul_one]
  have hS : ∀ p : ℝ × R.Cover, p.1 ∈ Ioo (0 : ℝ) 1 →
      Ψ p ∈ ((H.slab hf).map hj.isPart).region := fun p hp => by
    obtain ⟨z, hz, hzb⟩ := hΨj p hp
    refine ⟨z, ?_, hz.symm⟩
    show ((H.cylinder hf).base z).1 ∈ Ioo (-1 : ℝ) 0
    rw [hzb]
    constructor <;> linarith [hp.1, hp.2]
  have hV : ∀ r, ∀ p : ℝ × R.Cover, p.1 ∈ Ioo (0 : ℝ) 1 →
      (H.angle hf hj (V r)).1 (Ψ p) = blockMap c' r p.2 := fun r p hp => by
    rw [hval _ p hp]
    fin_cases r
    · rfl
    · exact (RootData.root_sq 1 _).symm
    · show u _ ^ 2 * R.toFun 1 _ = (u _ * R.root 1 _) ^ 2
      rw [mul_pow, RootData.root_sq]
  obtain ⟨m, hm⟩ := hn.eq_zero_of_blocks hi ht (fun g y => RootData.eq_one_of_smul_eq)
    R.isQuotientCoveringMap_proj.exists_smul_mem_connectedComponent
    (fun B hB hB0 => hlev B hB fun x i => hB0 _ _ x) hε (E₀ := fun p => E (R.proj p)) hW'
    hX hΨ (he ▸ hpos) hS hΨs
    (H.angle hf hj ⟨E, hE⟩) _ (hval ⟨E, hE⟩) hV hl fun p hp =>
      (hlj p hp).mono_right (image_subset_range _ _)
  obtain ⟨k, hk, hk0⟩ := hg.exists_ne_zero (by linarith) m
  refine hk0 (Int.cast_eq_zero.2 ?_)
  rw [IsStack.number, List.map_replicate]
  exact hm k hk

end FurtherProofs.PropertyP
