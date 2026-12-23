/-
The labels of the crossings of a framed diagram whose upper circles move.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.MovingRotation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.BlockLabel
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StripRotation

/-!
# Labels of crossings along moving circles

The upper circles of a framed diagram move on the Heegaard surface, off the zeros of the combing,
and the lower ones stay. In a stable block of common points the rotations of both families are
continuous functions, and their difference is an angle from the lower to the upper circle. So the
exponents of the antipode are labels of the blocks, and those of the tilt depend on the block alone.

## Main results

* `StableBlocks.exists_turn_label`: the labels.
-/

open Set Function Module Filter Canon Canon.CodeValue Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
  {ι : T → M} {m m' : ℕ} {f : Fin m → ℝ × ℝ → T} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : P → Fin m' → SimpleClosedCurve (𝓡 2) T} {U : Set P} {c : Fin m → ℝ}
  {u : Fin m' → ℝ} {K : Type}

namespace StableBlocks

variable {S : StableBlocks f b U c u K}

/-- The place of a point of the upper curve of a block in the band. -/
noncomputable def place (S : StableBlocks f b U c u K) (k : K) (x : P × ℝ) : ℝ × ℝ :=
  (S.angle x.1 k x.2, S.height x.1 k x.2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The place lies over the inner part of the period. -/
theorem place_mem {p : P} (hp : p ∈ U) {k : K} {t : ℝ} (ht : t ∈ Icc (S.left k) (S.right k)) :
    S.place k (p, t) ∈ Ioo (c (S.lower k)) (c (S.lower k) + 1) ×ˢ (univ : Set ℝ) :=
  have h := (S.mem p hp k t ht).2
  ⟨⟨(S.le_low k).trans_lt h.1, h.2.trans_le (S.high_le k)⟩, mem_univ _⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The point of the band at this place. -/
theorem apply_place (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)) {p : P} {k : K} {t : ℝ}
    (ht : b p (S.upper k) t ∈ range (f (S.lower k))) :
    f (S.lower k) (S.place k (p, t)) = b p (S.upper k) t :=
  apply_bandAngle_bandHeight (hf _) _ ht

/-- The place depends smoothly on the member of the family and the point of the curve. -/
theorem contDiffAt_place [IsManifold (𝓡 2) ∞ T] (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hb : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun z : P × ℝ => b z.1 i z.2) {p : P} (hp : p ∈ U)
    {k : K} {t : ℝ} (ht : t ∈ Icc (S.left k) (S.right k)) :
    ContDiffAt ℝ ∞ (S.place k) (p, t) := by
  have h := S.mem p hp k t ht
  exact (contDiffAt_bandAngle_comp (hf _) (hb _ (p, t)) h.1
    ((S.le_low k).trans_lt h.2.1).ne').prodMk (contDiffAt_bandHeight_comp (hf _) (hb _ (p, t)) h.1)

end StableBlocks

/-- An angle is half an integer only for horizontal vectors. -/
theorem two_mul_ne_of_isAngle {x y a : ℝ} (h : IsAngle x y a) (hy : y ≠ 0) (z : ℤ) : 2 * a ≠ z := by
  intro ha
  obtain ⟨ρ, hρ, -, h2⟩ := h.exists_pos_mul
  refine hy ?_
  rw [h2, show 2 * π * a = z * π by rw [← ha]; ring, Real.sin_int_mul_pi, mul_zero]

variable {α : Fin m → Circle → M} {β : P → Fin m' → Circle → M} {σ : ℝ} {θl ψl₀ : Fin m → ℝ}
  {ϑl ψl : Fin m → ℝ → ℝ} {θu ψu₀ : Fin m' → ℝ} {Ω Ψ : Fin m' → P × ℝ → ℝ}

/-- **The labels of the crossings along moving upper circles.** The rotations `Ω` and twists `Ψ` of
the upper circles are continuous functions for all members of the family. Then the exponents of the
antipode are labels of the blocks, and the exponents of the tilt depend on the block alone. -/
theorem StableBlocks.exists_turn_label [IsManifold (𝓡 2) ∞ T] (S : StableBlocks f b U c u K)
    (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hι : ContMDiff (𝓡 2) I ∞ ι)
    (hιi : ∀ x, Injective (mfderiv (𝓡 2) I ι x)) (h0 : ∀ x, h (ι x) = 0)
    (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hb : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun z : P × ℝ => b z.1 i z.2)
    (hU : IsPreconnected U) {p₀ : P} (hp₀ : p₀ ∈ U)
    (hα : ∀ j (τ : ℝ), α j (Circle.exp τ) = ι (f j (c j + τ / (2 * π), 0)))
    (hβ : ∀ p i (τ : ℝ), β p i (Circle.exp τ) = ι (b p i (u i + τ / (2 * π))))
    (hz : ∀ j, ∀ x ∈ Ioo (c j) (c j + 1) ×ˢ (univ : Set ℝ), ¬IsCombingZero F h (ι (f j x)))
    (hl : ∀ j, IsCircleRotation F h (α j) σ (ϑl j) (ψl j) (θl j) (ψl₀ j))
    (hΩ : ∀ i, ContinuousOn (Ω i) (U ×ˢ Ioo 0 (2 * π)))
    (hΨ : ∀ i, ContinuousOn (Ψ i) (U ×ˢ Ioo 0 (2 * π)))
    (hu : ∀ i, ∀ p ∈ U, IsCircleRotation F h (β p i) 1 (fun τ => Ω i (p, τ)) (fun τ => Ψ i (p, τ))
      (θu i) (ψu₀ i)) :
    ∃ (lab : K → Bool → ℤ) (tilt : K → ℤ), S.IsBlockLabel lab ∧
      ∀ k, ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), S.height p k t = 0 →
        deriv (S.height p k) t ≠ 0 →
        (∀ z : ℤ, 2 * (ϑl (S.lower k) (2 * π * (S.angle p k t - c (S.lower k))) -
          Ω (S.upper k) (p, 2 * π * (t - u (S.upper k)))) ≠ z) ∧
        ⌊2 * (ϑl (S.lower k) (2 * π * (S.angle p k t - c (S.lower k))) -
          Ω (S.upper k) (p, 2 * π * (t - u (S.upper k))))⌋ + 1 =
            lab k (decide (0 < deriv (S.height p k) t)) ∧
        Ψ (S.upper k) (p, 2 * π * (t - u (S.upper k))) -
          ψl (S.lower k) (2 * π * (S.angle p k t - c (S.lower k))) = tilt k := by
  have h2π := Real.two_pi_pos
  let Q : Fin m → ℝ × ℝ → M := fun j x => ι (f j x)
  have hQ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Q j) := fun j => hι.comp (hf j).contMDiff
  have hQi : ∀ j x, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Q j) x) := fun j x => by
    rw [show Q j = ι ∘ f j from rfl, mfderiv_comp x (hι.mdifferentiableAt (by simp))
      ((hf j).contMDiff.mdifferentiableAt (by simp))]
    exact (hιi _).comp ((hf j).bijective_mfderiv x).1
  choose Λ Ψl hΛ hΨl hΛe hΛa using fun j => exists_strip_rotation hF hh (hQ j) (fun x => h0 _)
    (hQi j) (hα j) (hz j) (hl j)
  choose κ hκ using fun j => exists_pos_mul_im_bandSlope hF hh (hQ j) (fun x => h0 _) (hQi j)
    (isPreconnected_Ioo.prod isPreconnected_univ) (hz j)
  -- the parameter on the upper circle
  have hτ : ∀ k, ∀ t ∈ Icc (S.left k) (S.right k), 2 * π * (t - u (S.upper k)) ∈ Ioo 0 (2 * π) :=
    fun k t ht => ⟨mul_pos h2π (by linarith [S.lt_left k, ht.1]), by
      nlinarith [S.right_lt k, ht.2]⟩
  have hpl : ∀ k, ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), f (S.lower k) (S.place k (p, t)) =
      b p (S.upper k) t := fun k p hp t ht => S.apply_place hf (S.mem p hp k t ht).1
  have hpt : ∀ k p (t : ℝ), β p (S.upper k) (Circle.exp (2 * π * (t - u (S.upper k)))) =
      ι (b p (S.upper k) t) := fun k p t => by
    rw [hβ, mul_div_cancel_left₀ _ h2π.ne', add_sub_cancel]
  have hcont : ∀ k, ContinuousOn (S.place k) (U ×ˢ Icc (S.left k) (S.right k)) := fun k x hx =>
    (S.contDiffAt_place hf hb hx.1 hx.2).continuousAt.continuousWithinAt
  have hpar : ∀ k, ContinuousOn (fun x : P × ℝ => (x.1, 2 * π * (x.2 - u (S.upper k))))
      (U ×ˢ Icc (S.left k) (S.right k)) := fun k => by fun_prop
  have hconn : ∀ k, IsPreconnected (U ×ˢ Icc (S.left k) (S.right k)) := fun k =>
    hU.prod isPreconnected_Icc
  -- the angle from the lower to the upper circle
  let D : K → P → ℝ → ℝ := fun k p t =>
    Ω (S.upper k) (p, 2 * π * (t - u (S.upper k))) - Λ (S.lower k) (S.place k (p, t))
  have hD : ∀ k, ContinuousOn (fun w : P × ℝ => D k w.1 w.2) (U ×ˢ Icc (S.left k) (S.right k)) :=
    fun k => ((hΩ _).comp (hpar k) fun x hx => ⟨hx.1, hτ k x.2 hx.2⟩).sub
      ((hΛ _).comp (hcont k) fun x hx => S.place_mem hx.1 hx.2)
  have hrel : ∀ k, ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), ∃ b₁ b₂, 0 < κ (S.lower k) * b₂ ∧
      IsAngle (deriv (S.angle p k) t + deriv (S.height p k) t * b₁) (deriv (S.height p k) t * b₂)
        (D k p t) := by
    intro k p hp t ht
    have hmem := S.place_mem hp ht
    refine ⟨(bandSlope F h (Q (S.lower k)) (S.place k (p, t))).re,
      (bandSlope F h (Q (S.lower k)) (S.place k (p, t))).im, hκ (S.lower k) _ hmem, ?_⟩
    set τ := 2 * π * (t - u (S.upper k)) with hτdef
    have hinv : ∀ s : ℝ, u (S.upper k) + s / (2 * π) = t + (s - τ) / (2 * π) := fun s => by
      rw [hτdef]
      field_simp
      ring
    -- the velocity in the band
    have hd : HasDerivAt (fun s => S.place k (p, s)) (deriv (S.angle p k) t, deriv (S.height p k) t)
        t := by
      have h1 : DifferentiableAt ℝ (fun s => S.place k (p, s)) t :=
        ((S.contDiffAt_place hf hb hp ht).differentiableAt (by simp)).comp t
          ((differentiableAt_const p).prodMk differentiableAt_id)
      exact h1.fst.hasDerivAt.prodMk h1.snd.hasDerivAt
    have hd' : HasDerivAt (fun s => S.place k (p, u (S.upper k) + s / (2 * π)))
        ((2 * π)⁻¹ • (deriv (S.angle p k) t, deriv (S.height p k) t)) τ := by
      have h1 : HasDerivAt (fun s : ℝ => u (S.upper k) + s / (2 * π)) (2 * π)⁻¹ τ := by
        simpa using ((hasDerivAt_id τ).div_const (2 * π)).const_add (u (S.upper k))
      exact HasDerivAt.scomp τ (by rwa [hinv, sub_self, zero_div, add_zero]) h1
    have hev : (fun s : ℝ => β p (S.upper k) (Circle.exp s)) =ᶠ[𝓝 τ]
        Q (S.lower k) ∘ fun s => S.place k (p, u (S.upper k) + s / (2 * π)) := by
      have h1 : Continuous fun s : ℝ => b p (S.upper k) (u (S.upper k) + s / (2 * π)) :=
        (b p (S.upper k)).contMDiff_toFun.continuous.comp (by fun_prop)
      have h2 : b p (S.upper k) (u (S.upper k) + τ / (2 * π)) ∈ range (f (S.lower k)) := by
        rw [hinv, sub_self, zero_div, add_zero]
        exact (S.mem p hp k t ht).1
      filter_upwards [h1.continuousAt.eventually ((hf _).isOpen_range.mem_nhds h2)] with s hs
      rw [hβ]
      exact congrArg ι (S.apply_place hf hs).symm
    have hvel := frameVelocity_eq_frameImage_of_eventuallyEq (F := F) (hQ _) hd' hev
    rw [frameImage_smul, hinv, sub_self, zero_div, add_zero] at hvel
    refine isAngle_sub_of_band (inv_pos.2 h2π) hvel (hΛa _ _ hmem).1 ?_
    have h1 := ((hu (S.upper k) p hp).2.2.2.1 _ (hτ k t ht)).1
    rw [hpt, ← hpl k p hp t ht] at h1
    exact h1
  obtain ⟨lab, hlab, hlabD⟩ := S.exists_isBlockLabel hU hp₀ hD hrel
  -- the twists
  have htilt : ∀ k, ∃ e : ℤ, ∀ x ∈ U ×ˢ Icc (S.left k) (S.right k),
      Ψ (S.upper k) (x.1, 2 * π * (x.2 - u (S.upper k))) = Ψl (S.lower k) (S.place k x) + e :=
    fun k => exists_int_forall_eq_add (hconn k)
      ((hΨ _).comp (hpar k) fun x hx => ⟨hx.1, hτ k x.2 hx.2⟩)
      ((hΨl _).comp (hcont k) fun x hx => S.place_mem hx.1 hx.2)
      (f := fun x => frameGradient F h (Q (S.lower k) (S.place k x)) 1)
      (g := fun x => frameGradient F h (Q (S.lower k) (S.place k x)) 2)
      (fun x hx => by
        have h1 := ((hu (S.upper k) x.1 hx.1).2.2.2.1 _ (hτ k x.2 hx.2)).2
        rw [hpt, ← hpl k x.1 hx.1 x.2 hx.2] at h1
        exact h1)
      fun x hx => (hΛa _ _ (S.place_mem hx.1 hx.2)).2
  choose tilt htilt using htilt
  refine ⟨lab, tilt, hlab, fun k p hp t ht ht0 htd => ?_⟩
  have hmem := S.place_mem hp ht
  have hplace : S.place k (p, t) =
      (c (S.lower k) + 2 * π * (S.angle p k t - c (S.lower k)) / (2 * π), 0) := by
    rw [mul_div_cancel_left₀ _ h2π.ne', add_sub_cancel]
    exact Prod.ext rfl ht0
  have hlt : S.angle p k t < c (S.lower k) + 1 := hmem.1.2
  have hτl : 2 * π * (S.angle p k t - c (S.lower k)) ∈ Ioo 0 (2 * π) :=
    ⟨mul_pos h2π (sub_pos.2 hmem.1.1), by nlinarith⟩
  have h1 := hΛe (S.lower k) _ hτl
  rw [← hplace] at h1
  have hneg : 2 * (ϑl (S.lower k) (2 * π * (S.angle p k t - c (S.lower k))) -
      Ω (S.upper k) (p, 2 * π * (t - u (S.upper k)))) = -(2 * D k p t) := by
    simp only [D, h1.1]
    ring
  obtain ⟨b₁, b₂, hb₂, hang⟩ := hrel k p hp t ht
  rw [hneg]
  refine ⟨fun z hz => two_mul_ne_of_isAngle hang (mul_ne_zero htd fun h2 => ?_) (-z) ?_,
    hlabD k p hp t ht htd, ?_⟩
  · rw [h2, mul_zero] at hb₂
    exact hb₂.false
  · push_cast
    linarith
  · rw [htilt k (p, t) ⟨hp, ht⟩, h1.2]
    ring

end FurtherProofs.KuperbergFramed
