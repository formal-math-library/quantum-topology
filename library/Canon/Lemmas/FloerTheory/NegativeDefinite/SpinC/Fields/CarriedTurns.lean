/-
The turns of the field of another manifold on the lower side and along the lines of tunnels.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.TunnelTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerLift

/-!
# Turns of the carried field

A band has one sign at both ends of a positive map.  The field of the other manifold, carried
over and joined by segments to the gradient-like field, turns at their far end along the edges of
the lower bands as that field, because it does so at the other end along lines beside circles
which bound discs of the common part.  Logarithms on a part there are logarithms on its image.

## Main results

* `FloerTheory.NegativeDefinite.bandSign_of_frameChange`: the sign.
* `FloerTheory.NegativeDefinite.hasEdgeTurns_carried`: the edges.
* `FloerTheory.NegativeDefinite.exists_log_image`: logarithms on the image.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Segments between two vectors on one side of a plane stay there. -/
theorem triple_segmentAt_pos {σ : ℝ} {a b X Y : ℝ × ℂ} (ha : 0 < σ * triple a X Y)
    (hb : 0 < σ * triple b X Y) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < σ * triple (segmentAt τ a b) X Y := by
  have e : σ * triple (segmentAt τ a b) X Y =
      (1 - τ) * (σ * triple a X Y) + τ * (σ * triple b X Y) := by
    simp [segmentAt, triple]
    ring
  rw [e]
  rcases hτ.1.eq_or_lt with h | h
  · subst h
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) ha.le, mul_pos h hb]

/-- A logarithm on a compact part gives one on its image. -/
theorem exists_log_image {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [Nonempty N] {K : Set N} (hK : IsCompact K) {Ψ : N → M} (hΨ : ContinuousOn Ψ K)
    (hi : InjOn Ψ K) {ρ : M → ℂ} {l : N → ℂ} (hl : ContinuousOn l K)
    (hle : ∀ q ∈ K, Complex.exp (l q) = ρ (Ψ q)) :
    ∃ l' : M → ℂ, ContinuousOn l' (Ψ '' K) ∧ ∀ q ∈ Ψ '' K, Complex.exp (l' q) = ρ q := by
  refine ⟨fun q => l (invFunOn Ψ K q), continuousOn_image_of_comp hK hΨ
    (hl.congr fun q hq => congrArg l (hi.leftInvOn_invFunOn hq)), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  show Complex.exp (l (invFunOn Ψ K (Ψ q))) = _
  rw [hi.leftInvOn_invFunOn hq]
  exact hle q hq

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {eN : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  (heN : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eN univ)
  {eM : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ) {U : Set N} (hU : IsOpen U)
  {Ψ : N → M} (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U)
  (hdet : ∀ x ∈ U, 0 < LinearMap.det (frameChange heM eN Ψ x).toLinearMap)
  {ι : S → N} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
include heN hU hΨ hdet hι

/-- The sign of a band at the source of an orientation preserving map. -/
theorem bandSign_of_frameChange (hιU : range ι ⊆ U) {Γ : ℝ × ℝ → S} {ξ : ℝ} {p : ℝ × ℝ}
    {n : ℝ × ℂ} (h : 0 < ξ * triple (frameChange heM eN Ψ (ι (Γ p)) n)
      (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) Γ p (1, 0))
      (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) Γ p (0, 1))) :
    0 < ξ * triple n (bandVel ι (fun q => frameMap heN q) Γ p (1, 0))
      (bandVel ι (fun q => frameMap heN q) Γ p (0, 1)) := by
  rw [← frameChange_bandVel heN heM hU hΨ hι hιU, ← frameChange_bandVel heN heM hU hΨ hι hιU,
    ← ContinuousLinearMap.coe_coe, triple_map, mul_left_comm] at h
  exact pos_of_mul_pos_right h (hdet _ (hιU (mem_range_self _))).le

variable [T2Space N] [CompactSpace N] [RiemannSurface S]
  {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {w' : ∀ q : N, TangentSpace (𝓡 3) q}

/-- **The edges.** -/
theorem hasEdgeTurns_carried (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Ψ ∘ ι)) {F : LowerFlow w g}
    {F' : LowerFlow w' g} (hHU : F'.below ⊆ U) (hb : Ψ '' F'.below = F.below)
    (hιH : range ι ⊆ F'.below) {i : Fin g} (B : F.Bands fun q => frameMap heM q)
    (B' : F'.Bands fun q => frameMap heN q) (hC : IsCompact (F'.circle i))
    (hne : (F'.circle i).Nonempty) {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {ξ : ℤ} {d : ℝ} (hd0 : 0 < d)
    (hd : d ≤ 1 / 4) (hB : B.TurnsAsSides i (Ψ ∘ ι) Γ (fun _ => 0) ξ d)
    (hB' : B'.TurnsAsSides i ι Γ (fun _ => 0) ξ d) {D : ℂ → N}
    (hD : ContinuousOn D (closedBall 0 1)) (hDH : MapsTo D (closedBall 0 1) F'.below)
    (hDrim : ∀ θ, D (rim θ) = ι (Γ (θ, 0))) {m : N → ℝ × ℂ} (hm : Continuous m)
    (hm0 : ∀ q, m q ≠ 0) {n' : M → ℝ × ℂ} (hn' : ∀ q ∈ F'.below, n' (Ψ q) = frameChange heM eN Ψ q
        (m q))
    (hcaps : ∀ q ∈ B'.caps i, m q = frameMap heN q (w' q)) {V : ∀ q : M, TangentSpace (𝓡 3) q}
    (hV : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple
        (frameMap heM (Ψ (ι (Γ p))) (V (Ψ (ι (Γ p)))))
      (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) Γ p (1, 0))
      (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) Γ p (0, 1)))
    (hw : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple
        (frameMap heM (Ψ (ι (Γ p))) (w (Ψ (ι (Γ p)))))
      (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) Γ p (1, 0))
      (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) Γ p (0, 1)))
    {P : Set M} (hlines : ∀ θ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
      Ψ (ι (Γ (θ, σ * e))) ∈ P ∧ m (ι (Γ (θ, σ * e))) = frameMap heN _ (w' (ι (Γ (θ, σ * e)))) ∧
        n' (Ψ (ι (Γ (θ, σ * e)))) = frameMap heM _ (V (Ψ (ι (Γ (θ, σ * e))))))
    {T : ℝ × M → ℂ × ℂ} (hT : ContinuousOn T (Icc 0 1 ×ˢ P))
    (hTp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
      IsSpinor (segmentAt τ (n' q) (frameMap heM q (w q))) (T (τ, q)) ∧ T (τ, q) ≠ 0)
    {t : M → ℂ × ℂ} (ht : ContinuousOn t F.below)
    (htp : ∀ q ∈ F.below, IsSpinor (n' q) (t q) ∧ t q ≠ 0) (hT0 : ∀ q ∈ P, T (0, q) = t q) :
    B.HasEdgeTurns i fun q => T (1, q) := by
  have hιU : range ι ⊆ U := hιH.trans hHU
  obtain ⟨r₁, hr₁, hr₁p⟩ := F'.exists_lift_below hm hm0
  have hside := hasSideTurns_of_eqOn B' (continuous_frameMap heN) (injective_frameMap heN) hB'
    hr₁ hr₁p (fun q hq => ⟨((B'.caps_spec i hC hne).2 q hq).1, hcaps q hq⟩)
    fun θ l e σ _ he hσ => ⟨hιH (mem_range_self _), by
      rw [mul_zero, zero_add]
      exact (hlines θ e σ he hσ).2.1⟩
  have hd1 : |d| < 1 := by rw [abs_of_pos hd0]; linarith
  have ht' : ContinuousOn t (Ψ '' F'.below) := hb.symm ▸ ht
  have htp' : ∀ q ∈ F'.below, IsSpinor (frameChange heM eN Ψ q (m q)) (t (Ψ q)) ∧ t (Ψ q) ≠ 0 :=
    fun q hq => by
      rw [← hn' q hq]
      exact htp _ (hb.le (mem_image_of_mem Ψ hq))
  have htr : ∀ p : ℝ × ℝ, |p.2| < 1 → ∀ k : ℝ, |p.2| = |d| →
      bandVel ι (fun q => frameMap heN q) Γ p (1, 0) ≠ k • m (ι (Γ p)) := fun p hp k hpd => by
    obtain ⟨θ, u⟩ := p
    rw [abs_of_pos hd0] at hpd
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ u = σ * d := by
      rcases abs_choice u with e | e <;> rw [e] at hpd
      · exact ⟨1, Or.inl rfl, by simpa using hpd⟩
      · exact ⟨-1, Or.inr rfl, by push_cast; linarith⟩
    obtain ⟨-, e₁, e₂⟩ := hlines θ d σ (left_mem_Icc.2 hd) hσ
    rw [hn' _ (hιH (mem_range_self _))] at e₂
    have h := bandSign_of_frameChange heN heM hU hΨ hdet hι hιU (e₂ ▸ hV (θ, σ * d) hp)
    exact ne_smul_of_triple_ne_zero (Y := bandVel ι (fun q => frameMap heN q) Γ (θ, σ * d) (0, 1))
      (fun e => by simp [e] at h) k
  have hside₁ : HasSideTurns (Ψ ∘ ι) (fun q => frameMap heM q) Γ ξ d t :=
    hasSideTurns_transport (K := F'.below) (n := m) (r := r₁) (r' := t) (ξ := ξ) (d := d)
      (f := fun _ => 0) heN heM hU hΨ hdet hHU hι hιH hΓ continuous_const (fun _ => rfl) hD hDH
      hDrim hm.continuousOn (fun q _ => hm0 q) hr₁ hr₁p ht' htp' hd1 htr hside
  set P' := P ∩ {q | n' q = frameMap heM q (V q)}
  have hP' : ∀ θ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
      (Ψ ∘ ι) (Γ (θ, σ * e)) ∈ P' := fun θ e σ he hσ =>
    ⟨(hlines θ e σ he hσ).1, (hlines θ e σ he hσ).2.2⟩
  have hT' := (hasSideTurns_iff_of_path hι' (continuous_frameMap heM) hΓ hd1
    (fun θ σ hσ => hP' θ d σ (left_mem_Icc.2 hd) hσ) (a := fun q => frameMap heM q (V q))
    (b := fun q => frameMap heM q (w q)) hV hw (hT.mono (prod_mono subset_rfl inter_subset_left))
    fun τ hτ q hq => hq.2 ▸ hTp τ hτ q hq.1).1 fun σ hσ => by
      simpa only [hT0 _ (hP' _ d σ (left_mem_Icc.2 hd) hσ).1] using hside₁ σ hσ
  exact (hB (fun q => T (1, q)) P'
    (hT.comp (f := fun q => ((1 : ℝ), q)) (by fun_prop)
      fun q hq => ⟨right_mem_Icc.2 zero_le_one, hq.1⟩)
    (fun q hq => by simpa [segmentAt] using hTp 1 (right_mem_Icc.2 zero_le_one) q hq.1)
    fun θ l e σ _ he hσ => by simpa using hP' θ e σ he hσ).2 hT'

end FloerTheory.NegativeDefinite

end
