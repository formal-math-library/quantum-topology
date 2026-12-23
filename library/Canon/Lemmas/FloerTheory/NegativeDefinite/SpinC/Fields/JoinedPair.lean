/-
The fields of two generators, settled near caps and lines, joined on the common exterior.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Carried
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.CarriedTurns
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Exterior
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.GraphBands

/-!
# Settled fields joined

Let two closed manifolds share the lower handlebody and tunnels, carried by a positive map.  Let a
map on each be its gradient-like field on the caps of thin bands, on lines beside the lower
circles, away from the graphs in the bands of the tunnels, and off short rectangles about a tuple.
Then the one and the other carried over are homotopic on the common part without zeros off
finitely many instants, along the surface off rectangles about both tuples by the segment run
backwards, up to homotopy.

## Main results

* `FloerTheory.NegativeDefinite.exists_homotopy_settled`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {w' : ∀ q : N, TangentSpace (𝓡 3) q}

/-- **The settled fields joined.** -/
theorem exists_homotopy_settled {eN : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (heN : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eN univ)
    {eM : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ)
    {U : Set N} (hU : IsOpen U) {Ψ : N → M} (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U)
    (hi : InjOn Ψ U) (hdet : ∀ x ∈ U, 0 < LinearMap.det (frameChange heM eN Ψ x).toLinearMap)
    {ι : S → N} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Ψ ∘ ι))
    -- the flows
    (F : LowerFlow w g) (G : LowerFlow (fun q => -w q) g) (F' : LowerFlow w' g)
    (G' : LowerFlow (fun q => -w' q) g) (hJr : range (Ψ ∘ ι) = F.level)
    (hJr' : range (Ψ ∘ ι) = G.level) (hιr : range ι = F'.level) (hιr' : range ι = G'.level)
    (hHU : F'.below ⊆ U) (hΨH : Ψ '' F'.below = F.below)
    (hFC : ∀ i, IsCompact (F.circle i)) (hFne : ∀ i, (F.circle i).Nonempty)
    (hGC : ∀ i, IsCompact (G.circle i)) (hGne : ∀ i, (G.circle i).Nonempty)
    (hFC' : ∀ i, IsCompact (F'.circle i)) (hFne' : ∀ i, (F'.circle i).Nonempty)
    (hGC' : ∀ i, IsCompact (G'.circle i)) (hGne' : ∀ i, (G'.circle i).Nonempty)
    -- the signs
    {τ : ℤ} (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple (Ψ ∘ ι) (fun q => frameMap heM q) w (chartAt ℂ p₀) u)
    {V : ∀ q : M, TangentSpace (𝓡 3) q}
    (hV : ∀ p, frameMap heM (Ψ (ι p)) (V (Ψ (ι p))) =
      frameChange heM eN Ψ (ι p) (frameMap heN (ι p) (w' (ι p))))
    (hVsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple (Ψ ∘ ι) (fun q => frameMap heM q) V (chartAt ℂ p₀) u)
    -- the bands
    {Γa : Fin g → ℝ × ℝ → S} (hΓa : ∀ i, IsBand (Γa i)) {ξa : Fin g → ℤ}
    (hξa : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < (ξa i : ℝ) * triple (frameMap heM ((Ψ ∘ ι) (Γa i p)) (w ((Ψ ∘ ι) (Γa i p))))
        (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γa i) p (1, 0))
            (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γa i) p (0, 1)))
    {κ : Type*} [Finite κ] {idx idx' : κ → Fin g} {Γ : κ → ℝ × ℝ → S} (hΓ : ∀ j, IsBand (Γ j))
    {f f' : κ → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hf' : ∀ j, ContDiff ℝ ∞ (f' j))
    (hfp : ∀ j, Periodic (f j) (2 * π)) (hfp' : ∀ j, Periodic (f' j) (2 * π)) {b h : κ → ℝ}
    (hb : ∀ j, 0 < b j) (hh : ∀ j, h j < 1) (hfb : ∀ j t, |f j t| + b j ≤ h j)
    (hfb' : ∀ j t, |f' j t| + b j ≤ h j) {ξt : κ → ℤ}
    (hξt : ∀ j, ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < (ξt j : ℝ) * triple (frameMap heM ((Ψ ∘ ι) (Γ j p)) (w ((Ψ ∘ ι) (Γ j p))))
        (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) p (1, 0))
            (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) p (0, 1)))
    (B : F.Bands (fun q => frameMap heM q)) (Bc : G.Bands fun q => -frameMap heM q)
        (B' : F'.Bands (fun q => frameMap heN q))
    (Bc' : G'.Bands fun q => -frameMap heN q) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4)
    (hBa : ∀ i, B.TurnsAsSides i (Ψ ∘ ι) (Γa i) (fun _ => 0) (ξa i) d)
    (hBc : ∀ j, Bc.TurnsAsSides (idx j) (Ψ ∘ ι)
      (fun p => Γ j (p.1, f j p.1 + b j * p.2)) (fun _ => 0) (ξt j) d)
    (hBa' : ∀ i, B'.TurnsAsSides i ι (Γa i) (fun _ => 0) (ξa i) d)
    (hBc' : ∀ j, Bc'.TurnsAsSides (idx' j) ι
      (fun p => Γ j (p.1, f' j p.1 + b j * p.2)) (fun _ => 0) (ξt j) d)
    {O : Set M} (hO : ∃ W, IsOpen W ∧ O = W ∩ F.level) (hOb : ∀ i, Disjoint O (B.band i))
    (hext : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
      (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
        ∀ p ∈ F.level \ O, A p = q p)
    {η : ℝ} (hη : 0 < η) {r : Fin g → ℝ} (hrπ : ∀ i, r i < π) {θx θy θm : Fin g → ℝ}
    (hrx : ∀ i, |θx i - θm i| + η ≤ r i) (hry : ∀ i, |θy i - θm i| + η ≤ r i)
    -- the discs and tunnels
    (hD : ∀ i, ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) F'.below ∧ ∀ θ, D (rim θ) = ι (Γa i (θ, 0)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : IsCompact C) {p₀ : E}
    (hp₀ : p₀ ∈ C) (hstar : StarConvex ℝ p₀ C) {φ : κ → E → N}
    (hφc : ∀ j, ContinuousOn (φ j) C) (hφi : ∀ j, InjOn (φ j) C)
    (hφU : ∀ j, φ j '' C ⊆ U) (hφd : Pairwise fun j k => Disjoint (φ j '' C) (φ k '' C))
    (hline : ∀ j, ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (φ j '' C) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1, D q ∈ G'.below ∧ Ψ (D q) ∈ G.below) ∧
      ∀ θ, D (rim θ) = ι (Γ j (θ, h j)))
    (hlog : ∀ (j : κ) (ρ : N → ℂ), ContinuousOn ρ (F'.below ∩ φ j '' C) →
      (∀ q ∈ F'.below ∩ φ j '' C, ρ q ≠ 0) → Winds (fun θ => ρ (ι (Γ j (θ, h j)))) 0 →
      ∃ l : N → ℂ, ContinuousOn l (F'.below ∩ φ j '' C) ∧
        ∀ q ∈ F'.below ∩ φ j '' C, Complex.exp (l q) = ρ q)
    (hfree : ∀ j θ, Ψ (ι (Γ j (θ, h j))) ∉ O ∪ ⋃ i, B.openRect i (θm i) (r i))
    -- the two maps
    {n : M → ℝ × ℂ} (hn : Continuous n) (hn0 : ∀ q, n q ≠ 0)
    (hnB : ∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O ∪ ⋃ i, B.openRect i (θx i) η),
      n q = frameMap heM q (w q))
    (hnBc : ∀ j, ∀ q ∈ Bc.caps j, n q = frameMap heM q (w q))
    (hnQ : ∀ p ∈ awayPart Γ f b h d,
      n ((Ψ ∘ ι) p) = frameMap heM ((Ψ ∘ ι) p) (w ((Ψ ∘ ι) p)))
    {m : N → ℝ × ℂ} (hm : Continuous m) (hm0 : ∀ q, m q ≠ 0)
    (hmB : ∀ i, ∀ q ∈ B'.caps i, m q = frameMap heN q (w' q))
    (hmBc : ∀ j, ∀ q ∈ Bc'.caps j, m q = frameMap heN q (w' q))
    {Q : Set S} (hQ : IsCompact Q) (hQa : ∀ i θ e (σ : ℤ), e ∈ Icc d (1 / 4) →
      σ = 1 ∨ σ = -1 → Γa i (θ, σ * e) ∈ Q)
    (hQy : ∀ p, (Ψ ∘ ι) p ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θy i) η) → p ∈ Q)
    (hQc : awayPart Γ f' b h d ⊆ Q)
    (hmQ : ∀ p ∈ Q, m (ι p) = frameMap heN (ι p) (w' (ι p)))
    {S₀ : Set M} (hS₀ : interior S₀ = ∅) :
    ∃ (Z : Set (ℝ × M)) (H : ℝ → M → ℝ × ℂ), Z.Finite ∧
      (∀ p ∈ Z, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S₀) ∧
      ContinuousOn (fun p : ℝ × M => H p.1 p.2)
        (Icc 0 1 ×ˢ (Ψ '' (F'.below ∪ ⋃ j, φ j '' C))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ψ '' (F'.below ∪ ⋃ j, φ j '' C), (t, q) ∉ Z → H t q ≠ 0) ∧
      (∀ q ∈ F'.below ∪ ⋃ j, φ j '' C,
        H 0 (Ψ q) = n (Ψ q) ∧ H 1 (Ψ q) = frameChange heM eN Ψ q (m q)) ∧
      ∃ (R T : ℝ × M → ℂ × ℂ) (c : M → ℂ),
        ContinuousOn R (Icc 0 1 ×ˢ (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)))) ∧
        ContinuousOn T (Icc 0 1 ×ˢ (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)))) ∧
        ContinuousOn c (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i))) ∧
        ∀ p, Ψ (ι p) ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)) →
          (∀ t ∈ Icc (0 : ℝ) 1, (IsSpinor (segmentAt t
              (frameChange heM eN Ψ (ι p) (frameMap heN (ι p) (w' (ι p))))
              (frameMap heM (Ψ (ι p)) (w (Ψ (ι p))))) (T (t, Ψ (ι p))) ∧ T (t, Ψ (ι p)) ≠ 0) ∧
            ((t, Ψ (ι p)) ∉ Z →
              IsSpinor (H t (Ψ (ι p))) (R (t, Ψ (ι p))) ∧ R (t, Ψ (ι p)) ≠ 0)) ∧
          R (1, Ψ (ι p)) = T (0, Ψ (ι p)) ∧
          R (0, Ψ (ι p)) = (Complex.exp (c (Ψ (ι p))) * (T (1, Ψ (ι p))).1,
            Complex.exp (c (Ψ (ι p))) * (T (1, Ψ (ι p))).2) := by
  have hιH : range ι ⊆ F'.below := fun q hq => F'.mem_below_of_level (hιr.le hq)
  have hιU : range ι ⊆ U := hιH.trans hHU
  have hξV : ∀ i p, |(p : ℝ × ℝ).2| < 1 → 0 < (ξa i : ℝ) *
      triple (frameMap heM ((Ψ ∘ ι) (Γa i p)) (V ((Ψ ∘ ι) (Γa i p))))
        (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γa i) p (1, 0))
            (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γa i) p (0, 1)) :=
    fun i p hp => bandSign_of_sign hι' hsign hVsign (hξa i p hp)
  have hξtV : ∀ j p, |(p : ℝ × ℝ).2| < 1 → 0 < (ξt j : ℝ) *
      triple (frameMap heM ((Ψ ∘ ι) (Γ j p)) (V ((Ψ ∘ ι) (Γ j p))))
        (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) p (1, 0))
            (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) p (0, 1)) :=
    fun j p hp => bandSign_of_sign hι' hsign hVsign (hξt j p hp)
  have hξtN : ∀ j p, |(p : ℝ × ℝ).2| < 1 → 0 < (ξt j : ℝ) *
      triple (frameMap heN (ι (Γ j p)) (w' (ι (Γ j p))))
        (bandVel ι (fun q => frameMap heN q) (Γ j) p (1, 0))
            (bandVel ι (fun q => frameMap heN q) (Γ j) p (0, 1)) := fun j p hp => by
    refine bandSign_of_frameChange heN heM hU hΨ hdet hι hιU ?_
    rw [← hV (Γ j p)]
    exact hξtV j p hp
  -- the carried map
  have hH₁c : IsCompact F'.below := F'.isClosed_below.isCompact
  have hKc : IsCompact (F'.below ∪ ⋃ j, φ j '' C) :=
    hH₁c.union (isCompact_iUnion fun j => hC.image_of_continuousOn (hφc j))
  have hKU : F'.below ∪ ⋃ j, φ j '' C ⊆ U := union_subset hHU (iUnion_subset hφU)
  have hΨc : ContinuousOn Ψ U := hΨ.continuousOn
  have hGcont : ContinuousOn (frameChange heM eN Ψ) U := continuousOn_frameChange heM heN hU hΨ
  obtain ⟨n', hn'c, hn'0, hn'⟩ := exists_carried hKc (hΨc.mono hKU) (hi.mono hKU)
    (hGcont.mono hKU) (fun q hq => hdet q (hKU hq)) hm.continuousOn fun q _ => hm0 q
  have hn'Q : ∀ p ∈ Q, n' ((Ψ ∘ ι) p) = frameMap heM ((Ψ ∘ ι) p) (V ((Ψ ∘ ι) p)) := fun p hp => by
    show n' (Ψ (ι p)) = _
    rw [hn' _ (Or.inl (hιH (mem_range_self p))), hmQ p hp]
    exact (hV p).symm
  have hKeq : Ψ '' (F'.below ∪ ⋃ j, φ j '' C) = F.below ∪ ⋃ j, (Ψ ∘ φ j) '' C := by
    rw [image_union, hΨH, image_iUnion]
    simp only [image_comp]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ (Ψ ∘ ι) '' Q,
      segmentAt t (n' q) (frameMap heM q (w q)) ≠ 0 := by
    rintro t ht _ ⟨p, hp, rfl⟩ e
    rw [hn'Q p hp] at e
    have hu₁ := mem_chart_target ℂ p
    have hp' : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
    have h1 := hVsign p _ hu₁
    have h2 := hsign p _ hu₁
    unfold surfaceTriple at h1 h2
    rw [hp'] at h1 h2
    have := triple_segmentAt_pos h1 h2 ht
    rw [e] at this
    simp [triple] at this
  have hhj : ∀ j, |h j| ≤ h j := fun j => (abs_of_nonneg (by
    linarith [hfb j 0, abs_nonneg (f j 0), hb j])).le
  have hfar : ∀ j {k : ℝ → ℝ}, (∀ t, |k t| + b j ≤ h j) → ∀ θ, b j * d ≤ |h j - k θ| :=
    fun j {k} hk θ => le_abs.2 (Or.inl (by nlinarith [hk θ, le_abs_self (k θ), hb j]))
  have hedge : ∀ T : ℝ × M → ℂ × ℂ, ContinuousOn T (Icc 0 1 ×ˢ ((Ψ ∘ ι) '' Q)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ (Ψ ∘ ι) '' Q,
        IsSpinor (segmentAt t (n' q) (frameMap heM q (w q))) (T (t, q)) ∧ T (t, q) ≠ 0) →
      ∀ t₁ : M → ℂ × ℂ, ContinuousOn t₁ F.below →
      (∀ q ∈ F.below, IsSpinor (n' q) (t₁ q) ∧ t₁ q ≠ 0) →
      (∀ q ∈ (Ψ ∘ ι) '' Q, T (0, q) = t₁ q) →
      ∀ i, B.HasEdgeTurns i fun q => T (1, q) := by
    intro T hT hTp t₁ ht₁ ht₁p hT0 i
    obtain ⟨D₁, hD₁, hD₁H, hD₁r⟩ := hD i
    exact hasEdgeTurns_carried heN heM hU hΨ hdet hι hι' hHU hΨH hιH B B' (hFC' i) (hFne' i)
      (hΓa i) hd0 hd (hBa i) (hBa' i) hD₁ hD₁H hD₁r hm hm0 (fun q hq => hn' q (Or.inl hq))
      (hmB i) (V := V) (hξV i) (hξa i)
      (P := (Ψ ∘ ι) '' Q) (fun θ e σ he hσ => ⟨mem_image_of_mem (Ψ ∘ ι) (hQa i θ e σ he hσ),
        hmQ _ (hQa i θ e σ he hσ), hn'Q _ (hQa i θ e σ he hσ)⟩) hT hTp ht₁ ht₁p hT0
  have hYn : ∀ j θ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) (θ, h j) (1, 0) ≠
        c • segmentAt t (n' ((Ψ ∘ ι) (Γ j (θ, h j))))
          (frameMap heM ((Ψ ∘ ι) (Γ j (θ, h j))) (w ((Ψ ∘ ι) (Γ j (θ, h j))))) := by
    intro j θ t ht
    rw [hn'Q _ (hQc (mem_awayPart hΓ hfp' (hhj j) (hfar j (hfb' j) θ)))]
    have hlt : |((θ, h j) : ℝ × ℝ).2| < 1 := (hhj j).trans_lt (hh j)
    exact ne_smul_of_triple_ne_zero (Y := bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) (θ, h j)
        (0, 1)) fun e => by
      have := triple_segmentAt_pos (hξtV j _ hlt) (hξt j _ hlt) ht
      rw [e, mul_zero] at this
      exact lt_irrefl _ this
  have hturn : ∀ j, ∃ k : ℤ,
      (∀ s : M → ℂ × ℂ, ContinuousOn s ((Ψ ∘ φ j) '' C) →
        (∀ q ∈ (Ψ ∘ φ j) '' C, IsSpinor (n q) (s q) ∧ s q ≠ 0) →
        Winds (fun θ => normal (s ((Ψ ∘ ι) (Γ j (θ, h j))))
          (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) (θ, h j) (1, 0))) k) ∧
      ∀ t : M → ℂ × ℂ, ContinuousOn t ((Ψ ∘ φ j) '' C) →
        (∀ q ∈ (Ψ ∘ φ j) '' C, IsSpinor (n' q) (t q) ∧ t q ≠ 0) →
        Winds (fun θ => normal (t ((Ψ ∘ ι) (Γ j (θ, h j))))
          (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) (θ, h j) (1, 0))) k := by
    intro j
    obtain ⟨D₁, hD₁, hD₁φ, hD₁H, hD₁r⟩ := hline j
    have hD₁U : MapsTo D₁ (closedBall 0 1) U := fun q hq => hφU j (hD₁φ hq)
    have hlt : ∀ θ, |((θ, h j) : ℝ × ℝ).2| < 1 := fun θ => (hhj j).trans_lt (hh j)
    have hDM : MapsTo (Ψ ∘ D₁) (closedBall 0 1) ((Ψ ∘ φ j) '' C) := fun q hq => by
      rw [image_comp]
      exact mem_image_of_mem Ψ (hD₁φ hq)
    refine ⟨-ξt j, fun sD hsD hsDp => ?_, fun tD htD htDp => ?_⟩
    · obtain ⟨rG, hrG, hrGp⟩ := G.exists_lift_below hn hn0
      have hturn := winds_line_of_upper hι' (continuous_frameMap heM) (injective_frameMap heM)
        hJr' hGC hGne Bc (hΓ j) (hf j) (hfp j) (hb j) (hh j) (hfb j) (hξt j) hd0 hd (hBc j)
        (hnBc (idx j))
        (fun θ u h₁ h₂ => hnQ _ (mem_awayPart hΓ hfp h₁ h₂)) hrG hrGp
      refine winds_line_congr hι' (continuous_frameMap heM) (hΓ j) (D := Ψ ∘ D₁)
        (hΨc.comp hD₁ hD₁U) (fun θ => congrArg Ψ (hD₁r θ)) (K := G.below) hn.continuousOn
        (fun q _ => hn0 q) (fun q hq => (hD₁H q hq).2) hrG hrGp
        (E := fun θ => bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) (θ, h j) (0, 1))
            (fun θ e => ?_) hturn hDM
        hsD hsDp
      have := hξt j (θ, h j) (hlt θ)
      rw [← hnQ _ (mem_awayPart hΓ hfp (hhj j) (hfar j (hfb j) θ)), e, mul_zero] at this
      exact lt_irrefl _ this
    · obtain ⟨rG, hrG, hrGp⟩ := G'.exists_lift_below hm hm0
      have hturn := winds_line_of_upper hι (continuous_frameMap heN) (injective_frameMap heN)
        hιr' hGC' hGne' Bc' (hΓ j) (hf' j) (hfp' j) (hb j) (hh j) (hfb' j) (hξtN j) hd0 hd
        (hBc' j) (hmBc (idx' j))
        (fun θ u h₁ h₂ => hmQ _ (hQc (mem_awayPart hΓ hfp' h₁ h₂))) hrG hrGp
      have := winds_line_transport hι (continuous_frameMap heN) (hΓ j) hD₁ hD₁r
        (K := G'.below ∩ φ j '' C) hm.continuousOn (fun q _ => hm0 q)
        (fun q hq => ⟨(hD₁H q hq).1, hD₁φ hq⟩)
        (hrG.mono inter_subset_left) (fun q hq => hrGp q hq.1)
        (E := fun θ => bandVel ι (fun q => frameMap heN q) (Γ j) (θ, h j) (0, 1)) (fun θ e => by
          have h1 := hξtN j (θ, h j) (hlt θ)
          rw [← hmQ _ (hQc (mem_awayPart hΓ hfp' (hhj j) (hfar j (hfb' j) θ))), e,
            mul_zero] at h1
          exact lt_irrefl _ h1) hturn
        (Ψ := Ψ) (hΨc.mono (inter_subset_right.trans (hφU j)))
        (G := frameChange heM eN Ψ) (hGcont.mono (inter_subset_right.trans (hφU j)))
        (fun q hq => hdet q (hφU j hq.2)) (K₂ := (Ψ ∘ φ j) '' C) hDM
        (n' := n') (fun q hq _ => hn' q (Or.inr (mem_iUnion.2 ⟨j, hq.2⟩))) htD htDp
      simpa only [frameChange_bandVel heN heM hU hΨ hι hιU, comp_apply] using this
  have hlog' : ∀ (j : κ) (ρ : M → ℂ), ContinuousOn ρ (F.below ∩ (Ψ ∘ φ j) '' C) →
      (∀ q ∈ F.below ∩ (Ψ ∘ φ j) '' C, ρ q ≠ 0) →
      Winds (fun θ => ρ ((Ψ ∘ ι) (Γ j (θ, h j)))) 0 →
      ∃ l : M → ℂ, ContinuousOn l (F.below ∩ (Ψ ∘ φ j) '' C) ∧
        ∀ q ∈ F.below ∩ (Ψ ∘ φ j) '' C, Complex.exp (l q) = ρ q := by
    intro j ρ hρ hρ0 hρw
    have hsub : F'.below ∩ φ j '' C ⊆ U := inter_subset_right.trans (hφU j)
    have himg : F.below ∩ (Ψ ∘ φ j) '' C = Ψ '' (F'.below ∩ φ j '' C) := by
      rw [← hΨH, image_comp, hi.image_inter hHU (hφU j)]
    rw [himg] at hρ hρ0 ⊢
    obtain ⟨l, hl, hle⟩ := hlog j (ρ ∘ Ψ) (hρ.comp (hΨc.mono hsub) (mapsTo_image _ _))
      (fun q hq => hρ0 _ (mem_image_of_mem Ψ hq)) hρw
    have : Nonempty N := ⟨ι (Γ j (0, 0))⟩
    exact exists_log_image (hH₁c.inter_right (hC.image_of_continuousOn (hφc j)).isClosed)
      (hΨc.mono hsub) (hi.mono hsub) hl hle
  obtain ⟨Z, H, h1, h2, h3, h4, h5, R, T, c, hR, hT, hc, h6⟩ := exists_homotopy_exterior F B
      (continuous_frameMap heM)
    (injective_frameMap heM) hFC hFne hO hOb hext hη hrπ hrx hry hS₀ hC hp₀ hstar
    (φ := fun j => Ψ ∘ φ j)
    (fun j => hΨc.comp (hφc j) fun q hq => hφU j (mem_image_of_mem _ hq))
    (fun j => hi.comp (hφi j) fun q hq => hφU j (mem_image_of_mem _ hq))
    (fun j k hjk => by
      show Disjoint ((Ψ ∘ φ j) '' C) ((Ψ ∘ φ k) '' C)
      rw [image_comp, image_comp]
      exact (hφd hjk).image hi (hφU j) (hφU k))
    hn hn0 (hKeq ▸ hn'c) (fun q hq => hn'0 q (hKeq.ge hq)) hnB
    (P := (Ψ ∘ ι) '' Q) (hQ.image hι'.continuous) ((image_subset_range _ _).trans hJr.le)
    (fun q hq => by
      obtain ⟨p, rfl⟩ := hJr.ge hq.1
      exact mem_image_of_mem _ (hQy p hq))
    hseg hedge (ℓ := fun j θ => (Ψ ∘ ι) (Γ j (θ, h j)))
    (Y := fun j θ => bandVel (Ψ ∘ ι) (fun q => frameMap heM q) (Γ j) (θ, h j) (1, 0))
    (fun j => hι'.continuous.comp ((hΓ j).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)))
    (fun j θ => congrArg (Ψ ∘ ι) ((hΓ j).periodic θ (h j)))
    (fun j θ => by
      obtain ⟨D₁, -, hD₁φ, -, hD₁r⟩ := hline j
      exact ⟨image_comp Ψ (φ j) C ▸ mem_image_of_mem Ψ
          (hD₁r θ ▸ hD₁φ (mem_closedBall_zero_iff.2 (norm_rim θ).le)),
        hJr.le (mem_range_self _), hfree j θ⟩)
    (fun j => (continuous_periodic_lineVel hι' (continuous_frameMap heM) (hΓ j)).1)
    (fun j => (continuous_periodic_lineVel hι' (continuous_frameMap heM) (hΓ j)).2)
    hYn hturn hlog'
  refine ⟨Z, H, h1, h2, hKeq ▸ h3, fun t ht q hq => h4 t ht q (hKeq.le hq), fun q hq => ?_,
    R, T, c, hR, hT, hc, fun p hp => ?_⟩
  · obtain ⟨e0, e1⟩ := h5 (Ψ q) (hKeq.le (mem_image_of_mem Ψ hq))
    exact ⟨e0, e1.trans (hn' q hq)⟩
  · obtain ⟨⟨p', hp', e⟩, h7, h8⟩ := h6 _ hp
    refine ⟨fun t ht => ?_, h8⟩
    have hV' : n' (Ψ (ι p)) = frameChange heM eN Ψ (ι p) (frameMap heN (ι p) (w' (ι p))) := by
      rw [show Ψ (ι p) = Ψ (ι p') from e.symm, hn' _ (Or.inl (hιH (mem_range_self p'))), hmQ p' hp',
        hi (hιU (mem_range_self p)) (hιU (mem_range_self p')) e.symm]
    exact hV' ▸ h7 t ht

end FloerTheory.NegativeDefinite

end
