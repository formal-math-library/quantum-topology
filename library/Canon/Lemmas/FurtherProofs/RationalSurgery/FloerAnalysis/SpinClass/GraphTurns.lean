/-
The turns of lifts along the two sides of a circle, counted in band coordinates.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandGraphs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideTurns

/-!
# Turns in band coordinates

A lift turns along the edges of a thin band about a graph as a lift over the caps does exactly
when it turns, against the horizontal vector of the coordinates, along the horizontal lines on the
two sides by the opposite of the side times the sign of the field.  The second condition does not
mention the graph.  So the turns along the edges of the bands of two circles that are graphs in
one band agree, and so do those of lifts of two fields transported along segments.

## Main definitions

* `FloerAnalysis.SpinClass.HasSideTurns`

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_hasEdgeTurns_iff`
* `FloerAnalysis.SpinClass.hasSideTurns_iff_of_path`: transport along segments.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  (ι : S → M) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (Γ : ℝ × ℝ → S)

/-- The lift turns along the horizontal lines at height `d` on either side, against the horizontal
vector, by the opposite of the side times `ξ`. -/
def HasSideTurns (ξ : ℤ) (d : ℝ) (r : M → ℂ × ℂ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 →
    Winds (fun t => normal (r (ι (Γ (t, s * d)))) (bandVel ι L Γ (t, s * d) (1, 0))) (-(s * ξ))

omit [TopologicalSpace M] [ChartedSpace R3 M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A vector with a nonzero determinant with another one is off its line. -/
theorem ne_smul_of_triple_ne_zero {N X Y : ℝ × ℂ} (h : triple N X Y ≠ 0) (c : ℝ) : X ≠ c • N :=
  fun e => h (by simp [e, triple]; ring)

omit [TopologicalSpace M] [ChartedSpace R3 M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A loop run at the speed `ρ = ± 1` turns `ρ` times as often. -/
theorem winds_comp_sign {g : ℝ → ℂ} {n ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) (hp : Periodic g (2 * π))
    (h : Winds g n) : Winds (fun θ => g (ρ * θ)) (ρ * n) := by
  obtain ⟨l, hl, he, hn⟩ := h
  rcases hρ with rfl | rfl
  · exact ⟨l, hl, fun θ => by simp [he], by simpa using hn⟩
  refine ⟨fun θ => l (-θ), hl.comp continuous_neg, fun θ => by simp [he], ?_⟩
  have e := log_sub_eq (hl.comp (continuous_add_const (2 * π))) hl (fun t => by
    simp only [comp_apply, he]; exact hp t) (-(2 * π))
  simp only [comp_apply, neg_add_cancel, zero_add] at e
  push_cast at hn ⊢
  simp only [neg_zero]
  linear_combination -hn - e

omit [TopologicalSpace M] [ChartedSpace R3 M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A constant factor does not change the turns. -/
theorem winds_const_mul {g : ℝ → ℂ} {n : ℤ} {c : ℂ} (hc : c ≠ 0) (h : Winds g n) :
    Winds (fun θ => c * g θ) n := by
  obtain ⟨l, hl, he, hn⟩ := h
  exact ⟨fun θ => Complex.log c + l θ, continuous_const.add hl,
    fun θ => by rw [Complex.exp_add, Complex.exp_log hc, he], by linear_combination hn⟩

omit [TopologicalSpace M] [ChartedSpace R3 M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The two ends of a homotopy of loops without zeros turn alike. -/
theorem winds_iff_of_homotopy {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G τ θ ≠ 0)
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π)) {n : ℤ} :
    Winds (G 0) n ↔ Winds (G 1) n := by
  refine ⟨fun h => winds_of_homotopy hG h0 hp h, fun h => ?_⟩
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨m, hm⟩ := exists_winds (g := G 0) (hG.comp_continuous (f := fun t : ℝ => ((0 : ℝ), t))
    (continuous_const.prodMk continuous_id) fun t => ⟨h0', mem_univ _⟩) (h0 0 h0') (hp 0 h0')
  obtain rfl := Winds.unique (winds_of_homotopy hG h0 hp hm) h
  exact hm

variable {ι L Γ} [IsManifold (𝓡 3) ∞ M] [RiemannSurface S]

omit [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] in
/-- The horizontal vector is the same after whole periods. -/
theorem bandVel_periodic (hΓ : IsBand Γ) {p : ℝ × ℝ} (k : ℤ) (v : ℝ × ℝ) :
    bandVel ι L Γ (p.1 + k * (2 * π), p.2) v = bandVel ι L Γ p v := by
  have hline : ∀ q : ℝ × ℝ, curveVelocity (fun u : ℝ => Γ (q + u • v)) 0 = bandDeriv Γ q v :=
    fun q => by
      have hd : HasDerivAt (fun u : ℝ => q + u • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      have h := hΓ.curveVelocity_eq hd (γ := fun u : ℝ => Γ (q + u • v)) EventuallyEq.rfl
      simpa using h
  have e : bandDeriv Γ (p.1 + k * (2 * π), p.2) v = bandDeriv Γ p v := by
    rw [← hline, ← hline]
    refine congrArg (fun γ : ℝ → S => curveVelocity γ 0) (funext fun u => ?_)
    rw [show ((p.1 + k * (2 * π), p.2) : ℝ × ℝ) + u • v =
      ((p + u • v).1 + k * (2 * π), (p + u • v).2) from
        Prod.ext (add_right_comm _ _ _) rfl, hΓ.periodic_int]
  have key : ∀ x y : S, x = y → ∀ c : ℂ,
      L (ι x) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x c) = L (ι y) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι y c) := by
    rintro x y rfl c
    rfl
  unfold bandVel
  rw [e]
  exact key _ _ (hΓ.periodic_int k p.1 p.2) _

variable (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hΓ : IsBand Γ)

include hι hLc hΓ

/-- **Transport along segments.**  A family of lifts along segments that are transverse to the
band keeps the turns along the sides. -/
theorem hasSideTurns_iff_of_path {ξ : ℤ} {d : ℝ} (hd : |d| < 1) {P : Set M}
    (hP : ∀ t : ℝ, ∀ s : ℤ, s = 1 ∨ s = -1 → ι (Γ (t, s * d)) ∈ P) {a b : M → ℝ × ℂ}
    (ha : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (a (ι (Γ p))) (bandVel ι L Γ p (1, 0))
      (bandVel ι L Γ p (0, 1)))
    (hb : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (b (ι (Γ p))) (bandVel ι L Γ p (1, 0))
      (bandVel ι L Γ p (0, 1)))
    {R : ℝ × M → ℂ × ℂ} (hR : ContinuousOn R (Icc 0 1 ×ˢ P))
    (hRp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
      IsSpinor (segmentAt τ (a q) (b q)) (R (τ, q)) ∧ R (τ, q) ≠ 0) :
    HasSideTurns ι L Γ ξ d (fun q => R (0, q)) ↔ HasSideTurns ι L Γ ξ d (fun q => R (1, q)) := by
  refine forall₂_congr fun s hs => ?_
  set q : ℝ → M := fun t => ι (Γ (t, s * d))
  set G : ℝ → ℝ → ℂ := fun τ t => normal (R (τ, q t)) (bandVel ι L Γ (t, s * d) (1, 0))
  have hsd : |(s : ℝ) * d| < 1 := by rcases hs with rfl | rfl <;> simpa using hd
  have hqc : Continuous q :=
    (hι.comp hΓ.contMDiff).continuous.comp (continuous_id.prodMk continuous_const)
  have hGc : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ) := continuous_normal.comp_continuousOn
    (f := fun z : ℝ × ℝ => (R (z.1, q z.2), bandVel ι L Γ (z.2, s * d) (1, 0)))
    ((hR.comp (f := fun z : ℝ × ℝ => (z.1, q z.2))
      (continuous_fst.prodMk (hqc.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, hP _ s hs⟩).prodMk
      ((continuous_bandVel hι hLc hΓ).comp
        ((continuous_snd.prodMk continuous_const).prodMk continuous_const)).continuousOn)
  have hG0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, G τ t ≠ 0 := fun τ hτ t => by
    have h1 := ha (t, s * d) hsd
    have h2 := hb (t, s * d) hsd
    have hlin : (ξ : ℝ) * triple (segmentAt τ (a (q t)) (b (q t)))
        (bandVel ι L Γ (t, s * d) (1, 0)) (bandVel ι L Γ (t, s * d) (0, 1)) =
        (1 - τ) * ((ξ : ℝ) * triple (a (q t)) (bandVel ι L Γ (t, s * d) (1, 0))
          (bandVel ι L Γ (t, s * d) (0, 1))) +
        τ * ((ξ : ℝ) * triple (b (q t)) (bandVel ι L Γ (t, s * d) (1, 0))
          (bandVel ι L Γ (t, s * d) (0, 1))) := by
      simp [segmentAt, triple]
      ring
    have hne : triple (segmentAt τ (a (q t)) (b (q t)))
        (bandVel ι L Γ (t, s * d) (1, 0)) (bandVel ι L Γ (t, s * d) (0, 1)) ≠ 0 := fun e => by
      rw [e, mul_zero] at hlin
      rcases hτ.1.eq_or_lt with h | h
      · subst h; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) h1.le, mul_pos h h2]
    refine normal_ne_zero (fun e => hne ?_) (hRp τ hτ _ (hP t s hs)).1 (hRp τ hτ _ (hP t s hs)).2
      (ne_smul_of_triple_ne_zero hne)
    rw [e]
    simp [triple]
  have hGp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π) := fun τ _ t => by
    simp only [G, q, hΓ.periodic]
    have e := bandVel_periodic (ι := ι) (L := L) hΓ (p := (t, s * d)) 1 (1, 0)
    simp only [Int.cast_one, one_mul] at e
    rw [e]
  exact winds_iff_of_homotopy hGc hG0 hGp

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
  (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
  (hwc : Continuous fun p => L (ι p) (w (ι p)))

include hι hemb hdι hrange hLc hLi hwc

/-- **Edges and sides.**  Along the edges of a thin band about a graph a lift turns as lifts over
the caps do exactly when it has the turns along the sides. -/
theorem exists_hasEdgeTurns_iff (i : Fin g) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Circle → S} (hinj : Injective a)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a (Circle.exp φ))
    (hv : ∀ s, HeegaardFloer.velocity a s ≠ 0) (hcirc : range (fun s => ι (a s)) = F.circle i)
    {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfp : Periodic f (2 * π)) (hfb : ∀ t, |f t| ≤ 1 / 4)
    (haΓ : ∀ t, a (Circle.exp t) = Γ (t, f t)) {ξ : ℤ} (hξ1 : ξ = 1 ∨ ξ = -1)
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1))) :
    ∃ ε₁, 0 < ε₁ ∧ ∀ B₁ : Bands F L, B₁.R i = B.R i → B₁.o i = B.o i → B₁.ε i ≤ ε₁ →
      ∃ d₀, 0 < d₀ ∧ d₀ ≤ 1 / 4 ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ (r : M → ℂ × ℂ) (P : Set M),
        ContinuousOn r P → (∀ q ∈ P, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0) →
        (∀ (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
          ι (Γ (t, l * f t + s * e)) ∈ P) →
        (B₁.HasEdgeTurns i r ↔ HasSideTurns ι L Γ ξ d r) := by
  obtain ⟨ρ, ε₁, T, D, hρ, hε₁0, hε₁, hTc, hDc, hg⟩ := B.exists_graph_coordinates hι hemb hdι hrange
    hLc hLi hwc i hτ hsign hinj hc hv hcirc hΓ hf hfp hfb haΓ hξ
  refine ⟨ε₁, hε₁0, fun B₁ hR ho hle => ?_⟩
  set δ₀ := B₁.ε i
  have hδ₀ : 0 < δ₀ := B₁.ε_pos i
  have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hξ2 : (ξ : ℝ) * ξ = 1 := by rcases hξ1 with rfl | rfl <;> norm_num
  have ho2 : (B.o i : ℝ) * B.o i = 1 := by rcases B.o_eq i with e | e <;> rw [e] <;> norm_num
  have habs : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → |(σ : ℝ) * δ₀| ≤ ε₁ := fun σ hσ => by
    rcases hσ with rfl | rfl <;>
      simpa [abs_of_pos hδ₀] using hle
  have hmemI : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ θ : ℝ,
      (((σ : ℝ) * δ₀, θ) : ℝ × ℝ) ∈ Icc (-ε₁) ε₁ ×ˢ univ := fun σ hσ θ =>
    ⟨abs_le.1 (habs σ hσ), mem_univ _⟩
  have hTσ : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → Continuous fun θ => T ((σ : ℝ) * δ₀, θ) := fun σ hσ =>
    hTc.comp_continuous (continuous_const.prodMk continuous_id) (hmemI σ hσ)
  have hDσ : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → Continuous fun θ => D ((σ : ℝ) * δ₀, θ) := fun σ hσ =>
    hDc.comp_continuous (continuous_const.prodMk continuous_id) (hmemI σ hσ)
  -- the height of the edges
  obtain ⟨d₀, hd₀, hd₀le, hd₀D⟩ : ∃ d₀, 0 < d₀ ∧ d₀ ≤ 1 / 4 ∧ ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ θ,
      d₀ ≤ |D ((σ : ℝ) * δ₀, θ)| := by
    have hmin : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∃ m, 0 < m ∧ ∀ θ, m ≤ |D ((σ : ℝ) * δ₀, θ)| :=
      fun σ hσ => by
        obtain ⟨θ₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
          (nonempty_Icc.2 Real.two_pi_pos.le) (hDσ σ hσ).abs.continuousOn
        have hne : D ((σ : ℝ) * δ₀, θ₀) ≠ 0 := fun e => by
          have h := (hg _ θ₀ (habs σ hσ)).2.2.2.2.2
            (by rcases hσ with rfl | rfl <;> simp [hδ₀.ne'])
          simp [e] at h
        refine ⟨_, abs_pos.2 hne, fun θ => ?_⟩
        have hper : Periodic (fun θ => D ((σ : ℝ) * δ₀, θ)) (2 * π) := fun θ =>
          (hg _ θ (habs σ hσ)).2.1
        obtain ⟨θ', hθ', e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
        rw [e]
        exact hmin ⟨hθ'.1, hθ'.2.le⟩
    obtain ⟨m₁, h1, h1'⟩ := hmin 1 (Or.inl rfl)
    obtain ⟨m₂, h2, h2'⟩ := hmin (-1) (Or.inr rfl)
    refine ⟨min (min m₁ m₂) (1 / 4), lt_min (lt_min h1 h2) (by norm_num), min_le_right _ _,
      fun σ hσ θ => ?_⟩
    rcases hσ with rfl | rfl
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h1' θ)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h2' θ)
  refine ⟨d₀, hd₀, hd₀le, fun d hd hdle r P hr hrp hP => ?_⟩
  -- the horizontal lines
  set Ref : ℝ × ℝ → ℂ := fun p => normal (r (ι (Γ p))) (bandVel ι L Γ p (1, 0))
  set U : Set (ℝ × ℝ) :=
    {p | ∃ l ∈ Icc (0 : ℝ) 1, ∃ e ∈ Icc d (1 / 4), ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      p.2 = l * f p.1 + s * e}
  have hUP : ∀ p ∈ U, ι (Γ p) ∈ P ∧ |p.2| < 1 := by
    rintro ⟨t, y⟩ ⟨l, hl, e, he, s, hs, hy⟩
    obtain rfl : y = l * f t + s * e := hy
    refine ⟨hP t l e s hl he hs, ?_⟩
    have h1 : |l * f t| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hl.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans (hfb t)
    have h2 : |(s : ℝ) * e| ≤ 1 / 4 := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.trans_le he.1)] <;> linarith [he.2]
    show |l * f t + s * e| < 1
    linarith [abs_add_le (l * f t) ((s : ℝ) * e)]
  have hΓc : Continuous fun p => ι (Γ p) := (hι.comp hΓ.contMDiff).continuous
  have hRefc : ContinuousOn Ref U := continuous_normal.comp_continuousOn
    (f := fun p => (r (ι (Γ p)), bandVel ι L Γ p (1, 0)))
    ((hr.comp hΓc.continuousOn fun p hp => (hUP p hp).1).prodMk
      ((continuous_bandVel hι hLc hΓ).comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hn0 : ∀ p : ℝ × ℝ, |p.2| < 1 → L (ι (Γ p)) (w (ι (Γ p))) ≠ 0 := fun p hp e => by
    have := hξ p hp
    simp [e, triple] at this
  have hRef0 : ∀ p ∈ U, Ref p ≠ 0 := fun p hp => normal_ne_zero (hn0 p (hUP p hp).2)
    (hrp _ (hUP p hp).1).1 (hrp _ (hUP p hp).1).2
    (ne_smul_of_triple_ne_zero (Y := bandVel ι L Γ p (0, 1)) fun e => by
      have := hξ p (hUP p hp).2
      simp [e] at this)
  have hRefp : ∀ (t y : ℝ) (k : ℤ), Ref (t + k * (2 * π), y) = Ref (t, y) := fun t y k => by
    simp only [Ref, hΓ.periodic_int, bandVel_periodic (ι := ι) (L := L) hΓ (p := (t, y)) k]
  -- the side of an edge and its turns
  have key : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ s : ℤ, (s : ℝ) = σ * ρ * ξ * B.o i → ∀ n,
      Winds (fun t => Ref (t, s * d)) n →
      Winds (fun θ => normal (r (B₁.param i ((σ : ℝ) * B₁.ε i, θ)))
        (F.levelVector i L (sideLoop (B₁.R i) ((σ : ℝ) * B₁.ε i) θ) (sideVel (B₁.R i) θ)))
        (ρ * n) := by
    intro σ hσ s hse n hn
    have hs : s = 1 ∨ s = -1 := by
      have : (s : ℝ) * s = 1 := by
        rcases hσ with rfl | rfl <;> rw [hse] <;> push_cast <;>
          linear_combination ξ * ξ * B.o i * B.o i * hρ2 + B.o i * B.o i * hξ2 + ho2
      exact Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast this)
    have hs2 : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    set δ := (σ : ℝ) * δ₀
    have hδ : |δ| ≤ ε₁ := habs σ hσ
    have hδ0 : δ ≠ 0 := by rcases hσ with rfl | rfl <;> simp [δ, hδ₀.ne']
    have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hDs : ∀ θ, D (δ, θ) = s * |D (δ, θ)| := fun θ => by
      have h := (hg δ θ hδ).2.2.2.2.2 hδ0
      have h' : 0 < (s : ℝ) * D (δ, θ) * δ₀ := by
        refine h.trans_eq ?_
        rw [hse]
        ring
      have h'' : 0 < (s : ℝ) * D (δ, θ) := pos_of_mul_pos_left h' hδ₀.le
      rcases hs with rfl | rfl
      · simp only [Int.cast_one, one_mul] at h'' ⊢
        rw [abs_of_pos h'']
      · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h'' ⊢
        rw [abs_of_neg (neg_pos.1 h''), neg_neg]
    set p : ℝ → ℝ × ℝ := fun θ => (T (δ, θ), f (T (δ, θ)) + D (δ, θ))
    have hpU : ∀ θ, p θ ∈ U := fun θ => ⟨1, right_mem_Icc.2 zero_le_one, |D (δ, θ)|,
      ⟨hdle.trans (hd₀D σ hσ θ), (hg δ θ hδ).2.2.2.1⟩, s, hs, by
        show f (T (δ, θ)) + D (δ, θ) = _
        rw [one_mul, ← hDs]⟩
    have hpc : Continuous p :=
      (hTσ σ hσ).prodMk ((hf.continuous.comp (hTσ σ hσ)).add (hDσ σ hσ))
    have hpp : ∀ θ, p (θ + 2 * π) = ((p θ).1 + ρ * (2 * π), (p θ).2) := fun θ => by
      obtain ⟨h1, h2, -⟩ := hg δ θ hδ
      simp only [p, h1, h2, show f (T (δ, θ) + ρ * (2 * π)) = f (T (δ, θ)) from hfp.int_mul ρ _]
    -- turning the vector
    set X : ℝ → ℝ × ℂ := fun θ => F.levelVector i L (sideLoop (B.R i) δ θ) (sideVel (B.R i) θ)
    have hXp : Periodic X (2 * π) := B.periodic_levelVector_side i δ
    have hXc : Continuous X := F.continuous_levelVector i L hLc
      ((continuous_sideLoop (B.R i)).comp (continuous_const.prodMk continuous_id))
      (continuous_sideVel (B.R i)) fun θ =>
        B.sideLoop_mem i (p := (δ, θ)) ⟨abs_le.1 (hδ.trans hε₁.le), mem_univ _⟩
    set G₁ : ℝ → ℝ → ℂ := fun τ θ => normal (r (ι (Γ (p θ))))
      ((1 - τ) • X θ + (τ * ρ) • bandVel ι L Γ (p θ) (1, 0))
    have hG₁c : ContinuousOn (uncurry G₁) (Icc 0 1 ×ˢ univ) := continuous_normal.comp_continuousOn
      (f := fun z : ℝ × ℝ => (r (ι (Γ (p z.2))),
        (1 - z.1) • X z.2 + (z.1 * ρ) • bandVel ι L Γ (p z.2) (1, 0)))
      ((hr.comp (hΓc.comp (hpc.comp continuous_snd)).continuousOn
        fun z _ => (hUP _ (hpU z.2)).1).prodMk
        (((continuous_const.sub continuous_fst).smul (hXc.comp continuous_snd)).add
          ((continuous_fst.mul continuous_const).smul ((continuous_bandVel hι hLc hΓ).comp
            ((hpc.comp continuous_snd).prodMk continuous_const)))).continuousOn)
    have hG₁0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G₁ τ θ ≠ 0 := fun τ hτ θ => by
      obtain ⟨-, -, hpar, -, htr, -⟩ := hg δ θ hδ
      rw [← congrArg (fun x => L x (w x)) hpar] at htr
      have h2 := hξ (p θ) (hUP _ (hpU θ)).2
      set N := L (ι (Γ (p θ))) (w (ι (Γ (p θ))))
      set E₁ := bandVel ι L Γ (p θ) (1, 0)
      set E₂ := bandVel ι L Γ (p θ) (0, 1)
      have hlin : (ρ : ℝ) * ξ * triple N ((1 - τ) • X θ + (τ * ρ) • E₁) E₂ =
          (1 - τ) * ((ρ : ℝ) * ξ * triple N (X θ) E₂) + τ * ((ξ : ℝ) * triple N E₁ E₂) := by
        have e' : ∀ a b : ℝ, triple N (a • X θ + b • E₁) E₂ =
            a * triple N (X θ) E₂ + b * triple N E₁ E₂ := fun a b => by
          simp [triple]
          ring
        rw [e']
        linear_combination (τ * ξ * triple N E₁ E₂) * hρ2
      refine normal_ne_zero (hn0 _ (hUP _ (hpU θ)).2) (hrp _ (hUP _ (hpU θ)).1).1
        (hrp _ (hUP _ (hpU θ)).1).2 (ne_smul_of_triple_ne_zero (Y := E₂) fun e => ?_)
      rw [e, mul_zero] at hlin
      rcases hτ.1.eq_or_lt with h | h
      · subst h
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) htr.le, mul_pos h h2]
    have hG₁p : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G₁ τ) (2 * π) := fun τ _ θ => by
      simp only [G₁, hXp θ, hpp, hΓ.periodic_int,
        bandVel_periodic (ι := ι) (L := L) hΓ (p := p θ) ρ]
    -- sliding to the line
    set q : ℝ → ℝ → ℝ × ℝ := fun τ θ =>
      ((1 - τ) * T (δ, θ) + τ * (ρ * θ), (1 - τ) * f ((1 - τ) * T (δ, θ) + τ * (ρ * θ)) +
        s * ((1 - τ) * |D (δ, θ)| + τ * d))
    have hqU : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, q τ θ ∈ U := fun τ hτ θ =>
      ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, (1 - τ) * |D (δ, θ)| + τ * d,
        ⟨by nlinarith [hτ.1, hτ.2, hdle.trans (hd₀D σ hσ θ)],
          by nlinarith [hτ.1, hτ.2, (hg δ θ hδ).2.2.2.1, hdle.trans hd₀le]⟩, s, hs, rfl⟩
    have hqc : Continuous (uncurry q) := by
      have hT : Continuous fun z : ℝ × ℝ => T (δ, z.2) := (hTσ σ hσ).comp continuous_snd
      have hD' : Continuous fun z : ℝ × ℝ => D (δ, z.2) := (hDσ σ hσ).comp continuous_snd
      have hfst := ((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul hT |>.add
        (continuous_fst.mul (continuous_const.mul continuous_snd) :
          Continuous fun z : ℝ × ℝ => z.1 * ((ρ : ℝ) * z.2))
      exact hfst.prodMk ((((continuous_const.sub continuous_fst)).mul
        (hf.continuous.comp hfst)).add (continuous_const.mul
        (((continuous_const.sub continuous_fst).mul hD'.abs).add
          (continuous_fst.mul continuous_const))))
    set G₂ : ℝ → ℝ → ℂ := fun τ θ => (ρ : ℝ) * Ref (q τ θ)
    have hρ0 : ((ρ : ℝ) : ℂ) ≠ 0 := by rcases hρ with rfl | rfl <;> norm_num
    have hG₂c : ContinuousOn (uncurry G₂) (Icc 0 1 ×ˢ univ) :=
      continuousOn_const.mul (hRefc.comp hqc.continuousOn fun z hz => hqU z.1 hz.1 z.2)
    have hG₂0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G₂ τ θ ≠ 0 := fun τ hτ θ =>
      mul_ne_zero hρ0 (hRef0 _ (hqU τ hτ θ))
    have hqp : ∀ τ θ, q τ (θ + 2 * π) = ((q τ θ).1 + ρ * (2 * π), (q τ θ).2) := fun τ θ => by
      obtain ⟨h1, h2, -⟩ := hg δ θ hδ
      have e : (1 - τ) * T (δ, θ + 2 * π) + τ * ((ρ : ℝ) * (θ + 2 * π)) =
          (1 - τ) * T (δ, θ) + τ * (ρ * θ) + ρ * (2 * π) := by rw [h1]; ring
      simp only [q, e, h2,
        show f ((1 - τ) * T (δ, θ) + τ * (ρ * θ) + ρ * (2 * π)) =
          f ((1 - τ) * T (δ, θ) + τ * (ρ * θ)) from hfp.int_mul ρ _]
    have hG₂p : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G₂ τ) (2 * π) := fun τ _ θ => by
      simp only [G₂, hqp, hRefp]
    have h10 : G₁ 1 = G₂ 0 := funext fun θ => by
      simp only [G₁, G₂, q, sub_self, zero_smul, one_mul, zero_add, sub_zero, zero_mul, add_zero,
        Ref, ← hDs, normal_smul, p]
    have hend : Winds (G₂ 1) (ρ * n) := by
      have h := winds_const_mul hρ0 (winds_comp_sign hρ (g := fun t => Ref (t, s * d))
        (fun t => by simpa using hRefp t (s * d) 1) hn)
      refine (congrArg (Winds · _) (funext fun θ => ?_)).mp h
      simp [G₂, q]
    have hm : Winds (G₁ 0) (ρ * n) := (winds_iff_of_homotopy hG₁c hG₁0 hG₁p).2
      (h10.symm ▸ (winds_iff_of_homotopy hG₂c hG₂0 hG₂p).2 hend)
    refine (congrArg (Winds · _) (funext fun θ => ?_)).mp hm
    simp only [G₁, sub_zero, one_smul, zero_mul, zero_smul, add_zero, p, (hg δ θ hδ).2.2.1]
    rw [show B₁.param i = B.param i by simp [Bands.param, hR], hR]
  have hside : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → (σ * ρ * ξ * B.o i = 1 ∨ σ * ρ * ξ * B.o i = -1) :=
    fun σ hσ => by
      rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases hξ1 with rfl | rfl <;>
        rcases B.o_eq i with e | e <;> simp [e]
  constructor
  · intro h s hs
    set σ := s * ρ * ξ * B.o i with hσe
    have hσ : σ = 1 ∨ σ = -1 := hside s hs
    have hcU : ∀ t, ((t, (s : ℝ) * d) : ℝ × ℝ) ∈ U := fun t =>
      ⟨0, left_mem_Icc.2 zero_le_one, d, ⟨le_rfl, hdle.trans hd₀le⟩, s, hs, by simp⟩
    obtain ⟨n, hn⟩ := exists_winds (g := fun t => Ref (t, (s : ℝ) * d))
      (hRefc.comp_continuous (continuous_id.prodMk continuous_const) hcU) (fun t => hRef0 _ (hcU t))
      (fun t => by simpa using hRefp t (s * d) 1)
    have h1 := (key σ hσ s (by
      rw [hσe]; push_cast
      linear_combination -(s : ℝ) * ξ * ξ * B.o i * B.o i * hρ2 -
        (s : ℝ) * B.o i * B.o i * hξ2 - (s : ℝ) * ho2) n hn).unique (h σ hσ)
    rw [ho] at h1
    have : (n : ℝ) = -(s * ξ) := by
      have h1' : (ρ : ℝ) * n = -(σ * B.o i) := by exact_mod_cast h1
      rw [hσe] at h1'
      push_cast at h1'
      linear_combination (ρ : ℝ) * h1' - (n : ℝ) * hρ2 - (s : ℝ) * ξ * B.o i * B.o i * hρ2 -
        (s : ℝ) * ξ * ho2
    have hnn : n = -(s * ξ) := by exact_mod_cast this
    exact hnn ▸ hn
  · intro h σ hσ
    have h1 := key σ hσ (σ * ρ * ξ * B.o i) (by push_cast; rfl) _ (h _ (hside σ hσ))
    have : ρ * -(σ * ρ * ξ * B.o i * ξ) = -(σ * B₁.o i) := by
      have : ((ρ * -(σ * ρ * ξ * B.o i * ξ) : ℤ) : ℝ) = ((-(σ * B.o i) : ℤ) : ℝ) := by
        push_cast
        linear_combination -(σ : ℝ) * ξ * ξ * B.o i * hρ2 - (σ : ℝ) * B.o i * hξ2
      rw [ho]
      exact_mod_cast this
    exact this ▸ h1

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
