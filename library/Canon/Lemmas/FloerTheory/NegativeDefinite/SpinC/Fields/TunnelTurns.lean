/-
The turns along a line beside a graph whose circle bounds discs on the upper side.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.BandLines
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideTurns
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideTransport

/-!
# Turns along a line of a tunnel

Let a circle of the upper handlebody be a graph in a band.  A lift over that handlebody of a map
which is the gradient-like field on the caps and near the graph turns along a fixed line of the
band above the graph by the opposite of the sign.  If the line bounds a disc of the handlebody,
so does every lift over the disc, of this map or of the map carried to another manifold in the
frame there.

## Main results

* `FloerTheory.NegativeDefinite.winds_line_of_upper`: the turns.
* `FloerTheory.NegativeDefinite.winds_line_congr`: lifts over a disc.
* `FloerTheory.NegativeDefinite.winds_line_transport`: the carried map.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass FloerAnalysis.Isotopy
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerTheory.NegativeDefinite

section

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The turns above the graph.** -/
theorem winds_line_of_upper (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {G : LowerFlow (fun q => -w q) g} (hrange : range ι = G.level)
    (hC : ∀ j, IsCompact (G.circle j)) (hne : ∀ j, (G.circle j).Nonempty)
    (B : G.Bands (fun q => -L q)) {i : Fin g} {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfp : Periodic f (2 * π)) {c h : ℝ} (hc : 0 < c) (hh : h < 1)
    (hfc : ∀ t, |f t| + c ≤ h) {ξ : ℤ}
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1))) {d : ℝ} (hd0 : 0 < d)
    (hd : d ≤ 1 / 4)
    (hB : B.TurnsAsSides i ι (fun q => Γ (q.1, f q.1 + c * q.2)) (fun _ => 0) ξ d)
    {n : M → ℝ × ℂ} (hcaps : ∀ q ∈ B.caps i, n q = L q (w q))
    (hnear : ∀ t y, |y| ≤ h → c * d ≤ |y - f t| → n (ι (Γ (t, y))) = L _ (w (ι (Γ (t, y)))))
    {r : M → ℂ × ℂ} (hr : ContinuousOn r G.below)
    (hrp : ∀ q ∈ G.below, IsSpinor (n q) (r q) ∧ r q ≠ 0) :
    Winds (fun t => normal (r (ι (Γ (t, h)))) (bandVel ι L Γ (t, h) (1, 0))) (-ξ) := by
  have hfc1 : ∀ t, |f t| + c ≤ 1 := fun t => (hfc t).trans hh.le
  have hneg : ∀ q (v : TangentSpace (𝓡 3) q), (-L q) (-v) = L q v := fun q v => by simp
  have hlev : ∀ p, ι p ∈ G.below := fun p => G.mem_below_of_level (hrange.le (mem_range_self p))
  have hlo : ∀ (t e : ℝ) (s : ℤ), e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
      |f t + c * ((s : ℝ) * e)| ≤ h ∧ c * d ≤ |f t + c * ((s : ℝ) * e) - f t| := fun t e s he hs =>
          by
    have habs : |(s : ℝ) * e| = e := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd0.trans_le he.1)]
    refine ⟨(abs_add_le _ _).trans ?_, ?_⟩
    · rw [abs_mul c, habs, abs_of_pos hc]
      nlinarith [hfc t, he.2]
    · rw [add_sub_cancel_left, abs_mul, habs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left he.1 hc.le
  have hside := hasSideTurns_neg_iff.1 <| hasSideTurns_of_eqOn B hLc.neg
    (fun q => neg_injective.comp (hLi q)) hB hr hrp
    (fun q hq => ⟨((B.caps_spec i (hC i) (hne i)).2 q hq).1,
      (hcaps q hq).trans (hneg q (w q)).symm⟩)
    fun t l e s _ he hs => ⟨hlev _, by
      have h' := hlo t e s he hs
      rw [show (s : ℝ) * e = l * 0 + s * e by ring] at h'
      exact (hnear t _ h'.1 h'.2).trans (hneg _ _).symm⟩
  set P := {q ∈ G.below | n q = L q (w q)}
  have hpath : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s : ℤ, s = 1 ∨ s = -1 →
      |(1 - τ) * (f t + c * (s * d)) + τ * (s * h)| ≤ h ∧
        c * d ≤ |(1 - τ) * (f t + c * (s * d)) + τ * (s * h) - f t| := fun τ hτ t s hs => by
    have hft := abs_le.1 (show |f t| ≤ h - c by linarith [hfc t])
    have hcd : c * d ≤ c := mul_le_of_le_one_right hc.le (by linarith)
    have hcd0 : 0 < c * d := mul_pos hc hd0
    rcases hs with rfl | rfl <;> push_cast <;>
      refine ⟨abs_le.2 ⟨?_, ?_⟩, le_abs.2 ?_⟩ <;>
      first
        | nlinarith [hτ.1, hτ.2]
        | exact Or.inl (by nlinarith [hτ.1, hτ.2])
        | exact Or.inr (by nlinarith [hτ.1, hτ.2])
  have hmove := (hasSideTurns_shear_iff hι hLc hΓ hf hfp hc hfc1 (n := fun q => L q (w q))
    (P := P) (hr.mono fun q hq => hq.1) (fun q hq => hq.2 ▸ hrp q hq.1)
    (fun τ hτ t s hs => ⟨hlev _, hnear t _ (hpath τ hτ t s hs).1 (hpath τ hτ t s hs).2⟩)
    (fun τ hτ t s hs e => by
      have := hξ (t, (1 - τ) * (f t + c * (s * d)) + τ * (s * h))
        ((hpath τ hτ t s hs).1.trans_lt hh)
      rw [e, mul_zero] at this
      exact lt_irrefl _ this)).1 hside
  simpa using hmove 1 (Or.inl rfl)

end

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → N} {L : ∀ q : N, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {Γ : ℝ × ℝ → S} {h : ℝ}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) N => L v.1 v.2) (hΓ : IsBand Γ)
include hι hLc hΓ

/-- The horizontal vector along a line is continuous and periodic. -/
theorem continuous_periodic_lineVel :
    Continuous (fun t => bandVel ι L Γ (t, h) (1, 0)) ∧
      Periodic (fun t => bandVel ι L Γ (t, h) (1, 0)) (2 * π) :=
  ⟨(continuous_bandVel hι hLc hΓ).comp (f := fun t : ℝ => ((t, h), ((1 : ℝ), (0 : ℝ))))
    ((continuous_id.prodMk continuous_const).prodMk continuous_const), fun t => by
    have e := bandVel_periodic (ι := ι) (L := L) hΓ (p := (t, h)) 1 (1, 0)
    rw [Int.cast_one, one_mul] at e
    exact e⟩

variable {D : ℂ → N} (hD : ContinuousOn D (closedBall 0 1))
  (hDrim : ∀ θ, D (rim θ) = ι (Γ (θ, h))) {n : N → ℝ × ℂ} {K K' : Set N}
  (hn : ContinuousOn n K) (hn0 : ∀ q ∈ K, n q ≠ 0) (hDK : MapsTo D (closedBall 0 1) K)
  {r : N → ℂ × ℂ} (hr : ContinuousOn r K) (hrp : ∀ q ∈ K, IsSpinor (n q) (r q) ∧ r q ≠ 0)
  {E : ℝ → ℝ × ℂ} (htr : ∀ t, triple (n (ι (Γ (t, h)))) (bandVel ι L Γ (t, h) (1, 0)) (E t) ≠ 0)
  {m : ℤ} (hm : Winds (fun t => normal (r (ι (Γ (t, h)))) (bandVel ι L Γ (t, h) (1, 0))) m)
include hD hDrim hn hn0 hDK hr hrp htr hm

/-- **Lifts over a disc of the line.** -/
theorem winds_line_congr (hDK' : MapsTo D (closedBall 0 1) K') {r' : N → ℂ × ℂ}
    (hr' : ContinuousOn r' K') (hrp' : ∀ q ∈ K', IsSpinor (n q) (r' q) ∧ r' q ≠ 0) :
    Winds (fun t => normal (r' (ι (Γ (t, h)))) (bandVel ι L Γ (t, h) (1, 0))) m := by
  obtain ⟨hYc, hYp⟩ := continuous_periodic_lineVel (h := h) hι hLc hΓ
  have := winds_normal_frameChange (f := n ∘ D) (hn.comp hD hDK) (fun z hz => hn0 _ (hDK hz))
    (g := fun _ => ContinuousLinearMap.id ℝ (ℝ × ℂ)) continuousOn_const
    (fun _ _ => by simp) (hr.comp hD hDK) (fun z hz => hrp _ (hDK hz)) (s' := r' ∘ D)
    (hr'.comp hD hDK') (fun z hz => hrp' _ (hDK' hz)) hYc hYp
    (fun t c => by
      simp only [comp_apply, hDrim]
      exact ne_smul_of_triple_ne_zero (htr t) c)
    (by simpa only [comp_apply, hDrim] using hm)
  simpa only [comp_apply, hDrim, ContinuousLinearMap.coe_id', id_eq] using this

/-- **The carried map over the disc.** -/
theorem winds_line_transport {M : Type*} [TopologicalSpace M] {Ψ : N → M} (hΨ : ContinuousOn Ψ K)
    {G : N → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hG : ContinuousOn G K)
    (hdet : ∀ q ∈ K, 0 < LinearMap.det (G q).toLinearMap) {K₂ : Set M}
        (hDK₂ : MapsTo (Ψ ∘ D) (closedBall 0 1) K₂)
    {n' : M → ℝ × ℂ} (hn' : ∀ q ∈ K, Ψ q ∈ K₂ → n' (Ψ q) = G q (n q)) {r' : M → ℂ × ℂ}
    (hr' : ContinuousOn r' K₂) (hrp' : ∀ q ∈ K₂, IsSpinor (n' q) (r' q) ∧ r' q ≠ 0) :
    Winds (fun t => normal (r' (Ψ (ι (Γ (t, h))))) (G (ι (Γ (t, h)))
      (bandVel ι L Γ (t, h) (1, 0)))) m := by
  obtain ⟨hYc, hYp⟩ := continuous_periodic_lineVel (h := h) hι hLc hΓ
  have := winds_normal_frameChange (f := n ∘ D) (hn.comp hD hDK) (fun z hz => hn0 _ (hDK hz))
    (g := G ∘ D) (hG.comp hD hDK) (fun z hz => hdet _ (hDK hz)) (hr.comp hD hDK)
    (fun z hz => hrp _ (hDK hz)) (s' := r' ∘ (Ψ ∘ D)) (hr'.comp (hΨ.comp hD hDK) hDK₂)
    (fun z hz => hn' _ (hDK hz) (hDK₂ hz) ▸ hrp' _ (hDK₂ hz)) hYc hYp
    (fun t c => by
      simp only [comp_apply, hDrim]
      exact ne_smul_of_triple_ne_zero (htr t) c)
    (by simpa only [comp_apply, hDrim] using hm)
  simpa only [comp_apply, hDrim] using this

end FloerTheory.NegativeDefinite

end
