/-
A field on a strip whose orbits cross two levels once each.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Trapped
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StackFlow
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripArc
import Canon.Lemmas.Port.Analysis.InverseFunctionChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A field across two levels of a strip

If each of two levels of a strip is one arc, a smooth angle, which is vertical outside a rectangle,
gives a unit field with a logarithm that crosses both arcs upwards.  By the Poincaré–Bendixson
property of fields with a logarithm each orbit from below leaves the rectangle at the top, so it
crosses each level once, at times that depend smoothly on the orbit.

## Main definitions and results

* `FloerLinks.GrigsbyNi.IsStripFlow`: the flow of such a field from below.
* `FloerLinks.GrigsbyNi.exists_stripFlow`
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- Below the strip, the starting point of the orbit number `r`. -/
def stripFoot (M r : ℝ) : ℂ := (r : ℂ) - ((M + 3 : ℝ) : ℂ) * Complex.I

/-- A smooth flow, vertical on the sides of the strip `[0, X]`, whose orbit from `stripFoot M r`
crosses the level `0` of `h` at the time `t₀ r` and the level `1` at the time `t₁ r`, upwards, with
the values in `(0, 1)` in between. -/
structure IsStripFlow (h : ℂ → ℝ) (X M : ℝ) (Φ : ℝ → ℂ → ℂ) (V : ℂ → ℂ) (t₀ t₁ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2
  hasDerivAt : ∀ s w, HasDerivAt (fun u => Φ u w) (V (Φ s w)) s
  ne_zero : ∀ w, V w ≠ 0
  side : ∀ r, r = 0 ∨ r = X → ∀ s : ℝ, Φ s (stripFoot M r) = stripFoot M r + (s : ℂ) * Complex.I
  re_mem : ∀ r ∈ Icc 0 X, ∀ s, (Φ s (stripFoot M r)).re ∈ Icc 0 X
  re_pos : ∀ r ∈ Ioc 0 X, ∀ s, 0 < (Φ s (stripFoot M r)).re
  re_lt : ∀ r ∈ Ico 0 X, ∀ s, (Φ s (stripFoot M r)).re < X
  injective : ∀ r ∈ Icc 0 X, Injective fun s => Φ s (stripFoot M r)
  zero : ∀ r ∈ Icc 0 X, ∀ s, h (Φ s (stripFoot M r)) = 0 ↔ s = t₀ r
  one : ∀ r ∈ Icc 0 X, ∀ s, h (Φ s (stripFoot M r)) = 1 ↔ s = t₁ r
  lt : ∀ r ∈ Icc 0 X, t₀ r < t₁ r
  between : ∀ r ∈ Icc 0 X, ∀ s ∈ Ioo (t₀ r) (t₁ r), h (Φ s (stripFoot M r)) ∈ Ioo 0 1
  transverse : ∀ r ∈ Icc 0 X, ∀ s, h (Φ s (stripFoot M r)) = 0 ∨ h (Φ s (stripFoot M r)) = 1 →
    0 < fderiv ℝ h (Φ s (stripFoot M r)) (V (Φ s (stripFoot M r)))
  contDiffOn_zero : ContDiffOn ℝ ∞ t₀ (Icc 0 X)
  contDiffOn_one : ContDiffOn ℝ ∞ t₁ (Icc 0 X)

variable {h : ℂ → ℝ} {X δ M a b : ℝ}

/-- A level that is preconnected is its arc, so all of it carries the logarithm. -/
theorem IsStripLevel.exists_log {c : ℝ} (hS : IsStripLevel h c X δ M a)
    (hp : IsPreconnected (stripLevel h c X)) :
    ∃ θ : ℂ → ℂ, ContinuousOn θ (stripLevel h c X) ∧
      (∀ w ∈ stripLevel h c X, Complex.exp (θ w) = planeGrad h w) ∧
      ∀ w ∈ stripLevel h c X, w.re = 0 ∨ w.re = X → |(θ w).im - Real.pi / 2| < Real.pi / 2 := by
  obtain ⟨A, θ, hA, -, hAs, hAl, -, ⟨V, hV, hVA⟩, hθc, hθe, hθend⟩ := hS.exists_arc
  suffices stripLevel h c X ⊆ A from
    ⟨θ, hθc.mono this, fun w hw => hθe w (this hw), fun w hw => hθend w (this hw)⟩
  intro w hw
  by_contra hwA
  obtain ⟨v, hvL, hvV, hvA⟩ := hp V Aᶜ hV hA.isClosed.isOpen_compl
    (fun u hu => (em (u ∈ A)).imp (fun h => (hVA.superset h).1) id)
    ⟨_, hAs hAl, (hVA.superset hAl).1⟩ ⟨w, hw, hwA⟩
  exact hvA (hVA.subset ⟨hvV, hvL⟩)

/-- A smooth unit field, vertical outside the open rectangle, with a logarithm and crossing both
levels upwards. -/
theorem exists_stripVelocity (h₀ : IsStripLevel h 0 X δ M a) (h₁ : IsStripLevel h 1 X δ M b)
    (hp₀ : IsPreconnected (stripLevel h 0 X)) (hp₁ : IsPreconnected (stripLevel h 1 X)) :
    ∃ (V : ℂ → ℂ) (θ : ℂ → ℂ), ContDiff ℝ ∞ V ∧ (∀ w, ‖V w‖ = 1) ∧ Continuous θ ∧
      (∀ w, Complex.exp (θ w) = V w) ∧
      (∀ w : ℂ, w.re ≤ 0 ∨ X ≤ w.re ∨ M + 2 ≤ |w.im| → V w = Complex.I) ∧
      ∀ w : ℂ, w.re ∈ Icc 0 X → h w = 0 ∨ h w = 1 → 0 < fderiv ℝ h w (V w) := by
  classical
  obtain ⟨θ₀, hθ₀c, hθ₀e, hθ₀s⟩ := h₀.exists_log hp₀
  obtain ⟨θ₁, hθ₁c, hθ₁e, hθ₁s⟩ := h₁.exists_log hp₁
  set L₀ := stripLevel h 0 X
  set L₁ := stripLevel h 1 X
  set box : Set ℂ := {w | 0 < w.re ∧ w.re < X ∧ |w.im| < M + 2}
  have hbox : IsOpen box := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))
  set t : ℂ → Set ℝ := fun w => {u | (w ∉ box → u = 0) ∧
    (w ∈ L₀ → u ∈ ball ((θ₀ w).im - Real.pi / 2) (Real.pi / 2)) ∧
    (w ∈ L₁ → u ∈ ball ((θ₁ w).im - Real.pi / 2) (Real.pi / 2))}
  have hconv : ∀ w, Convex ℝ (t w) := fun w u hu v hv c d hc hd hcd =>
    ⟨fun hw => by simp [hu.1 hw, hv.1 hw], fun hw => convex_ball _ _ (hu.2.1 hw) (hv.2.1 hw) hc hd hcd,
      fun hw => convex_ball _ _ (hu.2.2 hw) (hv.2.2 hw) hc hd hcd⟩
  have hloc : ∀ w, ∃ u : ℝ, ∀ᶠ v in 𝓝 w, u ∈ t v := by
    -- the value at a point of a level, continued
    have key : ∀ (L L' : Set ℂ) (θ : ℂ → ℂ) (c : ℝ), IsClosed L' → Disjoint L L' →
        ContinuousOn θ L → L ⊆ {w | w.re ∈ Icc 0 X ∧ |w.im| ≤ M} →
        (∀ w ∈ L, w.re = 0 ∨ w.re = X → |(θ w).im - Real.pi / 2| < Real.pi / 2) → ∀ w ∈ L,
        ∃ u : ℝ, ∀ᶠ v in 𝓝 w, (v ∉ box → u = 0) ∧
          (v ∈ L → u ∈ ball ((θ v).im - Real.pi / 2) (Real.pi / 2)) ∧ v ∉ L' := by
      intro L L' θ _ hL' hd hθ hLs hend w hw
      set u : ℝ := if w ∈ box then (θ w).im - Real.pi / 2 else 0
      have hu : u ∈ ball ((θ w).im - Real.pi / 2) (Real.pi / 2) := by
        by_cases hb : w ∈ box
        · simp [u, hb, Real.pi_pos]
        · have hside : w.re = 0 ∨ w.re = X := by
            by_contra! hn
            exact hb ⟨(hLs hw).1.1.lt_of_ne hn.1.symm, (hLs hw).1.2.lt_of_ne hn.2,
              (hLs hw).2.trans_lt (by linarith)⟩
          simp only [u, if_neg hb, mem_ball, Real.dist_eq, zero_sub, abs_neg]
          exact hend w hw hside
      have h1 : ∀ᶠ v in 𝓝[L] w, u ∈ ball ((θ v).im - Real.pi / 2) (Real.pi / 2) := by
        have hc : ContinuousWithinAt (fun v => dist u ((θ v).im - Real.pi / 2)) L w :=
          continuousWithinAt_const.dist
            ((Complex.continuous_im.continuousAt.comp_continuousWithinAt (hθ w hw)).sub
              continuousWithinAt_const)
        exact hc.eventually (eventually_lt_nhds (show dist u ((θ w).im - Real.pi / 2) < _ from hu))
      rw [eventually_nhdsWithin_iff] at h1
      by_cases hb : w ∈ box
      · refine ⟨u, ?_⟩
        filter_upwards [h1, hbox.eventually_mem hb,
          hL'.isOpen_compl.eventually_mem (disjoint_left.1 hd hw)] with v hv1 hv2 hv3
        exact ⟨fun h => absurd hv2 h, hv1, hv3⟩
      · refine ⟨u, ?_⟩
        filter_upwards [h1, hL'.isOpen_compl.eventually_mem (disjoint_left.1 hd hw)] with v hv1 hv3
        exact ⟨fun _ => if_neg hb, hv1, hv3⟩
    have hd : Disjoint L₀ L₁ := disjoint_left.2 fun v hv hv' => by
      have := hv.2.symm.trans hv'.2
      norm_num at this
    have hc₀ := h₀.isCompact_stripLevel.isClosed
    have hc₁ := h₁.isCompact_stripLevel.isClosed
    intro w
    by_cases hw₀ : w ∈ L₀
    · obtain ⟨u, hu⟩ := key L₀ L₁ θ₀ 0 hc₁ hd hθ₀c (fun v hv => ⟨hv.1, h₀.bound v hv.1 hv.2⟩)
        hθ₀s w hw₀
      exact ⟨u, hu.mono fun v hv => ⟨hv.1, hv.2.1, fun h => absurd h hv.2.2⟩⟩
    by_cases hw₁ : w ∈ L₁
    · obtain ⟨u, hu⟩ := key L₁ L₀ θ₁ 1 hc₀ hd.symm hθ₁c (fun v hv => ⟨hv.1, h₁.bound v hv.1 hv.2⟩)
        hθ₁s w hw₁
      exact ⟨u, hu.mono fun v hv => ⟨hv.1, fun h => absurd h hv.2.2, hv.2.1⟩⟩
    refine ⟨0, ?_⟩
    filter_upwards [hc₀.isOpen_compl.eventually_mem hw₀, hc₁.isOpen_compl.eventually_mem hw₁]
      with v hv₀ hv₁
    exact ⟨fun _ => rfl, fun h => absurd h hv₀, fun h => absurd h hv₁⟩
  obtain ⟨u, hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (I := 𝓘(ℝ, ℂ))
    (n := (⊤ : ℕ∞)) hconv hloc
  have hus : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.1 u.contMDiff
  set θ : ℂ → ℂ := fun w => ((Real.pi / 2 + u w : ℝ) : ℂ) * Complex.I
  have hθs : ContDiff ℝ ∞ θ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add hus)).mul contDiff_const
  refine ⟨fun w => Complex.exp (θ w), θ, hθs.cexp, fun w => Complex.norm_exp_ofReal_mul_I _,
    hθs.continuous, fun w => rfl, fun w hw => ?_, fun w hw hh => ?_⟩
  · have hb : w ∉ box := fun ⟨h1, h2, h3⟩ => by
      rcases hw with h | h | h <;> linarith
    simp only [θ, (hu w).1 hb, add_zero]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  · have key : ∀ (θ' : ℂ → ℂ), Complex.exp (θ' w) = planeGrad h w →
        u w ∈ ball ((θ' w).im - Real.pi / 2) (Real.pi / 2) →
        0 < fderiv ℝ h w (Complex.exp (θ w)) := by
      intro θ' he hb
      rw [fderiv_eq_planeGrad, ← he, ← Complex.exp_conj, ← Complex.exp_add, Complex.exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      rw [mem_ball, Real.dist_eq, abs_lt] at hb
      simp [θ]
      constructor <;> linarith
    rcases hh with hh | hh
    · exact key θ₀ (hθ₀e w ⟨hw, hh⟩) ((hu w).2.1 ⟨hw, hh⟩)
    · exact key θ₁ (hθ₁e w ⟨hw, hh⟩) ((hu w).2.2 ⟨hw, hh⟩)

/-- A regular zero of a function of two real variables is locally a smooth graph. -/
theorem exists_graph {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {p : ℝ × ℝ} (h0 : F p = 0)
    (hd : fderiv ℝ F p (0, 1) ≠ 0) :
    ∃ τ : ℝ → ℝ, ContDiffAt ℝ ∞ τ p.1 ∧ ∀ᶠ r in 𝓝 p.1, F (r, τ r) = 0 := by
  set G : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, F q)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hF
  have hGd : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F p)) p :=
    hasFDerivAt_fst.prodMk (hF.differentiable (by simp) p).hasFDerivAt
  have hinj : Injective (fderiv ℝ G p) := by
    rw [hGd.fderiv, injective_iff_map_eq_zero]
    rintro ⟨q₁, q₂⟩ hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hq
    change q₁ = 0 at h1
    subst h1
    have h3 : fderiv ℝ F p ((0 : ℝ), q₂) = q₂ * fderiv ℝ F p (0, 1) := by
      rw [← smul_eq_mul, ← map_smul]
      simp
    change fderiv ℝ F p ((0 : ℝ), q₂) = 0 at h2
    rw [h3] at h2
    simp [(mul_eq_zero.1 h2).resolve_right hd]
  obtain ⟨ψ, hp, -, hψ, -, hψs⟩ := Port.exists_smoothChart isOpen_univ hG.contDiffOn (mem_univ p)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hψp : ψ p = (p.1, 0) := (hψ hp).trans (Prod.ext rfl h0)
  have ht : (p.1, (0 : ℝ)) ∈ ψ.target := hψp ▸ ψ.map_source hp
  refine ⟨fun r => (ψ.symm (r, 0)).2, contDiffAt_snd.comp p.1 ((hψs.contDiffAt
    (ψ.open_target.mem_nhds ht)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)), ?_⟩
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
    (ψ.open_target.eventually_mem ht)] with r hr
  have h2 := ψ.right_inv hr
  rw [hψ (ψ.map_target hr)] at h2
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  rw [show ((r : ℝ), (ψ.symm (r, 0)).2) = ψ.symm (r, 0) from Prod.ext h3.symm rfl]
  exact h4

/-- **The flow across the strip.** -/
theorem exists_stripFlow (h₀ : IsStripLevel h 0 X δ M a) (h₁ : IsStripLevel h 1 X δ M b)
    (hp₀ : IsPreconnected (stripLevel h 0 X)) (hp₁ : IsPreconnected (stripLevel h 1 X))
    (hM : ∀ w : ℂ, w.re ∈ Icc 0 X → h w ∈ Icc 0 1 → |w.im| ≤ M) :
    ∃ Φ V t₀ t₁, IsStripFlow h X M Φ V t₀ t₁ := by
  classical
  obtain ⟨V, θ, hVs, hV1, hθ, hθV, hout, htr⟩ := exists_stripVelocity h₀ h₁ hp₀ hp₁
  have hX : 0 < X := h₀.pos.1.trans h₀.pos.2
  have hM0 : 1 ≤ M := by
    have := h₁.bound ((X : ℂ) + Complex.I) (by simp [hX.le]) (by
      rw [h₁.right _ (by simp; linarith [h₀.pos.1])]
      simp)
    simpa using this
  -- the flow
  have hVc : HasCompactSupport fun w => V w - Complex.I := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := X)).reProdIm
      (isCompact_Icc (a := -(M + 2)) (b := M + 2))) fun w hw => ?_
    rw [sub_eq_zero, hout w]
    by_contra! hn
    exact hw ⟨⟨hn.1.le, hn.2.1.le⟩, abs_le.1 hn.2.2.le⟩
  obtain ⟨L, hL⟩ := (hVs.sub contDiff_const).lipschitzWith_of_hasCompactSupport hVc (by simp)
  have hLV : LipschitzWith L V := LipschitzWith.of_dist_le_mul fun v w => by
    simpa [dist_eq_norm] using hL.dist_le_mul v w
  obtain ⟨Φ, hΦs, hΦ0, hΦ, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hVs hLV (C := 1)
    fun w => by simp [hV1]
  have hΦc : ∀ w, Continuous fun s => Φ s w := fun w =>
    continuous_iff_continuousAt.2 fun s => (hΦ s w).continuousAt
  have hvert : ∀ w : ℂ, w.re ≤ 0 ∨ X ≤ w.re → ∀ s : ℝ, Φ s w = w + (s : ℂ) * Complex.I := by
    intro w hw s
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w + (t : ℂ) * Complex.I)
        (V (w + (t : ℂ) * Complex.I)) t := fun t => by
      rw [hout _ (hw.imp (fun h => by simpa using h) fun h => Or.inl (by simpa using h))]
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add w
    exact congrFun (ODE_solution_unique_univ (t₀ := 0) (v := fun _ => V) (s := fun _ => univ)
      (K := L) (fun _ => hLV.lipschitzOnWith) (f := fun t => Φ t w)
      (g := fun t => w + (t : ℂ) * Complex.I) (fun t => ⟨hΦ t w, mem_univ _⟩)
      (fun t => ⟨hl t, mem_univ _⟩) (by simp [hΦ0])) s
  have hfoot : ∀ r, (stripFoot M r).re = r ∧ (stripFoot M r).im = -(M + 3) := fun r => by
    simp [stripFoot]
  have hsame : ∀ w : ℂ, ∀ c : ℝ, c ≤ 0 ∨ X ≤ c → ∀ s, (Φ s w).re = c → w.re = c := by
    intro w c hc s hs
    have h1 := hvert (Φ s w) (hc.imp (hs.trans_le ·) (·.trans_eq hs.symm)) (-s)
    rw [← hadd, neg_add_cancel, hΦ0] at h1
    rw [h1]
    simp [hs]
  have hrec : ∀ r, Continuous fun s => (Φ s (stripFoot M r)).re := fun r =>
    Complex.continuous_re.comp (hΦc _)
  have hre : ∀ r ∈ Icc 0 X, ∀ s, (Φ s (stripFoot M r)).re ∈ Icc 0 X := by
    intro r hr s
    have h0 : (Φ 0 (stripFoot M r)).re = r := by rw [hΦ0, (hfoot r).1]
    constructor <;> by_contra hn
    · obtain ⟨v, hv⟩ := intermediate_value_univ s 0 (hrec r)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨(not_le.1 hn).le, by rw [h0]; exact hr.1⟩)
      have := hsame _ 0 (Or.inl le_rfl) v hv
      rw [(hfoot r).1] at this
      have h1 := hvert (stripFoot M r) (Or.inl (by rw [(hfoot r).1, this])) s
      exact hn (by simpa [h1, (hfoot r).1] using hr.1)
    · obtain ⟨v, hv⟩ := intermediate_value_univ 0 s (hrec r)
        (show X ∈ Icc _ _ from ⟨by rw [h0]; exact hr.2, (not_le.1 hn).le⟩)
      have := hsame _ X (Or.inr le_rfl) v hv
      rw [(hfoot r).1] at this
      have h1 := hvert (stripFoot M r) (Or.inr (by rw [(hfoot r).1, this])) s
      exact hn (by simpa [h1, (hfoot r).1] using hr.2)
  -- every orbit from below rises past the top
  have him : ∀ w s, HasDerivAt (fun u => (Φ u w).im) (V (Φ s w)).im s := fun w s =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hΦ s w)
  have hup : ∀ w s, (Φ s w).im = -(M + 3) ∨ (Φ s w).im = M + 3 → 0 < (V (Φ s w)).im := by
    intro w s hs
    rw [hout _ (Or.inr (Or.inr (by rcases hs with h | h <;> rw [h, le_abs] <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith))))]
    simp
  have htop : ∀ r ∈ Icc 0 X, ∃ T > 0, M + 3 < (Φ T (stripFoot M r)).im := by
    intro r hr
    obtain ⟨T, hT, hTout⟩ := BordismPresentation.PlaneSmale.exists_orbit_notMem hΦs hΦ0 hadd
      (θ := θ) (fun w t => by rw [hθV]; exact hΦ t w) hθ
      ((isCompact_Icc (a := (0 : ℝ)) (b := X)).reProdIm
        (isCompact_Icc (a := -(M + 3)) (b := M + 3))) (stripFoot M r)
    have hT0 : 0 < T := hT.lt_of_ne fun h => hTout (by
      rw [← h, hΦ0]
      refine ⟨?_, ?_⟩ <;> simp [hfoot r] <;> [exact ⟨hr.1, hr.2⟩; linarith])
    refine ⟨T, hT0, ?_⟩
    have h1 : -(M + 3) < (Φ T (stripFoot M r)).im :=
      lt_of_upcrossing (him (stripFoot M r)) (fun s hs => hup _ s (Or.inl hs))
        (s₀ := 0) (by simp [hΦ0, (hfoot r).2]) hT0
    by_contra hle
    exact hTout ⟨hre r hr T, h1.le, not_lt.1 hle⟩
  have hpos : ∀ r ∈ Icc 0 X, ∀ s, h (Φ s (stripFoot M r)) = 0 ∨ h (Φ s (stripFoot M r)) = 1 →
      0 < fderiv ℝ h (Φ s (stripFoot M r)) (V (Φ s (stripFoot M r))) := fun r hr s hs =>
    htr _ (hre r hr s) hs
  have hsign : ∀ w : ℂ, w.re ∈ Icc 0 X → (w.im < -M → h w < 0) ∧ (M < w.im → 1 < h w) := by
    intro w hw
    have key : ∀ S : Set ℝ, Convex ℝ S → (∀ y ∈ S, M < |y|) → w.im ∈ S → ∀ y₀ ∈ S, y₀ ≠ 0 →
        ∀ c : ℝ, (c = 0 ∨ c = 1) → (y₀ < c → h w < c) ∧ (c < y₀ → c < h w) := by
      intro S hS hSM hwS y₀ hy₀ _ c hc
      have hpre : IsPreconnected (Icc 0 X ×ℂ S) :=
        (((convex_Icc 0 X).linear_preimage Complex.reLm).inter
          (hS.linear_preimage Complex.imLm)).isPreconnected
      have hp₀ : (X : ℂ) + (y₀ : ℂ) * Complex.I ∈ Icc 0 X ×ℂ S :=
        ⟨by simp [hX.le], by simpa using hy₀⟩
      have hval : h ((X : ℂ) + (y₀ : ℂ) * Complex.I) = y₀ := by
        rw [h₀.right _ (by simp; linarith [h₀.pos.1])]
        simp
      have hne : ∀ v ∈ Icc 0 X ×ℂ S, h v ≠ c := fun v hv hvc => (hSM v.im hv.2).not_ge
        (hM v hv.1 (by rcases hc with rfl | rfl <;> simp [hvc]))
      constructor <;> intro hlt <;> by_contra hn
      · obtain ⟨v, hv, hvc⟩ := hpre.intermediate_value hp₀ (show w ∈ _ from ⟨hw, hwS⟩)
          h₀.contDiff.continuous.continuousOn ⟨hval.trans_le hlt.le, not_lt.1 hn⟩
        exact hne v hv hvc
      · obtain ⟨v, hv, hvc⟩ := hpre.intermediate_value (show w ∈ _ from ⟨hw, hwS⟩) hp₀
          h₀.contDiff.continuous.continuousOn ⟨not_lt.1 hn, hlt.le.trans_eq hval.symm⟩
        exact hne v hv hvc
    refine ⟨fun hlo => ?_, fun hhi => ?_⟩
    · exact (key (Iio (-M)) (convex_Iio _) (fun y (hy : y < -M) => by rw [lt_abs]; right; linarith)
        hlo (-M - 1) (show -M - 1 < -M by linarith) (by linarith) 0 (Or.inl rfl)).1 (by linarith)
    · exact (key (Ioi M) (convex_Ioi _) (fun y (hy : M < y) => hy.trans_le (le_abs_self y))
        hhi (M + 1) (show M < M + 1 by linarith) (by linarith) 1 (Or.inr rfl)).2 (by linarith)
  set H : ℝ → ℝ → ℝ := fun r s => h (Φ s (stripFoot M r))
  have hH : ∀ r s, HasDerivAt (H r)
      (fderiv ℝ h (Φ s (stripFoot M r)) (V (Φ s (stripFoot M r)))) s := fun r s =>
    (h₀.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hΦ s _)
  have hHc : ∀ r, Continuous (H r) := fun r =>
    continuous_iff_continuousAt.2 fun s => (hH r s).continuousAt
  have hex : ∀ r ∈ Icc 0 X, ∀ c : ℝ, c = 0 ∨ c = 1 → ∃ s, ∀ u, H r u = c ↔ u = s := by
    intro r hr c hc
    obtain ⟨T, hT, hTi⟩ := htop r hr
    have h1 : H r 0 < 0 := (hsign _ (hre r hr 0)).1 (by rw [hΦ0, (hfoot r).2]; linarith)
    have h2 : 1 < H r T := (hsign _ (hre r hr T)).2 (by linarith)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hT.le (hHc r).continuousOn
      (show c ∈ Icc _ _ by rcases hc with rfl | rfl <;> constructor <;> linarith)
    refine ⟨s, fun u => ⟨fun hu => eq_of_upcrossing (hH r)
      (fun v hv => hpos r hr v (hc.imp (hv.trans ·) (hv.trans ·))) hu hs, fun hu => hu ▸ hs⟩⟩
  choose! T₀ hT₀ using fun r hr => hex r hr 0 (Or.inl rfl)
  choose! T₁ hT₁ using fun r hr => hex r hr 1 (Or.inr rfl)
  have hlt : ∀ r ∈ Icc 0 X, T₀ r < T₁ r := fun r hr => by
    rcases lt_trichotomy (T₀ r) (T₁ r) with h | h | h
    · exact h
    · have := ((hT₀ r hr _).2 rfl).symm.trans (h ▸ (hT₁ r hr _).2 rfl)
      norm_num at this
    · have h1 := lt_of_upcrossing (hH r) (fun v hv => hpos r hr v (Or.inr hv))
        ((hT₁ r hr _).2 rfl).ge h
      rw [(hT₀ r hr _).2 rfl] at h1
      norm_num at h1
  have hsmooth : ∀ (c : ℝ) (T : ℝ → ℝ), (c = 0 ∨ c = 1) →
      (∀ r ∈ Icc 0 X, ∀ u, H r u = c ↔ u = T r) → ContDiffOn ℝ ∞ T (Icc 0 X) := by
    intro c T hc hT r hr
    set F : ℝ × ℝ → ℝ := fun p => h (Φ p.2 (stripFoot M p.1)) - c
    have hF : ContDiff ℝ ∞ F := (h₀.contDiff.comp (hΦs.comp (f := fun p : ℝ × ℝ =>
      (p.2, stripFoot M p.1)) (contDiff_snd.prodMk ((Complex.ofRealCLM.contDiff.comp
        contDiff_fst).sub contDiff_const)))).sub contDiff_const
    have hd : fderiv ℝ F (r, T r) (0, 1) =
        fderiv ℝ h (Φ (T r) (stripFoot M r)) (V (Φ (T r) (stripFoot M r))) := by
      have h1 := (hF.differentiable (by simp) (r, T r)).hasFDerivAt.comp_hasDerivAt (T r)
        (f := fun u => (r, u)) ((hasDerivAt_const (T r) r).prodMk (hasDerivAt_id (T r)))
      exact h1.unique ((hH r (T r)).sub_const c)
    have hval : H r (T r) = c := (hT r hr _).2 rfl
    obtain ⟨τ, hτ, hτ0⟩ := exists_graph hF (p := (r, T r)) (show H r (T r) - c = 0 by linarith)
      (by rw [hd]; exact (hpos r hr _ (hc.imp (hval.trans ·) (hval.trans ·))).ne')
    refine hτ.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hτ0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hvI
      exact (((hT v hvI _).1 (sub_eq_zero.1 hv)).symm)
    · exact (((hT r hr _).1 (sub_eq_zero.1 hτ0.self_of_nhds)).symm)
  refine ⟨Φ, V, T₀, T₁, hΦs, hΦ, fun w h0 => by simpa [h0] using hV1 w,
    fun r hr s => hvert _ (by
      rcases hr with rfl | rfl
      exacts [Or.inl (hfoot 0).1.le, Or.inr (hfoot r).1.ge]) s,
    hre, fun r hr s => (hre r (Ioc_subset_Icc_self hr) s).1.lt_of_ne fun h0 =>
      hr.1.ne' ((hfoot r).1.symm.trans (hsame _ 0 (Or.inl le_rfl) s h0.symm)),
    fun r hr s => (hre r (Ico_subset_Icc_self hr) s).2.lt_of_ne fun h0 =>
      hr.2.ne ((hfoot r).1.symm.trans (hsame _ X (Or.inr le_rfl) s h0)),
    fun r hr s t hst => ?_, hT₀, hT₁, hlt, fun r hr s hs => ⟨?_, ?_⟩, hpos,
    hsmooth 0 T₀ (Or.inl rfl) hT₀, hsmooth 1 T₁ (Or.inr rfl) hT₁⟩
  · -- a periodic orbit would not rise past the top for good
    by_contra hne
    wlog hlt' : s < t generalizing s t
    · exact this t s hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm hne))
    have h0 : Φ (t - s) (stripFoot M r) = stripFoot M r := by
      have := congrArg (Φ (-s)) hst
      rw [← hadd, ← hadd, neg_add_cancel, hΦ0, show -s + t = t - s by ring] at this
      exact this.symm
    have hn : ∀ n : ℕ, Φ (n * (t - s)) (stripFoot M r) = stripFoot M r := fun n => by
      induction n with
      | zero => simp [hΦ0]
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, h0, ih]
    obtain ⟨T, hT, hTi⟩ := htop r hr
    obtain ⟨n, hn'⟩ := exists_nat_gt (T / (t - s))
    rw [div_lt_iff₀ (sub_pos.2 hlt')] at hn'
    have h1 := lt_of_upcrossing (him (stripFoot M r)) (fun v hv => hup _ v (Or.inr hv)) hTi.le hn'
    rw [hn n, (hfoot r).2] at h1
    linarith
  · exact lt_of_upcrossing (hH r) (fun v hv => hpos r hr v (Or.inl hv))
      ((hT₀ r hr _).2 rfl).ge hs.1
  · by_contra hge
    have := lt_of_upcrossing (hH r) (fun v hv => hpos r hr v (Or.inr hv)) (not_lt.1 hge) hs.2
    rw [(hT₁ r hr _).2 rfl] at this
    exact lt_irrefl _ this

end GrigsbyNi

end FloerLinks
