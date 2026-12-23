/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.BridgeArc.Image
import Canon.Lemmas.Knot.BridgeArc.Lift
import Canon.Lemmas.Knot.BridgeArc.LiftProfile
import Canon.Lemmas.Knot.BridgeArc.Reparam
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Braid.ShortCircuitArc.Chord

/-!
# The single arc lemma

Let an arc `[s, t]` of a knot `K` of `ℝ³` project injectively and regularly to the plane of the
coordinates `0` and `2`, away from the projection of the rest of the knot, and let the knot lie
below a level `c` of the coordinate `1`.  Then the arc may be replaced by a *bridge*: its two
end pieces `[s, s₁]` and `[t₁, t]` are kept and lifted a little, and between them the new arc
runs up a collar over the point `K s₁`, over the straight segment from `K s₁` to `K t₁` above
the level `c`, and down a collar over `K t₁` (`Knot.BridgeArc.exists_isotopic_bridge`).

The new arc is described without reference to the parametrisation of the knot: if the end
pieces are clocked curves, `K σ = γ₁ (f₁ σ)` and `K σ = γ₂ (f₂ σ)` for two increasing clocks
`f₁`, `f₂`, then its image is the image of the explicit curve `Knot.BridgeArc.bridgeCurve`,
which depends on `γ₁`, `γ₂`, the four clock values at `s`, `s₁`, `t₁`, `t` and the height only.
Two knots which run through the same two clocked curves therefore get the same bridge.

The isotopy consists of two families.  The first lifts the arc over its projection
(`Knot.BridgeArc.exists_isotopic_lift`), with a change of parameter
(`Knot.BridgeArc.exists_bridge_reparam`) that stalls at `s₁` and at `t₁` while the level moves:
this produces the two collars and puts the middle of the arc above the level `c`, already at
its final levels.  The second moves the middle, between the two stalls, onto the chord by the
Alexander family (`Knot.Link.exists_isotopic_chord_of_stalls`); nothing is in its way, since
the rest of the knot and the lifted end pieces lie below.
-/

open Set

open scoped Manifold ContDiff

namespace Knot

namespace BridgeArc

/-- Two functions which are differentiable at a point of a non-degenerate closed interval and
coincide on the interval have the same derivative at the point. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → ℝ} {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : EqOn f g (Icc a b)) :
    deriv f x = deriv g x := by
  rw [← hf.derivWithin (uniqueDiffOn_Icc hab x hx), ← hg.derivWithin (uniqueDiffOn_Icc hab x hx)]
  exact derivWithin_congr h (h hx)

/-- **Single arc lemma.**  Let the arc `[s, t]` of a knot `K` of `ℝ³` have an injective regular
projection to the plane of the coordinates `0` and `2` which misses the projection of the rest
of the knot, let the whole knot lie below the level `c` of the coordinate `1`, and let the two
end pieces `[s, s₁]` and `[t₁, t]` of the arc be clocked curves: `K σ = γ₁ (f₁ σ)` and
`K σ = γ₂ (f₂ σ)` with `f₁`, `f₂` of positive derivative there.  Then `K` is isotopic to a knot
which is unchanged off the arc and whose arc is replaced by the canonical bridge of height `L`
between the two clocked curves, as soon as `L` lifts the two collar points to the level `c`. -/
theorem exists_isotopic_bridge
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {s s₁ t₁ t c L : ℝ}
    (hs : s < s₁) (hst : s₁ < t₁) (ht : t₁ < t) (ht2 : t < s + 2 * Real.pi)
    (hinj : ∀ σ ∈ Icc s t, ∀ σ' ∈ Icc s t, K 0 σ 0 = K 0 σ' 0 → K 0 σ 2 = K 0 σ' 2 → σ = σ')
    (hreg : ∀ σ ∈ Icc s t, deriv (fun τ => K 0 τ 0) σ = 0 → deriv (fun τ => K 0 τ 2) σ ≠ 0)
    (hrest : ∀ σ ∈ Icc s t, ∀ τ ∈ Ioo t (s + 2 * Real.pi), K 0 σ 0 = K 0 τ 0 →
      K 0 σ 2 ≠ K 0 τ 2)
    (hc : ∀ τ, K 0 τ 1 < c) (hL₁ : c ≤ K 0 s₁ 1 + L) (hL₂ : c ≤ K 0 t₁ 1 + L)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hf₁d : ∀ σ ∈ Icc s s₁, 0 < deriv f₁ σ) (hf₂d : ∀ σ ∈ Icc t₁ t, 0 < deriv f₂ σ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ₁ : ∀ σ ∈ Icc s s₁, K 0 σ = γ₁ (f₁ σ))
    (hγ₂ : ∀ σ ∈ Icc t₁ t, K 0 σ = γ₂ (f₂ σ)) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ (∀ τ ∈ Icc t (s + 2 * Real.pi), K' 0 τ = K 0 τ) ∧
      K' 0 '' Icc s t = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L '' Icc 0 5 := by
  have hpi := Real.pi_pos
  have hT : 0 < t - s := by linarith
  have hL : 0 < L := by linarith [hc s₁]
  obtain ⟨a, ha, hamono, ⟨η, hη, haL, haR⟩, ha₁, ha₂, ha₃, hastall⟩ :=
    exists_bridge_reparam hf₁ hf₂ hs hst ht hf₁d hf₂d
  -- the normalised parameter of the arc
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → ℝ, v = fun τ => 5 * (τ - s) / (t - s) := ⟨_, rfl⟩
  have hvτ : ∀ τ, 5 * (τ - s) / (t - s) = v τ := fun τ => by rw [hvdef]
  simp only [hvτ] at ha₁ ha₂ ha₃ hastall
  have hv : ContDiff ℝ ∞ v := by
    rw [hvdef]
    fun_prop
  have hvd : ∀ τ, HasDerivAt v (5 / (t - s)) τ := by
    intro τ
    have h1 := (((hasDerivAt_id τ).sub_const s).const_mul (5 : ℝ)).div_const (t - s)
    rw [hvdef]
    simpa using h1
  have h5T : 0 < 5 / (t - s) := by positivity
  have hvle : ∀ τ x, v τ ≤ x ↔ 5 * (τ - s) ≤ x * (t - s) := by
    intro τ x
    rw [hvdef]
    exact div_le_iff₀ hT
  have hlev : ∀ τ x, x ≤ v τ ↔ x * (t - s) ≤ 5 * (τ - s) := by
    intro τ x
    rw [hvdef]
    exact le_div_iff₀ hT
  -- the cut-off of the correction of the levels, and the parameter of the chord
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun w =>
      Real.smoothTransition (2 * w - 5 / 2) - Real.smoothTransition (2 * w - 13 / 2) := ⟨_, rfl⟩
  have hχ : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hχ0 : ∀ w, w ≤ 5 / 4 → χ w = 0 := by
    intro w hw
    rw [hχdef]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hχ0' : ∀ w, 15 / 4 ≤ w → χ w = 0 := by
    intro w hw
    rw [hχdef]
    simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hχ1 : ∀ w, 7 / 4 ≤ w → w ≤ 13 / 4 → χ w = 1 := by
    intro w hw hw'
    rw [hχdef]
    simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ → ℝ, lam = fun τ => Real.smoothTransition (v τ - 2) :=
    ⟨_, rfl⟩
  have hlamτ : ∀ τ, Real.smoothTransition (v τ - 2) = lam τ := fun τ => by rw [hlamdef]
  simp only [hlamτ] at ha₂
  have hlam : ContDiff ℝ ∞ lam := by
    rw [hlamdef]
    exact Real.smoothTransition.contDiff.comp (hv.sub contDiff_const)
  have hlam0 : ∀ τ, v τ ≤ 2 → lam τ = 0 := by
    intro τ hτ
    rw [hlamdef]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam1 : ∀ τ, 3 ≤ v τ → lam τ = 1 := by
    intro τ hτ
    rw [hlamdef]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hlam01 : ∀ τ, lam τ ∈ Icc (0 : ℝ) 1 := by
    intro τ
    rw [hlamdef]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlamd : ∀ τ, HasDerivAt lam (deriv Real.smoothTransition (v τ - 2) * (5 / (t - s))) τ := by
    intro τ
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (v τ - 2))
        (v τ - 2) := (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt
    rw [hlamdef]
    exact h1.comp τ ((hvd τ).sub_const 2)
  have hKx : ContDiff ℝ ∞ fun τ => K 0 τ 0 := OneBridge.contDiff_coord K 0
  have hKy : ContDiff ℝ ∞ fun τ => K 0 τ 1 := OneBridge.contDiff_coord K 1
  have hKz : ContDiff ℝ ∞ fun τ => K 0 τ 2 := OneBridge.contDiff_coord K 2
  have hcoord0 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (x + r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 := by
    intro x r
    simp
  have hcoord1 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (x + r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + r := by
    intro x r
    simp
  have hcoord2 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (x + r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by
    intro x r
    simp
  -- the correction of the levels and the lift
  obtain ⟨g₂, hg₂def⟩ : ∃ g₂ : ℝ → ℝ, g₂ = fun τ =>
      (1 - lam τ) * K 0 s₁ 1 + lam τ * K 0 t₁ 1 - K 0 (a τ) 1 := ⟨_, rfl⟩
  have hg₂ : ContDiff ℝ ∞ g₂ := by
    rw [hg₂def]
    exact (((contDiff_const.sub hlam).mul contDiff_const).add (hlam.mul contDiff_const)).sub
      (hKy.comp ha)
  have hg₂0 : ∀ τ, 1 ≤ v τ → v τ ≤ 2 → g₂ τ = 0 := by
    intro τ h1 h2
    rw [hg₂def]
    simp only
    rw [ha₂ τ h1 (by linarith), hlam0 τ h2]
    ring_nf
  have hg₂0' : ∀ τ, 3 ≤ v τ → v τ ≤ 4 → g₂ τ = 0 := by
    intro τ h3 h4
    rw [hg₂def]
    simp only
    rw [ha₂ τ (by linarith) h4, hlam1 τ h3]
    ring_nf
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ → ℝ, h = fun τ => χ (v τ) * g₂ τ + bridgeLift L (v τ) :=
    ⟨_, rfl⟩
  have hhτ : ∀ τ, h τ = χ (v τ) * g₂ τ + bridgeLift L (v τ) := fun τ => by rw [hhdef]
  have hh : ContDiff ℝ ∞ h := by
    rw [hhdef]
    exact ((hχ.comp hv).mul hg₂).add ((contDiff_bridgeLift L).comp hv)
  have hh0 : ∀ τ, v τ ≤ 1 / 2 → h τ = 0 := by
    intro τ hτ
    rw [hhτ, hχ0 _ (by linarith), bridgeLift_of_le_half hτ]
    ring
  have hh0' : ∀ τ, 9 / 2 ≤ v τ → h τ = 0 := by
    intro τ hτ
    rw [hhτ, hχ0' _ (by linarith), bridgeLift_of_ge_nine_half hτ]
    ring
  -- where the change of parameter stalls the lift moves
  have hstallh : ∀ τ ∈ Icc s t, deriv a τ = 0 → deriv h τ ≠ 0 := by
    intro τ hτ ha0
    have hvτ' := hastall τ hτ ha0
    have hlam' : deriv lam τ = 0 := by
      rw [(hlamd τ).deriv]
      rcases hvτ' with h12 | h34
      · rw [Real.deriv_smoothTransition_of_nonpos (by linarith [h12.2]), zero_mul]
      · rw [Real.deriv_smoothTransition_of_one_le (by linarith [h34.1]), zero_mul]
    have hg₂τ : g₂ τ = 0 := by
      rcases hvτ' with h12 | h34
      · exact hg₂0 τ h12.1 h12.2
      · exact hg₂0' τ h34.1 h34.2
    have hlamD : HasDerivAt lam 0 τ := by
      rw [← hlam']
      exact (hlam.differentiable (by simp) τ).hasDerivAt
    have haD : HasDerivAt a 0 τ := by
      rw [← ha0]
      exact (ha.differentiable (by simp) τ).hasDerivAt
    have hKyD : HasDerivAt (fun σ => K 0 σ 1) (deriv (fun σ => K 0 σ 1) (a τ)) (a τ) :=
      (hKy.differentiable (by simp) _).hasDerivAt
    have hg₂D : HasDerivAt g₂ 0 τ := by
      have h1 := ((hasDerivAt_const τ (1 : ℝ)).sub hlamD).mul_const (K 0 s₁ 1)
      have h2 := hlamD.mul_const (K 0 t₁ 1)
      have h3 := hKyD.comp τ haD
      have h4 := (h1.add h2).sub h3
      have e : (0 - 0) * K 0 s₁ 1 + 0 * K 0 t₁ 1 - deriv (fun σ => K 0 σ 1) (a τ) * 0 = 0 := by
        ring
      rw [e] at h4
      rw [hg₂def]
      exact h4
    have hχD : HasDerivAt (fun τ => χ (v τ)) (deriv (fun τ => χ (v τ)) τ) τ :=
      ((hχ.comp hv).differentiable (by simp) τ).hasDerivAt
    have hblD : HasDerivAt (fun τ => bridgeLift L (v τ))
        (deriv (bridgeLift L) (v τ) * (5 / (t - s))) τ :=
      (((contDiff_bridgeLift L).differentiable (by simp) (v τ)).hasDerivAt).comp τ (hvd τ)
    have hhD : HasDerivAt h (deriv (fun τ => χ (v τ)) τ * g₂ τ + χ (v τ) * 0 +
        deriv (bridgeLift L) (v τ) * (5 / (t - s))) τ := by
      rw [hhdef]
      exact (hχD.mul hg₂D).add hblD
    rw [hhD.deriv, hg₂τ, mul_zero, mul_zero, zero_add, zero_add]
    rcases hvτ' with h12 | h34
    · exact (mul_pos (deriv_bridgeLift_pos hL h12) h5T).ne'
    · exact (mul_neg_of_neg_of_pos (deriv_bridgeLift_neg hL h34) h5T).ne
  -- first family: the lift with stalls
  obtain ⟨η', hη', hη'1, hη'2⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ (t - s) / 10 :=
    ⟨min η ((t - s) / 10), lt_min hη (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K₁, hKK₁, hK₁arc, hK₁rest⟩ := exists_isotopic_lift K (by linarith : s < t) ht2 hinj hreg
    hrest ha hh (fun τ _ => hamono.deriv_nonneg) hη'
    (fun τ hτ => haL τ (by linarith [hτ.2])) (fun τ hτ => haR τ (by linarith [hτ.1]))
    (fun τ hτ => hh0 τ ((hvle τ _).2 (by linarith [hτ.2])))
    (fun τ hτ => hh0' τ ((hlev τ _).2 (by linarith [hτ.1]))) hstallh
  -- second family: the middle of the arc is moved onto the chord
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀ : ℝ, m₀ = s + (t - s) / 5 := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁def⟩ : ∃ m₁ : ℝ, m₁ = s + 4 * (t - s) / 5 := ⟨_, rfl⟩
  have hvm : ∀ τ, τ ∈ Icc m₀ m₁ ↔ 1 ≤ v τ ∧ v τ ≤ 4 := by
    intro τ
    rw [hlev, hvle, mem_Icc, hm₀def, hm₁def]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hm : m₀ < m₁ := by rw [hm₀def, hm₁def]; linarith
  have hm' : m₁ < m₀ + 2 * Real.pi := by rw [hm₀def, hm₁def]; linarith
  have hsm₀ : s < m₀ := by rw [hm₀def]; linarith
  have hm₁t : m₁ < t := by rw [hm₁def]; linarith
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ → ℂ, α = fun x =>
      (⟨K 0 (s₁ + (t₁ - s₁) * x) 0, K 0 (s₁ + (t₁ - s₁) * x) 2⟩ : ℂ) := ⟨_, rfl⟩
  have hαx : ∀ x, α x = ⟨K 0 (s₁ + (t₁ - s₁) * x) 0, K 0 (s₁ + (t₁ - s₁) * x) 2⟩ :=
    fun x => by rw [hαdef]
  have hαeq : α = fun x => ((K 0 (s₁ + (t₁ - s₁) * x) 0 : ℝ) : ℂ) +
      ((K 0 (s₁ + (t₁ - s₁) * x) 2 : ℝ) : ℂ) * Complex.I := by
    funext x
    rw [hαx]
    exact Complex.mk_eq_add_mul_I _ _
  have hlin : ContDiff ℝ ∞ fun x : ℝ => s₁ + (t₁ - s₁) * x := by fun_prop
  have hα : ContDiff ℝ ∞ α := by
    rw [hαeq]
    exact (Complex.ofRealCLM.contDiff.comp (hKx.comp hlin)).add
      ((Complex.ofRealCLM.contDiff.comp (hKz.comp hlin)).mul contDiff_const)
  have hσmem : ∀ x ∈ Icc (0 : ℝ) 1, s₁ + (t₁ - s₁) * x ∈ Icc s t := by
    intro x hx
    constructor <;> nlinarith [hx.1, hx.2]
  have hαinj : InjOn α (Icc 0 1) := by
    intro x hx y hy hxy
    rw [hαx, hαx] at hxy
    have h0 := congrArg Complex.re hxy
    have h2 := congrArg Complex.im hxy
    simp only at h0 h2
    have h3 := hinj _ (hσmem x hx) _ (hσmem y hy) h0 h2
    have hne : t₁ - s₁ ≠ 0 := by
      intro h
      linarith
    exact mul_left_cancel₀ hne (by linarith)
  have hαreg : ∀ x ∈ Icc (0 : ℝ) 1, deriv α x ≠ 0 := by
    intro x hx hd
    have hlinD : HasDerivAt (fun x : ℝ => s₁ + (t₁ - s₁) * x) (t₁ - s₁) x := by
      simpa using ((hasDerivAt_id x).const_mul (t₁ - s₁)).const_add s₁
    have hxD : HasDerivAt (fun x => K 0 (s₁ + (t₁ - s₁) * x) 0)
        (deriv (fun τ => K 0 τ 0) (s₁ + (t₁ - s₁) * x) * (t₁ - s₁)) x :=
      ((hKx.differentiable (by simp) _).hasDerivAt).comp x hlinD
    have hzD : HasDerivAt (fun x => K 0 (s₁ + (t₁ - s₁) * x) 2)
        (deriv (fun τ => K 0 τ 2) (s₁ + (t₁ - s₁) * x) * (t₁ - s₁)) x :=
      ((hKz.differentiable (by simp) _).hasDerivAt).comp x hlinD
    have hαD : HasDerivAt α
        (((deriv (fun τ => K 0 τ 0) (s₁ + (t₁ - s₁) * x) * (t₁ - s₁) : ℝ) : ℂ) +
          ((deriv (fun τ => K 0 τ 2) (s₁ + (t₁ - s₁) * x) * (t₁ - s₁) : ℝ) : ℂ) *
            Complex.I) x := by
      rw [hαeq]
      exact hxD.ofReal_comp.add (hzD.ofReal_comp.mul_const Complex.I)
    rw [hαD.deriv] at hd
    have hne : t₁ - s₁ ≠ 0 := by
      intro h
      linarith
    have hre := congrArg Complex.re hd
    have him := congrArg Complex.im hd
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact hreg _ (hσmem x hx) ((mul_eq_zero.1 hre).resolve_right hne)
      ((mul_eq_zero.1 him).resolve_right hne)
  have hΛ0 : ∀ᶠ τ in nhds m₀, lam τ = 0 := by
    filter_upwards [Iio_mem_nhds (show m₀ < s + 2 * (t - s) / 5 by rw [hm₀def]; linarith)]
      with τ hτ
    exact hlam0 τ ((hvle τ _).2 (by linarith [mem_Iio.1 hτ]))
  have hΛ1 : ∀ᶠ τ in nhds m₁, lam τ = 1 := by
    filter_upwards [Ioi_mem_nhds (show s + 3 * (t - s) / 5 < m₁ by rw [hm₁def]; linarith)]
      with τ hτ
    exact hlam1 τ ((hlev τ _).2 (by linarith [mem_Ioi.1 hτ]))
  have hmst : ∀ τ ∈ Icc m₀ m₁, τ ∈ Icc s t := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hproj : ∀ τ ∈ Icc m₀ m₁, (⟨K₁ 0 τ 0, K₁ 0 τ 2⟩ : ℂ) = α (lam τ) := by
    intro τ hτ
    obtain ⟨h1, h4⟩ := (hvm τ).1 hτ
    rw [hK₁arc τ (hmst τ hτ), hcoord0, hcoord2, hαx, ha₂ τ h1 h4]
  have hstallΛ : ∀ τ ∈ Icc m₀ m₁, deriv lam τ = 0 → deriv (fun σ => K₁ 0 σ 1) τ ≠ 0 := by
    intro τ hτ hΛ'
    have hτst := hmst τ hτ
    have ha0 : deriv a τ = 0 := by
      have hEq : EqOn a (fun τ => s₁ + (t₁ - s₁) * lam τ) (Icc m₀ m₁) := fun σ hσ =>
        ha₂ σ ((hvm σ).1 hσ).1 ((hvm σ).1 hσ).2
      have hD : HasDerivAt (fun τ => s₁ + (t₁ - s₁) * lam τ) ((t₁ - s₁) * deriv lam τ) τ :=
        (((hlam.differentiable (by simp) τ).hasDerivAt).const_mul (t₁ - s₁)).const_add s₁
      rw [deriv_eq_of_eqOn_Icc hm hτ (ha.differentiable (by simp) τ) hD.differentiableAt hEq,
        hD.deriv, hΛ', mul_zero]
    have hev : (fun σ => K₁ 0 σ 1) =ᶠ[nhds τ] fun σ => K 0 (a σ) 1 + h σ := by
      filter_upwards [Ioo_mem_nhds (show s < τ by linarith [hτ.1]) (show τ < t by linarith [hτ.2])]
        with σ hσ
      rw [hK₁arc σ ⟨hσ.1.le, hσ.2.le⟩, hcoord1]
    have haD : HasDerivAt a 0 τ := by
      rw [← ha0]
      exact (ha.differentiable (by simp) τ).hasDerivAt
    have hD : HasDerivAt (fun σ => K 0 (a σ) 1 + h σ)
        (deriv (fun σ => K 0 σ 1) (a τ) * 0 + deriv h τ) τ :=
      (((hKy.differentiable (by simp) (a τ)).hasDerivAt).comp τ haD).add
        (hh.differentiable (by simp) τ).hasDerivAt
    rw [hev.deriv_eq, hD.deriv, mul_zero, zero_add]
    exact hstallh τ hτst ha0
  have hlevel : ∀ τ ∈ Icc m₀ m₁, 0 < lam τ → lam τ < 1 →
      ∀ t', (∀ k : ℤ, t' + k * (2 * Real.pi) ∉ Icc m₀ m₁) → K₁ 0 t' 1 ≠ K₁ 0 τ 1 := by
    intro τ hτ h0 h1 t' ht'
    have hv2 : 2 < v τ := by
      by_contra hcon
      rw [hlam0 τ (not_lt.1 hcon)] at h0
      exact lt_irrefl _ h0
    have hv3 : v τ < 3 := by
      by_contra hcon
      rw [hlam1 τ (not_lt.1 hcon)] at h1
      exact lt_irrefl _ h1
    have hlevτ : c + 1 ≤ K₁ 0 τ 1 := by
      rw [hK₁arc τ (hmst τ hτ), hcoord1, hhτ, hχ1 _ (by linarith) (by linarith), hg₂def]
      have hb := le_bridgeLift (L := L) (v := v τ) ⟨by linarith, by linarith⟩
      have h3 := hlam01 τ
      nlinarith [mul_nonneg (sub_nonneg.2 h3.2) (sub_nonneg.2 hL₁),
        mul_nonneg h3.1 (sub_nonneg.2 hL₂)]
    obtain ⟨σ, hσ, k, rfl⟩ := exists_mem_Ioc_add_int_mul s t'
    have hper : K₁ 0 (σ + k * (2 * Real.pi)) = K₁ 0 σ := ((K₁.periodic 0).int_mul k) σ
    rw [hper]
    have hσout : σ ∉ Icc m₀ m₁ := by
      have h4 := ht' (-k)
      push_cast at h4
      rwa [show σ + (k : ℝ) * (2 * Real.pi) + -(k : ℝ) * (2 * Real.pi) = σ by ring] at h4
    have hlevσ : K₁ 0 σ 1 < c + 1 := by
      rcases le_or_gt σ t with hσt | hσt
      · rw [hK₁arc σ ⟨hσ.1.le, hσt⟩, hcoord1, hhτ]
        have h5 : v σ < 1 ∨ 4 < v σ := by
          by_contra hcon
          push Not at hcon
          exact hσout ((hvm σ).2 hcon)
        rcases h5 with h5 | h5
        · rw [hχ0 _ (by linarith), zero_mul, zero_add]
          linarith [bridgeLift_le_half_of_le (L := L) h5.le, hc (a σ)]
        · rw [hχ0' _ (by linarith), zero_mul, zero_add]
          linarith [bridgeLift_le_half_of_ge (L := L) h5.le, hc (a σ)]
      · rw [hK₁rest σ ⟨hσt.le, hσ.2⟩]
        linarith [hc σ]
    exact (lt_of_lt_of_le hlevσ hlevτ).ne
  obtain ⟨K₂, hK₁K₂, hK₂out, hK₂arc⟩ := K₁.exists_isotopic_chord_of_stalls hm hm' hα hαinj
    hαreg hlam (fun τ _ => hlam01 τ) hΛ0 hΛ1 hproj hstallΛ hlevel
  -- the new knot
  have hout : ∀ τ, (s ≤ τ ∧ τ < m₀) ∨ (m₁ < τ ∧ τ ≤ s + 2 * Real.pi) →
      ∀ k : ℤ, τ + k * (2 * Real.pi) ∉ Icc m₀ m₁ := by
    intro τ hτ k hk
    have hτ1 : s ≤ τ := by
      rcases hτ with h | h
      · exact h.1
      · linarith [h.1]
    have hτ2 : τ ≤ s + 2 * Real.pi := by
      rcases hτ with h | h
      · linarith [h.2]
      · exact h.2
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      have h2 : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
      linarith [hk.1]
    · rw [hk0] at hk
      simp only [Int.cast_zero, zero_mul, add_zero] at hk
      rcases hτ with h | h
      · linarith [hk.1, h.2]
      · linarith [hk.2, h.1]
    · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk0
      have h2 : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
      linarith [hk.2]
  have hK₂mid : ∀ τ, 1 ≤ v τ → v τ ≤ 4 → K₂ 0 τ = K 0 s₁ + lam τ • (K 0 t₁ - K 0 s₁) +
      bridgeLift L (v τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    intro τ h1 h4
    have hτm : τ ∈ Icc m₀ m₁ := (hvm τ).2 ⟨h1, h4⟩
    have hα0 : α 0 = ⟨K 0 s₁ 0, K 0 s₁ 2⟩ := by
      rw [hαx, mul_zero, add_zero]
    have hα1 : α 1 = ⟨K 0 t₁ 0, K 0 t₁ 2⟩ := by
      rw [hαx, mul_one, add_sub_cancel]
    have hlevτ : K₁ 0 τ 1 =
        (1 - lam τ) * K 0 s₁ 1 + lam τ * K 0 t₁ 1 + bridgeLift L (v τ) := by
      rw [hK₁arc τ (hmst τ hτm), hcoord1, hhτ]
      rcases le_or_gt (v τ) (7 / 4) with h7 | h7
      · rw [hg₂0 τ h1 (by linarith), ha₂ τ h1 h4, hlam0 τ (by linarith)]
        ring_nf
      · rcases le_or_gt (v τ) (13 / 4) with h13 | h13
        · rw [hχ1 _ h7.le h13, hg₂def]
          ring
        · rw [hg₂0' τ (by linarith) h4, ha₂ τ h1 h4, hlam1 τ (by linarith)]
          ring_nf
    rw [hK₂arc τ hτm, hα0, hα1, hlevτ]
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
  refine ⟨K₂, Link.IsotopicB.trans hKK₁ hK₁K₂, fun τ hτ => ?_, ?_⟩
  · rw [hK₂out τ (hout τ (Or.inr ⟨by linarith [hτ.1], hτ.2⟩)), hK₁rest τ hτ]
  · have hc₁ : ∀ τ ∈ Icc s t, v τ ≤ 1 → K₂ 0 τ = K 0 (a τ) +
        bridgeLift L (v τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      intro τ hτ hv1
      rcases lt_or_eq_of_le hv1 with hlt | heq
      · have hτm : τ < m₀ := by
          by_contra hcon
          have := (hlev τ 1).2 (by rw [hm₀def] at hcon; linarith)
          linarith
        rw [hK₂out τ (hout τ (Or.inl ⟨hτ.1, hτm⟩)), hK₁arc τ hτ, hhτ, hχ0 _ (by linarith),
          zero_mul, zero_add]
      · rw [hK₂mid τ heq.ge (by linarith), hlam0 τ (by linarith), zero_smul, add_zero,
          ha₂ τ heq.ge (by linarith), hlam0 τ (by linarith), mul_zero, add_zero]
    have hc₃ : ∀ τ ∈ Icc s t, 4 ≤ v τ → K₂ 0 τ = K 0 (a τ) +
        bridgeLift L (v τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      intro τ hτ hv4
      rcases lt_or_eq_of_le hv4 with hlt | heq
      · have hτm : m₁ < τ := by
          by_contra hcon
          have := (hvle τ 4).2 (by rw [hm₁def] at hcon; linarith)
          linarith
        rw [hK₂out τ (hout τ (Or.inr ⟨hτm, by linarith [hτ.2]⟩)), hK₁arc τ hτ, hhτ,
          hχ0' _ (by linarith), zero_mul, zero_add]
      · rw [hK₂mid τ (by linarith) heq.ge, hlam1 τ (by linarith), one_smul,
          ha₂ τ (by linarith) heq.ge, hlam1 τ (by linarith), mul_one,
          show s₁ + (t₁ - s₁) = t₁ by ring]
        congr 1
        abel
    rw [hvdef] at ha₁ ha₃ hc₁ hc₃ hK₂mid
    rw [hlamdef, hvdef] at hK₂mid
    exact image_eq_bridgeCurve (k := K 0) (c := K₂ 0) (a := a) hs hst ht hf₁ hf₂ hf₁d hf₂d hγ₁ hγ₂
      ha.continuous hamono (haL s (by linarith)) (haR t (by linarith)) ha₁ ha₃ hc₁ hK₂mid hc₃

end BridgeArc

end Knot
