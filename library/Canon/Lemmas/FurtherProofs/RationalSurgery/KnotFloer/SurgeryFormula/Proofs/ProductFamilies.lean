/-
Families of one wave over the cores of the tunnels and a curve in place of the meridian.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalDiagram

/-!
# Families of waves

A family has one wave over the core of every tunnel and a curve in place of the meridian; the
cores and the usual translates are examples.  If the curves stay out of the middle halves of the
bands of the tunnels, two such families with different waves meet only where the waves cross and
where the curves cross, and are transverse if the curves are.

## Main definitions

* `KnotFloer.SurgeryFormula.waveFamily`: the family.
* `KnotFloer.SurgeryFormula.MissesTunnels`: a curve out of the middle halves of the other bands.

## Main results

* `KnotFloer.SurgeryFormula.isCurveFamily_waveFamily`, `waveFamily_cases`, `crosses_waveFamily`,
  `crosses_lower_waveFamily`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv wave contDiff_wave periodic_wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

/-- The wave `v` over the cores of the tunnels with the curve `γ` in place of the meridian. -/
def waveFamily (F : WindingFrame S (t + 1)) (v : ℝ × ℝ) (γ : Circle → S) :
    Fin (t + 1) → Circle → S :=
  update (fun j => graphCircle (F.band j) (wave v)) F.μ γ

/-- The member at the meridian. -/
theorem waveFamily_self (v : ℝ × ℝ) (γ : Circle → S) : waveFamily F v γ F.μ = γ :=
  update_self ..

/-- The member at a tunnel. -/
theorem waveFamily_of_ne (v : ℝ × ℝ) (γ : Circle → S) {j : Fin (t + 1)} (hj : j ≠ F.μ) :
    waveFamily F v γ j = graphCircle (F.band j) (wave v) :=
  update_of_ne hj ..

/-- Its points. -/
theorem waveFamily_exp (v : ℝ × ℝ) (γ : Circle → S) {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) :
    waveFamily F v γ j (Circle.exp s) = F.band j (s, wave v s) := by
  rw [waveFamily_of_ne v γ hj]
  exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph (periodic_wave v)) s

/-- The translates of the second curve are the family of a wave. -/
theorem waveFamily_translate (δ : Circle → S) :
    waveFamily F (1 / 4, 0) δ = fractionalFamily F δ := by
  have h : wave (1 / 4, 0) = translateHeight := funext fun s => by
    simp [wave, translateHeight]
    ring
  funext j
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self, fractionalFamily_self]
  · refine funext fun u => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hj, fractionalFamily_exp δ hj, h]

/-- The cores are the family of the wave zero. -/
theorem waveFamily_core : waveFamily F 0 (F.core F.μ) = F.core := by
  funext j
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self]
  · refine funext fun u => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hj, F.core_exp]
    simp [wave]

/-- *A curve out of the middle halves of the bands of the tunnels.* -/
def MissesTunnels (F : WindingFrame S (t + 1)) (γ : Circle → S) : Prop :=
  ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → ∀ u, F.band j p ≠ γ u

/-- Curves in the band of the meridian miss the tunnels. -/
theorem missesTunnels_graphCircle {h : ℝ → ℝ} (hb : ∀ s, |h s| < 1) :
    MissesTunnels F (graphCircle (F.band F.μ) h) := fun j hj p hp u e =>
  hj (F.band_disjoint j F.μ p _ (hp.trans_lt (by norm_num)) (hb _) e)

/-- The curve of a fractional system misses the tunnels. -/
theorem IsFractionalSystem.missesTunnels {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
    {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) : MissesTunnels F γ :=
  fun _ hj _ hp u => D.curve.band_ne D.strands D.frame D.injective D.gap D.slots hj
    (hp.trans (by norm_num)) u

variable {v v' : ℝ × ℝ} {γ γ' : Circle → S}

/-- **Common points of two families** are crossings of the waves and of the curves. -/
theorem waveFamily_cases (hv : |v.1| + |v.2| ≤ 1 / 2) (hv' : |v'.1| + |v'.2| ≤ 1 / 2)
    (hγ : MissesTunnels F γ) (hγ' : MissesTunnels F γ') {i j : Fin (t + 1)} {u u' : Circle}
    (he : waveFamily F v γ i u = waveFamily F v' γ' j u') :
    i = j ∧ ((i ≠ F.μ ∧ ∃ s, u = Circle.exp s ∧ u' = Circle.exp s ∧ wave v s = wave v' s) ∨
      (i = F.μ ∧ γ u = γ' u')) := by
  have h1 : ∀ s, |wave v s| ≤ 1 / 2 := fun s => (abs_wave_le v s).trans hv
  have h2 : ∀ s, |wave v' s| ≤ 1 / 2 := fun s => (abs_wave_le v' s).trans hv'
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨s', rfl⟩ := Circle.exp_surjective u'
  rcases eq_or_ne i F.μ with rfl | hi
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [waveFamily_self, waveFamily_self] at he
      exact ⟨rfl, Or.inr ⟨rfl, he⟩⟩
    · rw [waveFamily_self, waveFamily_exp v' γ' hj] at he
      exact absurd he.symm (hγ j hj _ (h2 s') _)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self, waveFamily_exp v γ hi] at he
    exact absurd he (hγ' i hi _ (h1 s) _)
  rw [waveFamily_exp v γ hi, waveFamily_exp v' γ' hj] at he
  have hs := (h1 s).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hs' := (h2 s').trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  obtain rfl := F.band_disjoint i j _ _ hs hs' he
  obtain ⟨h3, k, hk⟩ := (F.isBand i).injective (s, wave v s) (s', wave v' s') hs hs' he
  simp only at h3 hk
  refine ⟨rfl, Or.inl ⟨hi, s, rfl, Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩, ?_⟩⟩
  rw [h3, show s' = s + (-k : ℤ) * (2 * π) by push_cast; linarith,
    (periodic_wave v').int_mul (-k) s]

variable [RiemannSurface S]

/-- The members are embedded. -/
theorem isSmoothEmbedding_waveFamily (hv : |v.1| + |v.2| < 1)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (j : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (waveFamily F v γ j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self]
    exact hγ
  · rw [waveFamily_of_ne v γ hj]
    exact (F.isBand j).isSmoothEmbedding_graph (contDiff_wave v) (periodic_wave v)
      fun s => (abs_wave_le v s).trans_lt hv

/-- **The family is a curve family.** -/
theorem isCurveFamily_waveFamily (hv : |v.1| + |v.2| ≤ 1 / 2)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (hoff : MissesTunnels F γ) :
    CurveFamily.IsCurveFamily (waveFamily F v γ) := by
  refine TorusChart.isCurveFamily (isSmoothEmbedding_waveFamily (hv.trans_lt (by norm_num)) hγ)
    fun i j hij => disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
  exact hij (waveFamily_cases hv hv hoff hoff hu'.symm).1

/-- **The lower circles are transverse to the family** if they are to the curve. -/
theorem crosses_lower_waveFamily (hv : |v.1| + |v.2| < 1)
    (hγ : ∀ i u w, F.lower i u = γ w →
      ((starRingEnd ℂ) (velocity (F.lower i) u) * velocity γ w).im ≠ 0) :
    CurveFamily.Crosses F.lower (waveFamily F v γ) := by
  intro i j u w he
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self] at he ⊢
    exact hγ i u w he
  · rw [waveFamily_of_ne v γ hj] at he ⊢
    exact F.im_lower_graph_ne_zero j (contDiff_wave v) (periodic_wave v)
      (fun r => (abs_wave_le v r).trans_lt hv) he

/-- **Two families of different waves are transverse** if their curves are. -/
theorem crosses_waveFamily (hv : |v.1| + |v.2| ≤ 1 / 2) (hv' : |v'.1| + |v'.2| ≤ 1 / 2)
    (hne : v ≠ v') (hγ : MissesTunnels F γ) (hγ' : MissesTunnels F γ')
    (hx : ∀ u w, γ u = γ' w → ((starRingEnd ℂ) (velocity γ u) * velocity γ' w).im ≠ 0) :
    CurveFamily.Crosses (waveFamily F v γ) (waveFamily F v' γ') := by
  intro i j u w he
  obtain ⟨rfl, ⟨hi, s, rfl, rfl, hs⟩ | ⟨rfl, he'⟩⟩ := waveFamily_cases hv hv' hγ hγ' he
  · have h1 : ∀ r, |wave v r| < 1 := fun r => (abs_wave_le v r).trans_lt (by linarith)
    have h2 : ∀ r, |wave v' r| < 1 := fun r => (abs_wave_le v' r).trans_lt (by linarith)
    rw [waveFamily_of_ne v γ hi, waveFamily_of_ne v' γ' hi,
      F.velocity_graph i (contDiff_wave v) (periodic_wave v) h1,
      F.velocity_graph i (contDiff_wave v') (periodic_wave v') h2, hs,
      (Isotopy.hasDerivAt_wave v s).deriv, (Isotopy.hasDerivAt_wave v' s).deriv]
    refine (F.isBand i).im_conj_mul_ne_zero (h2 s) ?_
    simp only [one_mul, mul_one]
    have h := Isotopy.wave_rotate_ne_zero (sub_ne_zero.2 hne.symm) (t := s)
      (by rw [Isotopy.wave_sub, hs, sub_self])
    rw [show (-(v' - v).2, (v' - v).1) = (-v'.2, v'.1) - (-v.2, v.1) from
      Prod.ext (by simp; ring) (by simp), Isotopy.wave_sub] at h
    exact h
  · rw [waveFamily_self, waveFamily_self]
    exact hx u w he'

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
