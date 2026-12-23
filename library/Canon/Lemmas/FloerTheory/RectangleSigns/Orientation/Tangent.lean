/-
Tangents of curves of rectangles read in two chart families.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Transition
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart

/-!
# Tangents in two readings

The tangent of a curve of readings solves the linearised equation and has the derivative of the
height as first part.  Where that is zero, the tangent in a second family is the first one changed
at corresponding points.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.heightLinearization_tangent`: tangents are kernel
  vectors.
* `FloerTheory.RectangleSigns.rep_tangent_of_static`: tangents with constant height.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {h h' : ℝ} {hh : 1 / 5 ≤ h}
  {hh' : 1 / 5 ≤ h'} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ δ' : ℝ} {ξ : RectangleW d hh}
  {ξ' : RectangleW d hh'} {γ : ℝ → ℝ × RectangleW d hh} {γ' : ℝ → ℝ × RectangleW d hh'}
  {t t' : ℝ} {η : RectangleW d hh} {η' : RectangleW d hh'}

/-- **A tangent of a curve of readings solves the linearised equation.** -/
theorem IsRectangleSpace.heightLinearization_tangent (hS : IsRectangleSpace a b c e J x y z v M)
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ) (hγ₀ : γ 0 = (δ, ξ))
    (hγ : HasDerivAt γ (t, η) 0)
    (hev : ∀ᶠ s in 𝓝 0, ∃ w ∈ M, IsRectangleReading a b c e J w hh Φ Ψ (γ s).1 (γ s).2) :
    heightLinearization J hh Φ δ ξ (t, η) = 0 := by
  refine ((hS.hasStrictFDerivAt hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm).unique
    ((hasDerivAt_const (0 : ℝ) (0 : RectangleE d h)).congr_of_eventuallyEq ?_)
  filter_upwards [hev] with s hs
  obtain ⟨_, -, _, _, _, _, _, _, _, _, -, -, -, -, -, h0⟩ := hs
  exact h0

/-- A point moved with two translations that are constant to first order is constant to first
order. -/
theorem exists_hasDerivAt_band_static (hh₀ : 0 < h) {f f' : ℝ → ℝ} (hf : HasDerivAt f 0 0)
    (hf' : HasDerivAt f' 0 0) (hr : |f 0| < bandRadius h) {p : ℝ × ℝ} {t₀ : ℝ}
    (ht₀ : t₀ + f 0 * rectangleBandWeight h t₀ = p.2 + f' 0 * rectangleBandWeight h' p.2) :
    ∃ T : ℝ → ℝ, HasDerivAt T 0 0 ∧ T 0 = t₀ ∧
      ∀ᶠ s in 𝓝 0, bandPoint h (f s) (p.1, T s) = bandPoint h' (f' s) p := by
  have hP : HasDerivAt (fun s => p.2 + f' s * rectangleBandWeight h' p.2) 0 0 := by
    simpa using (hf'.mul_const (rectangleBandWeight h' p.2)).const_add p.2
  obtain ⟨T, T', hT, hT₀, hTe⟩ := exists_hasDerivAt_bandInverse hh₀ hf hP hr ht₀
  have hw : HasDerivAt (rectangleBandWeight h) (deriv (rectangleBandWeight h) t₀) (T 0) := by
    rw [hT₀]
    exact ((contDiff_bandWeight (h := h)).differentiable (by simp) t₀).hasDerivAt
  have he : T' * bandSpeed h (f 0) t₀ = 0 := by
    have h1 := hT.add (hf.mul (hw.comp 0 hT))
    have h2 := h1.unique (hP.congr_of_eventuallyEq hTe)
    simp only [Function.comp_apply, zero_mul, zero_add] at h2
    rw [bandSpeed]
    linear_combination h2
  have hs : bandSpeed h (f 0) t₀ ≠ 0 := fun h0 => by
    have := half_le_bandSpeed hh₀ hr t₀
    rw [h0] at this
    norm_num at this
  obtain rfl : T' = 0 := (mul_eq_zero.1 he).resolve_right hs
  exact ⟨T, hT, hT₀, hTe.mono fun s hs' => Prod.ext rfl hs'⟩

/-- **With constant height to first order the tangents are related by the change at corresponding
points.** -/
theorem rep_tangent_of_static (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ)
    (hr' : IsRectangleReading a b c e J q hh' Φ' Ψ' δ' ξ')
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) (rectangleStrip h))
    (hγ₀ : γ 0 = (δ, ξ)) (hγ₀' : γ' 0 = (δ', ξ'))
    (hγ : HasDerivAt γ (0, η) 0) (hγ' : HasDerivAt γ' (0, η') 0)
    (hev : ∀ᶠ s in 𝓝 0, ∃ w ∈ M, IsRectangleReading a b c e J w hh Φ Ψ (γ s).1 (γ s).2 ∧
      IsRectangleReading a b c e J w hh' Φ' Ψ' (γ' s).1 (γ' s).2)
    {p : ℝ × ℝ} (hp : p ∈ interior strip) :
    Punctured.rep η' p =
      fderiv ℝ (fun u => Ψ' (p, Φ (movePoint (bandBack h δ) (bandPoint h' δ' p), u)))
        (Punctured.rep ξ (movePoint (bandBack h δ) (bandPoint h' δ' p)))
        (Punctured.rep η (movePoint (bandBack h δ) (bandPoint h' δ' p))) := by
  obtain ⟨_, _, _, _, V, _, ρ, _, -, hc, -, hδ, hs, -⟩ := hr
  obtain ⟨_, _, _, _, _, W', _, _, -, hc', -, -, hs', -⟩ := hr'
  set p₀ := movePoint (bandBack h δ) (bandPoint h' δ' p)
  have hpo : p ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp
  have hp₀o : p₀ ∈ openStrip := hpo
  have hp₀ : p₀ ∈ interior strip := Punctured.interior_strip_eq_openStrip ▸ hp₀o
  have hpt : bandPoint h δ p₀ = bandPoint h' δ' p := bandPoint_bandBack hh hδ _
  have hf₀ : (γ 0).1 = δ := by rw [hγ₀]
  have hf₀' : (γ' 0).1 = δ' := by rw [hγ₀']
  have hf : HasDerivAt (fun s => (γ s).1) 0 0 := hγ.fst
  have hf' : HasDerivAt (fun s => (γ' s).1) 0 0 := hγ'.fst
  obtain ⟨T, hT, hT₀, hTe⟩ := exists_hasDerivAt_band_static (h' := h') hc.height_pos hf hf'
    (hf₀.symm ▸ hδ) (p := p) (t₀ := p₀.2) (by rw [hf₀, hf₀']; exact congrArg Prod.snd hpt)
  have hpm : HasDerivAt (fun s => (p.1, T s)) 0 0 := (hasDerivAt_const (0 : ℝ) p.1).prodMk hT
  have hpe : (p.1, T 0) = p₀ := Prod.ext rfl hT₀
  have hsnd : HasDerivAt (fun s => (γ s).2) η 0 := hγ.snd
  have hu := hasDerivAt_rep_moving (ξ := fun s => (γ s).2) hsnd hpm
    (by rw [hγ₀, hpe]
        exact ((hsm.mono fun y hy => openStrip_subset_rectangleStrip h hy).contDiffAt
          (isOpen_openStrip.mem_nhds hp₀o)).differentiableAt (by simp))
    (by rw [hpe]; exact hp₀)
  rw [map_zero, zero_add, hpe] at hu
  obtain ⟨r, hr₀, hle⟩ := hs.1
  have hV : (p₀, Punctured.rep ξ p₀) ∈ V := hc.subset_source
    ⟨openStrip_subset_rectangleStrip h hp₀o,
      mem_ball_zero_iff.2 ((hle p₀ (openStrip_subset_rectangleStrip h hp₀o)).trans_lt hr₀)⟩
  have hW : (p, Φ (p₀, Punctured.rep ξ p₀)) ∈ W' := by
    rw [← hs.2 p₀ (openStrip_subset_rectangleStrip h hp₀o), hpt]
    exact (inverse_reading hc' hs' (openStrip_subset_rectangleStrip h' hpo)).1
  have hτm : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (Ψ' ∘ fun z : (ℝ × ℝ) × (Fin d → ℂ) => (p, Φ z)) (p₀, Punctured.rep ξ p₀) :=
    (hc'.contMDiffOn_inverse.contMDiffAt (hc'.isOpen_target.mem_nhds hW)).comp
      (p₀, Punctured.rep ξ p₀) (contMDiffAt_const.prodMk
        (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)))
  have hτ : HasFDerivAt (fun z : (ℝ × ℝ) × (Fin d → ℂ) => Ψ' (p, Φ z)) _
      (p₀, Punctured.rep ξ p₀) :=
    ((contMDiffAt_iff_contDiffAt.1 hτm).differentiableAt (by simp)).hasFDerivAt
  have hfix := (hτ.comp (Punctured.rep ξ p₀) (hasFDerivAt_prodMk_right p₀ _)).fderiv
  have hcur := hτ.comp_hasDerivAt_of_eq (f := fun s => ((p.1, T s), Punctured.rep (γ s).2 (p.1, T s)))
    0 (hpm.prodMk hu) (by rw [hpe, hγ₀])
  have hleft : HasDerivAt (fun s => Punctured.rep (γ' s).2 p) (Punctured.rep η' p) 0 :=
    (rectangleEval hh' p).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ'.snd
  refine (hleft.unique (hcur.congr_of_eventuallyEq ?_)).trans
    (DFunLike.congr_fun hfix (Punctured.rep η p₀)).symm
  filter_upwards [hev, hTe] with s hw hse
  obtain ⟨w, -, ⟨_, _, _, _, _, _, _, _, -, -, -, -, hws, -⟩,
    ⟨_, _, _, _, _, _, _, _, -, hcw, -, -, hws', -⟩⟩ := hw
  have hin : (p.1, T s) ∈ rectangleStrip h :=
    openStrip_subset_rectangleStrip h ⟨hpo.1, mem_univ _⟩
  rw [← (inverse_reading hcw hws' (openStrip_subset_rectangleStrip h' hpo)).2, ← hse,
    hws.2 _ hin]
  rfl

end FloerTheory.RectangleSigns

end
