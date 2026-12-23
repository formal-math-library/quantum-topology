/-
A coordinate of the turned rectangles along a curve of readings.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Transition
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BandPath
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnCorrespondence

/-!
# Coordinates read after a change of the strip

Along a differentiable curve of readings in one chart family, the value in a second family of the
rectangles at a moving point of the strip is differentiable.  When neither the height nor the
point moves, its derivative is that of the section carried by the change between the families.  For
the turn this computes the coordinates of the turned rectangles along the curve.

## Main results

* `FloerTheory.RectangleSigns.exists_hasDerivAt_movedValue`: the value at a moving point.
* `FloerTheory.RectangleSigns.exists_hasDerivAt_turnCoordinate`: **the coordinate of the turn**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {h : ℝ} {hh : 1 / 5 ≤ h}

/-- **The value at a moving point.**  The point under a moving point of a band moves differentiably,
and so does the value of the sections there read in a second chart family. -/
theorem exists_hasDerivAt_movedValue (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') {ξ : RectangleW d hh}
    {γ : ℝ → ℝ × RectangleW d hh} {t : ℝ} {η : RectangleW d hh} {s₀ : ℝ}
    (hγ : HasDerivAt γ (t, η) s₀) (hγ₀ : γ s₀ = (0, ξ)) {p₁ : ℝ × ℝ} {Z : ℝ → ℝ × ℝ}
    {Z' : ℝ × ℝ} (hZ : HasDerivAt Z Z' s₀) (hy : Z s₀ ∈ openStrip)
    (hm : ((p₁, Z s₀), Punctured.rep ξ (Z s₀)) ∈ turnDomain Φ V W')
    (hd : DifferentiableAt ℝ (Punctured.rep ξ) (Z s₀)) :
    ∃ (p : ℝ → ℝ × ℝ) (m : Fin d → ℂ),
      HasDerivAt (fun s => Ψ' (p₁, Φ (p s, Punctured.rep (γ s).2 (p s)))) m s₀ ∧
      (∀ᶠ s in 𝓝 s₀, p s ∈ openStrip ∧ bandPoint h (γ s).1 (p s) = Z s) ∧
      (t = 0 → Z' = 0 →
        m = turnField Φ Ψ' ((p₁, Z s₀), Punctured.rep ξ (Z s₀)) (Punctured.rep η (Z s₀))) := by
  have hh0 := pos_of_fifth_le hh
  have hδ : HasDerivAt (fun s => (γ s).1) t s₀ := hγ.fst
  have hδ₀ : (γ s₀).1 = 0 := by rw [hγ₀]
  have hZ₂ : HasDerivAt (fun s => (Z s).2) Z'.2 s₀ := hZ.snd
  obtain ⟨T, T', hT, hT₀, hTeq⟩ := exists_hasDerivAt_bandInverse (t₀ := (Z s₀).2) hh0 hδ hZ₂
    (by rw [hδ₀, abs_zero]; exact bandRadius_pos hh0) (by simp [hδ₀])
  set p : ℝ → ℝ × ℝ := fun s => ((Z s).1, T s)
  have hp : HasDerivAt p (Z'.1, T') s₀ := hZ.fst.prodMk hT
  have hp₀ : p s₀ = Z s₀ := Prod.ext rfl hT₀
  have hsnd : HasDerivAt (fun s => (γ s).2) η s₀ := hγ.snd
  have hrep := hasDerivAt_rep_moving (ξ := fun s => (γ s).2) hsnd hp
    (by rw [hγ₀, hp₀]; exact hd) (by rw [hp₀, Punctured.interior_strip_eq_openStrip]; exact hy)
  obtain ⟨hO, hτ, -⟩ := contDiffOn_pairChange hf hf'
  have hin : HasDerivAt (fun s => ((p₁, p s), Punctured.rep (γ s).2 (p s)))
      (((0 : ℝ × ℝ), (Z'.1, T')), fderiv ℝ (Punctured.rep (γ s₀).2) (p s₀) (Z'.1, T') +
        Punctured.rep η (p s₀)) s₀ :=
    ((hasDerivAt_const s₀ p₁).prodMk hp).prodMk hrep
  have hval := ((hτ.contDiffAt (hO.mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s₀ hin (by rw [hγ₀, hp₀])
  refine ⟨p, _, hval, ?_, fun ht hZ0 => ?_⟩
  · filter_upwards [hTeq, hZ.continuousAt.eventually_mem (isOpen_openStrip.mem_nhds hy)]
      with s hs hs'
    exact ⟨⟨hs'.1, mem_univ _⟩, Prod.ext rfl hs⟩
  have hw : HasDerivAt (fun s => rectangleBandWeight h (T s))
      (deriv (rectangleBandWeight h) (T s₀) * T') s₀ :=
    (contDiff_bandWeight.differentiable (by simp) (T s₀)).hasDerivAt.comp s₀ hT
  have hT' : T' = 0 := by
    have h1 := ((hT.add (hδ.mul hw)).congr_of_eventuallyEq
      (hTeq.mono fun s hs => hs.symm)).unique hZ₂
    simpa [ht, hZ0, hδ₀] using h1
  rw [hp₀, hT', hZ0]
  simp [turnField, Prod.mk_zero_zero]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {k : ℝ} {hk : 1 / 5 ≤ k}
  {hk' : 1 / 5 ≤ dualHeight k}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {ξ : RectangleW d hk'} {ξ' : RectangleW d hk}

/-- **The coordinate of the turned rectangles along a curve of readings.** -/
theorem exists_hasDerivAt_turnCoordinate {u : M}
    (hr : IsRectangleReading a b c e J u.1 hk' Φ Ψ 0 ξ)
    (hr' : IsRectangleReading b c e a (turnedFamily J) (turnPair u.1) hk Φ' Ψ' 0 ξ')
    {γ : ℝ → ℝ × RectangleW d hk'} {t : ℝ} {η : RectangleW d hk'} {s₀ : ℝ}
    (hγ : HasDerivAt γ (t, η) s₀) (hγ₀ : γ s₀ = (0, ξ)) (α : ℝ) {p₁ : ℝ × ℝ}
    (hp₁ : p₁ ∈ interior strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ∃ (G : ℝ → ℝ) (m : ℝ), HasDerivAt G m s₀ ∧
      (∀ᶠ s in 𝓝 s₀, ∀ w : M, IsRectangleReading a b c e J w.1 hk' Φ Ψ (γ s).1 (γ s).2 →
        rectangleCoordinate k Ψ' α p₁ ℓ (turnPair w.1) = G s) ∧
      (t = 0 → m = ℓ (turnField Φ Ψ'
        ((p₁, holoMap (turnStrip k) p₁), Punctured.rep ξ (holoMap (turnStrip k) p₁))
        (Punctured.rep η (holoMap (turnStrip k) p₁)))) := by
  have hk0 := pos_of_fifth_le hk
  have hh0 := pos_of_fifth_le hk'
  have hp : p₁ ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp₁
  obtain ⟨V, V', W, W', hf, hf', hdom⟩ := mem_turnDomain_reading hr hr'
  obtain ⟨_, _, _, _, V₁, W₁, ρ, R, hsm, hc, hu, -, hs, -⟩ := hr
  rw [hu, add_zero] at hsm
  have hδ : HasDerivAt (fun s => (γ s).1) t s₀ := hγ.fst
  have hδ₀ : (γ s₀).1 = 0 := by rw [hγ₀]
  set τ : ℝ → ℝ := fun s => dualHeight (dualHeight k + (γ s).1) - k with hτdef
  have hτ : HasDerivAt τ (-turnRate (dualHeight k) * t) s₀ :=
    ((hasDerivAt_dualHeight hh0).comp_of_eq s₀ (hδ.const_add (dualHeight k))
      (by rw [hδ₀, add_zero])).sub_const k
  have hτ₀ : τ s₀ = 0 := by simp [hτdef, hδ₀, dualHeight_dualHeight hk0]
  have hZd := ((contDiffAt_turnedBandPoint (k := k) (q := ((0 : ℝ), p₁)) hp).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s₀
      (hτ.prodMk (hasDerivAt_const s₀ p₁)) (by rw [hτ₀])
  set Z : ℝ → ℝ × ℝ := fun s => turnedBandPoint k (τ s, p₁) with hZdef
  have hZ₀ : Z s₀ = holoMap (turnStrip k) p₁ := by
    simp [hZdef, hτ₀, turnedBandPoint, bandPoint]
  have hy : Z s₀ ∈ openStrip := hZ₀ ▸ holoMap_turnStrip_mem hp
  obtain ⟨p, m, hval, hpe, hm0⟩ := exists_hasDerivAt_movedValue hf hf' hγ hγ₀
    (p₁ := p₁) (Z := Z) hZd hy (by rw [hZ₀]; exact (hdom p₁ hp₁).1)
    (((contDiffOn_section hc hs hsm).mono
      Punctured.openStrip_subset_puncturedStrip).contDiffAt
        (isOpen_openStrip.mem_nhds hy) |>.differentiableAt (by simp))
  refine ⟨fun s => α * (k + τ s) + ℓ (Ψ' (p₁, Φ (p s, Punctured.rep (γ s).2 (p s)))), _,
    ((hτ.const_add k).const_mul α).add (ℓ.hasFDerivAt.comp_hasDerivAt s₀ hval), ?_, fun ht => ?_⟩
  · filter_upwards [hpe] with s ⟨hps, hpZ⟩
    rintro w ⟨_, _, _, _, _, _, _, _, hsw, -, hw, -, hws, -⟩
    have hw₁ : (turnPair w.1).1 = k + τ s := by
      show dualHeight w.1.1 = _
      rw [hw, hτdef, add_sub_cancel]
    have hpos : 0 < k + τ s := hw₁ ▸ dualHeight_pos hsw.1
    show α * (turnPair w.1).1 + ℓ (Ψ' (p₁, stripForm (turnPair w.1).2
      (bandPoint k ((turnPair w.1).1 - k) p₁))) = _
    rw [hw₁, add_sub_cancel_left, stripForm_turnPair hpos
      (by rw [← hw₁]; exact (dualHeight_dualHeight hsw.1).symm)
      (Punctured.openStrip_subset_puncturedStrip
        (show bandPoint k (τ s) p₁ ∈ openStrip from ⟨hp.1, mem_univ _⟩)), holoMap_turnStrip_add,
      show holoMap (turnStrip k) (bandPoint k (τ s) p₁ + (0, -τ s)) = Z s from rfl, ← hpZ,
      hws.2 (p s) (openStrip_subset_rectangleStrip _ hps)]
  rw [hm0 ht (by rw [ht]; simp [Prod.mk_zero_zero]), hZ₀]
  simp [ht]

end FloerTheory.RectangleSigns

end
