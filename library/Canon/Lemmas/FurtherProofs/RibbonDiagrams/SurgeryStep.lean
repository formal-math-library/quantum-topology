/-
Diagrams which differ by a surgery on a knot on the surface.
-/
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.LevelDiagrams

/-!
# Surgery steps

A surgery on a knot pushed off the surface of a diagram exchanges one upper circle, a meridian of
the knot, for one that meets it once, the framing, and keeps the other circles.  A surgery step is
such an exchange up to isotopies and handleslides off the basepoint.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsDualExchange`: the exchange of one circle.
* `FurtherProofs.RibbonDiagrams.IsSurgeryStep`: diagrams which differ by it.

## Main results

* `FurtherProofs.RibbonDiagrams.IsSurgeryStep.congr`: only the diagrams up to level ones matter.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV
open HeegaardFloer (velocity)

section Exchange

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {avoid : Set X} {n m : ℕ}

/-- The systems agree but for one circle, in place of which the second has a circle that crosses it
in one point and misses the others. -/
def IsDualExchange (avoid : Set X) (b g : Fin n → Circle → X) : Prop :=
  IsSystem avoid b ∧ IsSystem avoid g ∧ ∃ j, (∀ i, i ≠ j → g i = b i) ∧
    (∃ p, range (b j) ∩ range (g j) = {p}) ∧
    ∀ s t, b j s = g j t → ((starRingEnd ℂ) (velocity (b j) s) * velocity (g j) t).im ≠ 0

variable {b g : Fin n → Circle → X}

/-- A diffeomorphism carries an exchange to an exchange. -/
theorem IsDualExchange.map [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y]
    (h : IsDualExchange avoid b g) (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsDualExchange (φ '' avoid) (fun i => φ ∘ b i) fun i => φ ∘ g i := by
  obtain ⟨hb, hg, j, hj, ⟨p, hp⟩, hx⟩ := h
  refine ⟨hb.map φ, hg.map φ, j, fun i hi => congrArg (φ ∘ ·) (hj i hi),
    ⟨φ p, ?_⟩, fun s t hst => ?_⟩
  · rw [range_comp, range_comp, ← image_inter (f := φ) φ.injective, hp, image_singleton]
  · have hst' : b j s = g j t := φ.injective hst
    rw [velocity_comp (hb.isSmoothEmbedding j).contMDiff φ.contMDiff,
      velocity_comp (hg.isSmoothEmbedding j).contMDiff φ.contMDiff, hst']
    exact (im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g j t) : ℂ →L[ℝ] ℂ) (velocity (b j) s)
      (velocity (g j) t)).trans_ne (mul_ne_zero (det_mfderiv_ne_zero φ _) (hx s t hst'))

/-- An exchange with another name for the index. -/
theorem isDualExchange_cast (h : m = n) (hx : IsDualExchange avoid b g) :
    IsDualExchange avoid (fun i => b (Fin.cast h i)) fun i => g (Fin.cast h i) := by
  subst h
  exact hx

end Exchange

/-- The diagram `D'` is that of a surgery on a knot in the manifold of `D`: on one surface their
lower circles are joined, and an exchange leads from circles joined with the upper circles of `D`
to circles joined with those of `D'`. -/
def IsSurgeryStep (D D' : PointedDiagram) : Prop :=
  ∃ (h : D.d = D'.d) (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (b g : Fin D.d → Circle → D'.Surface),
    IsOrientationPreservingOn φ univ ∧ φ '' range D.w = range D'.w ∧
      SystemsJoined (range D'.w) (fun i => φ ∘ D.lower i) (fun i => D'.lower (Fin.cast h i)) ∧
      SystemsJoined (range D'.w) (fun i => φ ∘ D.upper i) b ∧ IsDualExchange (range D'.w) b g ∧
      SystemsJoined (range D'.w) g fun i => D'.upper (Fin.cast h i)

variable {D D' D₁ D₁' : PointedDiagram}

/-- **Surgery steps only see the diagrams up to level ones.** -/
theorem IsSurgeryStep.congr (h : IsSurgeryStep D D') (hD : AreLevel D₁ D) (hD' : AreLevel D' D₁') :
    IsSurgeryStep D₁ D₁' := by
  obtain ⟨hd, φ, b, g, hφ, hw, hl, hb, hx, hg⟩ := h
  obtain ⟨hd₁, ψ, hψ, hwψ, hlψ, huψ⟩ := hD
  obtain ⟨hd₂, χ, hχ, hwχ, hlχ, huχ⟩ := hD'
  have hcomp : ((ψ.trans φ).trans χ) '' range D₁.w = range D₁'.w := by
    rw [← hwχ, ← hw, ← hwψ, image_image, image_image]
    rfl
  have first : ∀ {γ : Fin D₁.d → Circle → D₁.Surface} {γ' : Fin D.d → Circle → D.Surface}
      {γ'' : Fin D.d → Circle → D'.Surface},
      SystemsJoined (range D.w) (fun i => ψ ∘ γ i) (fun i => γ' (Fin.cast hd₁ i)) →
      SystemsJoined (range D'.w) (fun i => φ ∘ γ' i) γ'' →
      SystemsJoined (range D₁'.w) (fun i => ((ψ.trans φ).trans χ) ∘ γ i)
        fun i => χ ∘ γ'' (Fin.cast hd₁ i) := by
    intro γ γ' γ'' h h'
    have h1 := h.map φ
    rw [hw] at h1
    have h2 := (h1.trans (systemsJoined_cast hd₁ h')).map χ
    rw [hwχ] at h2
    exact h2
  refine ⟨(hd₁.trans hd).trans hd₂, (ψ.trans φ).trans χ, fun i => χ ∘ b (Fin.cast hd₁ i),
    fun i => χ ∘ g (Fin.cast hd₁ i), fun x _ => ?_, hcomp, ?_, first huψ hb, ?_, ?_⟩
  · exact BP.det_mfderiv_comp_pos (f := φ ∘ ψ) (g := χ)
      ((ψ.trans φ).mdifferentiable (by simp) x) (χ.mdifferentiable (by simp) _)
      (BP.det_mfderiv_comp_pos (f := ψ) (g := φ) (ψ.mdifferentiable (by simp) x)
        (φ.mdifferentiable (by simp) _) (hψ _ trivial) (hφ _ trivial)) (hχ _ trivial)
  · exact (first hlψ hl).trans (systemsJoined_cast (hd₁.trans hd) hlχ)
  · have := isDualExchange_cast hd₁ (hx.map χ)
    rwa [hwχ] at this
  · have := systemsJoined_cast hd₁ (hg.map χ)
    rw [hwχ] at this
    exact this.trans (systemsJoined_cast (hd₁.trans hd) huχ)

end FurtherProofs.RibbonDiagrams

end
