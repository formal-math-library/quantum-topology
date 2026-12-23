/-
Numbers of strips with the signs of spin structures and with those of a system of orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Basic

/-!
# Two counts of strips

If a coherent system of orientations gives every framing along the strips between two common points
the sign of the spin structures times a constant, then it counts the rigid strips between them as
the spin structures do, up to this constant.

## Main definitions and results

* `SpinFloer.HasConstantRatio`: the signs of the framings have a constant ratio.
* `SpinFloer.HasConstantRatio.signedCount_eq`: so do the numbers of strips.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {A₀ : SpinSubmanifold d T₀}
  {A₁ : SpinSubmanifold d T₁} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- Between `x` and `y` the system `o` gives each framing `e` times the sign of the spin
structures. -/
def HasConstantRatio (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) T₀ T₁)
    (x y : ↥(T₀ ∩ T₁)) (e : ℤˣ) : Prop :=
  ∀ (φ : WhitneyClass T₀ T₁ (x : M) y) (r : StripRep d M) (b : StripBorder d), r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      ∀ ε, HasFramingSign c sgn J x y r b ε ↔ o.sign φ J r b = e * ε

variable {c : Caps A₀ A₁} {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) T₀ T₁}
  {x y : ↥(T₀ ∩ T₁)} {e : ℤˣ}

namespace HasConstantRatio

/-- The signs of the orbits of strips have the same ratio. -/
theorem hasStripSign_iff (h : HasConstantRatio c sgn o x y e) {φ : WhitneyClass T₀ T₁ (x : M) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, M)} {ε : ℤ} :
    HasStripSign c sgn J φ O ε ↔ o.HasDiskSign J φ O (e * ε) :=
  ⟨fun ⟨hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, hε⟩ =>
    ⟨rfl, hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, (h φ r b hr.1 hb ε).1 hε⟩,
    fun ⟨_, hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, hε⟩ =>
    ⟨hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, (h φ r b hr.1 hb ε).2 hε⟩⟩

/-- The counted signs have the same ratio. -/
theorem diskSign_eq (h : HasConstantRatio c sgn o x y e) (φ : WhitneyClass T₀ T₁ (x : M) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, M)) :
    o.diskSign J φ O = e * stripSign c sgn J φ O := by
  classical
  have he : ∀ ε : ℤ, (e : ℤ) * (e * ε) = ε := fun ε => by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have h' : ∀ ε, o.HasDiskSign J φ O ε ↔ HasStripSign c sgn J φ O (e * ε) := fun ε => by
    rw [h.hasStripSign_iff, he]
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp only [Units.val_one, one_mul] at h' ⊢
    exact if_congr (h' 1) rfl (if_congr (h' (-1)) rfl rfl)
  · have h1 : ¬ (o.HasDiskSign J φ O 1 ∧ o.HasDiskSign J φ O (-1)) := fun h => by
      have := hasDiskSign_unique o h.1 h.2
      norm_num at this
    simp only [h', Units.val_neg, Units.val_one, neg_one_mul, neg_neg] at h1
    simp only [stripSign, CoherentOrientation.diskSign, h', Units.val_neg, Units.val_one,
      neg_one_mul, neg_neg]
    split_ifs with h2 h3 h3 <;> simp_all

/-- **The numbers of strips have the same ratio.** -/
theorem signedCount_eq (h : HasConstantRatio c sgn o x y e) :
    o.signedCount J x y (fun _ => True) = e * stripCount c sgn J x y := by
  simp only [CoherentOrientation.signedCount, stripCount, if_true, h.diskSign_eq]
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [finsum_neg_distrib]

end HasConstantRatio

end SpinFloer
