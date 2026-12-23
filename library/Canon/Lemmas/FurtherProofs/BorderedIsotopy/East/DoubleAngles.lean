/-
The arguments of a double sheet of a twisted curve on the axis.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleAngles
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleSheetLog

/-!
# Rays of a double sheet

Near the puncture of the surface and outside its own punctures a double sheet of a twisted curve
runs on the axis along the rays of the diagram, so its arguments there are among finitely many.

## Main results

* `BorderedFloer.Isotopy.East.IsDoubleSheet.exists_angles`: the two arguments.
-/

open scoped Manifold Topology Real ComplexConjugate

open Set Filter Metric HeegaardFloer SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy.East.IsDoubleSheet

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {t R p q : ℝ} {τ : ℂ → X}

/-- **The arguments on the axis beyond the punctures are arguments of rays.** -/
theorem exists_angles (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {r : ℝ} (hpr : p < r) (hqr : q < r)
    (hrR : 2 * r + |q - p| ≤ R)
    (hnear : ∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, u (τ z) ∈ H.endChart.source)
    (hheight : ∀ s : ℝ, p * q / r < |s| → |s| < r → τ s ∈ E → s = p ∨ s = -q)
    {θ a b γ : ℝ} {G : ℂ → ℂ}
    (hG : ∀ z ∈ annulus (p * q / r) r, G (conj z) = conj (G z))
    (hform : ∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, τ z ∉ E →
      H.endChart (u (τ z)) =
        Complex.exp ((θ : ℂ) * Complex.I + doubleLog p q a b γ z + G z)) :
    ∃ c c' : Fin (4 * k),
      Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((H.angle c : ℂ) * Complex.I) ∧
      Complex.exp (((θ + π * (a + b - γ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((H.angle c' : ℂ) * Complex.I) := by
  obtain ⟨hp, hq⟩ := hτ.pos
  have hr : 0 < r := hp.trans hpr
  have hr₁p : p * q / r < p := (div_lt_iff₀ hr).2 (mul_lt_mul_of_pos_left hqr hp)
  have hr₁q : p * q / r < q := (div_lt_iff₀ hr).2 (by
    rw [mul_comm p q]; exact mul_lt_mul_of_pos_left hpr hq)
  have key : ∀ (s T : ℝ), p * q / r < |s| → |s| < r → s ≠ p → s ≠ -q →
      (doubleLog p q a b γ s).im = T → ∃ c : Fin (4 * k),
        Complex.exp (((θ + T : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((H.angle c : ℂ) * Complex.I) := fun s T h1 h2 h3 h4 hT => by
    have hsA : (s : ℂ) ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im} :=
      ⟨by simpa [annulus] using ⟨h1, h2⟩, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    have hsD := annulus_subset_doubleDomain hp hq hr hrR hsA
    have hE : τ s ∉ E := fun e => (hheight s h1 h2 e).elim h3 h4
    obtain ⟨hP, -⟩ := hτ.lifts _ hsD
    obtain ⟨c, hc⟩ := EastInfinity.exists_angle_of_mem_curves (hnear _ hsA)
      (fun e => hE ((h.eq_puncture_iff _).1 e))
      ((h.boundary _ ⟨((IsDoubleSheet.mem_boundary_iff hτ) h hR hsD).2 (by simp),
        fun h' => h'.elim hP hE⟩).imp And.right And.right)
    refine ⟨c, ?_⟩
    have hGi : (G s).im = 0 := by
      have := hG _ hsA.1
      rw [Complex.conj_ofReal] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    set W := (θ : ℂ) * Complex.I + doubleLog p q a b γ s + G s
    have hW : W = (W.re : ℂ) + ((θ + T : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp [W, hT, hGi])
    rw [hform _ hsA hE, Complex.norm_exp] at hc
    nth_rw 1 [show (θ : ℂ) * Complex.I + doubleLog p q a b γ s + G s = W from rfl, hW,
      Complex.exp_add, ← Complex.ofReal_exp] at hc
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hc
  have hleft : ∀ w : ℝ, w < -q → (doubleLog p q a b γ w).im = π * (a + b - γ) := fun w hw => by
    simp [doubleLog, upperLog_im_of_neg (z := (w : ℂ) - p) (by simp) (by simp; linarith),
      upperLog_im_of_neg (z := (w : ℂ) + q) (by simp) (by simp; linarith),
      upperLog_im_of_neg (z := (w : ℂ)) (by simp) (by simp; linarith)]
    ring
  obtain ⟨c, hc⟩ := key ((p + r) / 2) 0
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    (by linarith) (by linarith) ((doubleLog_im_ofReal hp hq a b γ).1 (by linarith))
  obtain ⟨c', hc'⟩ := key (-((q + r) / 2)) (π * (a + b - γ))
    (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith) (by linarith) (hleft _ (by linarith))
  exact ⟨c, c', by simpa using hc, hc'⟩

end BorderedFloer.Isotopy.East.IsDoubleSheet
