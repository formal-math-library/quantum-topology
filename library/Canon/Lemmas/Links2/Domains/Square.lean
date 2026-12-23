/-
The unit square between two horizontal and two vertical lines of the plane.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.Links2.Domains.AffineChart

/-!
# The unit square as a region

Two horizontal and two vertical lines cut the complex plane into nine regions, of which the unit
square is the one in the middle.

## Main results

* `Published2.Domains.exists_chart_square`: the lines cross at the corners of the square.
* `Published2.Domains.squareDomain_eq_of_mem`: the square is a region.
-/

noncomputable section

open Set Filter Topology Complex

open FloerAnalysis (curveUnion quadrantPoint)

namespace Published2.Domains

/-- The horizontal lines through the corners of the unit square. -/
def horizontal : Fin 2 → Set ℂ := ![{z | z.im = 0}, {z | z.im = 1}]

/-- The vertical lines through the corners of the unit square. -/
def vertical : Fin 2 → Set ℂ := ![{z | z.re = 0}, {z | z.re = 1}]

/-- The open unit square. -/
def openSquare : Set ℂ := Ioo 0 1 ×ℂ Ioo 0 1

open Classical in
/-- The two-chain that consists of the open unit square. -/
def squareDomain (z : ℂ) : ℤ := if z ∈ openSquare then 1 else 0

/-- The corners of the unit square from which its domain starts. -/
def startCorners : SymmetricProductSpace ℂ 2 := SymmetricProductSpace.mk ![0, 1 + I]

/-- The corners of the unit square at which its domain ends. -/
def endCorners : SymmetricProductSpace ℂ 2 := SymmetricProductSpace.mk ![1, I]

theorem mem_curveUnion_horizontal {z : ℂ} :
    z ∈ curveUnion horizontal ↔ z.im = 0 ∨ z.im = 1 := by
  simp [curveUnion, horizontal, Fin.exists_fin_two]

theorem mem_curveUnion_vertical {z : ℂ} :
    z ∈ curveUnion vertical ↔ z.re = 0 ∨ z.re = 1 := by
  simp [curveUnion, vertical, Fin.exists_fin_two]

theorem squareDomain_mk (s t : ℝ) :
    squareDomain (s + t * I) = if (0 < s ∧ s < 1) ∧ 0 < t ∧ t < 1 then 1 else 0 := by
  simp [squareDomain, openSquare, mem_reProdIm]

open Classical in
/-- The corners of the square as zero-chains. -/
theorem count_corners (p : ℂ) :
    ((SymmetricProductSpace.points endCorners).count p : ℤ) = (if p = 1 ∨ p = I then 1 else 0) ∧
      ((SymmetricProductSpace.points startCorners).count p : ℤ) =
        if p = 0 ∨ p = 1 + I then 1 else 0 := by
  have h (a b : ℂ) (hab : a ≠ b) : ((SymmetricProductSpace.points
      (SymmetricProductSpace.mk ![a, b])).count p : ℤ) = if p = a ∨ p = b then 1 else 0 := by
    rw [FloerAnalysis.DomainBoundary.count_points_mk, Finset.card_filter, Fin.sum_univ_two]
    by_cases h1 : p = a
    · subst h1
      simp [hab.symm]
    · by_cases h2 : p = b
      · subst h2
        simp [hab]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  exact ⟨h _ _ (by simp [Complex.ext_iff]), h _ _ (by simp [Complex.ext_iff])⟩

open Classical in
/-- The corners of the square are crossings. -/
theorem count_corners_of_notMem {p : ℂ} (hp : p ∉ curveUnion horizontal ∩ curveUnion vertical) :
    ((SymmetricProductSpace.points endCorners).count p : ℤ) = 0 ∧
      ((SymmetricProductSpace.points startCorners).count p : ℤ) = 0 := by
  rw [mem_inter_iff, mem_curveUnion_horizontal, mem_curveUnion_vertical] at hp
  rw [(count_corners p).1, (count_corners p).2, if_neg, if_neg]
  · exact ⟨rfl, rfl⟩
  · rintro (rfl | rfl) <;> simp at hp
  · rintro (rfl | rfl) <;> simp at hp

/-- The lines cross at the corners of the square, in charts `p + s / 2 + t i / 2 ↦ e₁ s + e₂ t i`,
for two signs `e₁` and `e₂`. -/
theorem exists_chart_lines {p : ℂ} (hp : p ∈ curveUnion horizontal ∩ curveUnion vertical)
    {e₁ e₂ : ℤ}
    (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) :
    ∃ χ, Manifold3.IsCrossingChart univ (curveUnion horizontal) (curveUnion vertical) p χ ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (χ.symm z : ℂ)) L 0 ∧
        L.det = e₁ * e₂ / 4) ∧
      quadrantPoint χ 0 = (p.re + e₁ / 4 : ℝ) + (p.im + e₂ / 4 : ℝ) * I ∧
      quadrantPoint χ 1 = (p.re - e₁ / 4 : ℝ) + (p.im + e₂ / 4 : ℝ) * I ∧
      quadrantPoint χ 2 = (p.re - e₁ / 4 : ℝ) + (p.im - e₂ / 4 : ℝ) * I ∧
      quadrantPoint χ 3 = (p.re + e₁ / 4 : ℝ) + (p.im - e₂ / 4 : ℝ) * I := by
  have hp1 := mem_curveUnion_horizontal.1 hp.1
  have hp2 := mem_curveUnion_vertical.1 hp.2
  have hne : ∀ e : ℤ, e = 1 ∨ e = -1 → e ≠ 0 := by
    rintro _ (rfl | rfl) <;> decide
  have hAB (s t : ℝ) (hs : |s| < 1) (ht : |t| < 1) :
      (p + (s * (e₁ / 2 : ℝ) + t * ((e₂ / 2 : ℝ) * I)) ∈ curveUnion horizontal ↔ t = 0) ∧
        (p + (s * (e₁ / 2 : ℝ) + t * ((e₂ / 2 : ℝ) * I)) ∈ curveUnion vertical ↔ s = 0) := by
    have h1 : (p + (s * (e₁ / 2 : ℝ) + t * ((e₂ / 2 : ℝ) * I))).im = t * e₂ / 2 + p.im := by
      simp; ring
    have h2 : (p + (s * (e₁ / 2 : ℝ) + t * ((e₂ / 2 : ℝ) * I))).re = s * e₁ / 2 + p.re := by
      simp; ring
    have h (r q : ℝ) (e : ℤ) (hr : |r| < 1) (he : e = 1 ∨ e = -1) (hq : q = 0 ∨ q = 1) :
        r * e / 2 + q = 0 ∨ r * e / 2 + q = 1 ↔ r = 0 := by
      rw [abs_lt] at hr
      constructor
      · rintro (h | h) <;> rcases he with rfl | rfl <;> rcases hq with rfl | rfl <;>
          push_cast at h <;> linarith
      · rintro rfl
        simpa using hq
    rw [mem_curveUnion_horizontal, mem_curveUnion_vertical, h1, h2]
    exact ⟨h _ _ _ ht h₂ hp1, h _ _ _ hs h₁ hp2⟩
  obtain ⟨χ, hχ, ⟨L, hL, hd⟩, q0, q1, q2, q3⟩ :=
    exists_affineChart (by simpa using ⟨hne _ h₁, hne _ h₂⟩) hAB
  refine ⟨χ, hχ, ⟨L, hL, hd.trans (by simp; ring)⟩, ?_, ?_, ?_, ?_⟩
  · rw [q0, Complex.ext_iff]; constructor <;> simp <;> ring
  · rw [q1, Complex.ext_iff]; constructor <;> simp <;> ring
  · rw [q2, Complex.ext_iff]; constructor <;> simp <;> ring
  · rw [q3, Complex.ext_iff]; constructor <;> simp <;> ring

open Classical in
/-- The alternating sum of the coefficients of the square around a corner, in a chart that keeps the
orientation for `e = 1` and reverses it for `e = -1`, tells the corners of the two kinds apart. -/
theorem exists_chart_square {p : ℂ} (hp : p ∈ curveUnion horizontal ∩ curveUnion vertical) {e : ℤ}
    (he : e = 1 ∨ e = -1) :
    ∃ χ, Manifold3.IsCrossingChart univ (curveUnion horizontal) (curveUnion vertical) p χ ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (χ.symm z : ℂ)) L 0 ∧ L.det = e / 4) ∧
      squareDomain (quadrantPoint χ 1) + squareDomain (quadrantPoint χ 3) -
          squareDomain (quadrantPoint χ 0) - squareDomain (quadrantPoint χ 2) =
        e * ((SymmetricProductSpace.points endCorners).count p -
          (SymmetricProductSpace.points startCorners).count p) := by
  obtain ⟨χ, hχ, ⟨L, hL, hd⟩, q0, q1, q2, q3⟩ := exists_chart_lines hp (.inl rfl) he
  refine ⟨χ, hχ, ⟨L, hL, hd.trans (by simp)⟩, ?_⟩
  rw [q0, q1, q2, q3, squareDomain_mk, squareDomain_mk, squareDomain_mk, squareDomain_mk,
    (count_corners p).1, (count_corners p).2]
  have hc : (p = 0 ∨ p = 1 + I) ∨ p = 1 ∨ p = I := by
    rcases mem_curveUnion_horizontal.1 hp.1 with h | h <;>
      rcases mem_curveUnion_vertical.1 hp.2 with h' | h' <;> simp [Complex.ext_iff, h, h']
  rcases hc with (rfl | rfl) | rfl | rfl <;> rcases he with rfl | rfl <;> norm_num [Complex.ext_iff]

/-- The open square does not meet the lines. -/
theorem squareDomain_eq_zero {p : ℂ} (hp : p ∈ curveUnion horizontal ∪ curveUnion vertical) :
    squareDomain p = 0 := by
  refine if_neg fun ⟨⟨h0, h1⟩, h2, h3⟩ => ?_
  rw [mem_union, mem_curveUnion_horizontal, mem_curveUnion_vertical] at hp
  rcases hp with (h | h) | h | h <;> linarith

/-- The square is a region of the plane cut along the four lines. -/
theorem squareDomain_eq_of_mem {p q : ℂ} (hp : p ∉ curveUnion horizontal ∪ curveUnion vertical)
    (hq : q ∈ connectedComponentIn (curveUnion horizontal ∪ curveUnion vertical)ᶜ p) :
    squareDomain q = squareDomain p := by
  classical
  have hcont : ContinuousOn squareDomain (curveUnion horizontal ∪ curveUnion vertical)ᶜ := by
    intro z hz
    rw [mem_compl_iff, mem_union, mem_curveUnion_horizontal, mem_curveUnion_vertical] at hz
    have hloc : ∀ᶠ w in 𝓝 z, squareDomain w = squareDomain z := by
      by_cases hin : z ∈ openSquare
      · have ho : IsOpen openSquare := isOpen_Ioo.reProdIm isOpen_Ioo
        filter_upwards [ho.mem_nhds hin] with w hw
        simp [squareDomain, hw, hin]
      · have hcl : IsClosed (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := isClosed_Icc.reProdIm isClosed_Icc
        have hz' : z ∉ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun hz' => hin
          ⟨⟨lt_of_le_of_ne hz'.1.1 (by tauto), lt_of_le_of_ne hz'.1.2 (by tauto)⟩,
            lt_of_le_of_ne hz'.2.1 (by tauto), lt_of_le_of_ne hz'.2.2 (by tauto)⟩
        filter_upwards [hcl.isOpen_compl.mem_nhds hz'] with w hw
        have hw' : w ∉ openSquare := fun h => hw ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
        simp [squareDomain, hw', hin]
    exact (continuousAt_const.congr (EventuallyEq.symm hloc)).continuousWithinAt
  exact (isPreconnected_connectedComponentIn.constant (hcont.mono (connectedComponentIn_subset _ _))
    hq (mem_connectedComponentIn hp))

end Published2.Domains
