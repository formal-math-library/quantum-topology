/-
The points of the disc off the squares of a triangle outside squares.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.OffSquares

/-!
# The points off the squares

A triangle outside squares solves the equation at the points of the open disc that lie off the
squares in one of the two charts.  When the squares avoid the points off finite sets in the charts,
these points eventually fill the open disc off a finite set.

## Main definitions

* `FurtherProofs.NeckTriangles.discCoord`: the coordinates of a point of the disc in a chart.
* `FurtherProofs.NeckTriangles.goodPoints`: the points off the squares.

## Main results

* `FurtherProofs.NeckTriangles.IsTriangleOffSquares.contMDiffAt_and_equation`: the equation there.
* `FurtherProofs.NeckTriangles.eventually_closedBall_subset_goodPoints`: they fill the disc.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FamilySpace (Family)

/-- The coordinates of a point of the open disc in the chart turned by `r`. -/
def discCoord (r z : ℂ) : ℝ × ℝ :=
  ((stripInv (r⁻¹ * z)).re, (stripInv (r⁻¹ * z)).im)

section Coordinates

variable {r : ℂ} (hr : ‖r‖ = 1)

include hr

/-- They lie in the open strip. -/
theorem discCoord_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    discCoord r z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have hn : ‖r⁻¹ * z‖ < 1 := by simpa [hr] using hz
  exact ⟨⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩, mem_univ _⟩

/-- The point with these coordinates is the given one. -/
theorem discChart_discCoord {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    discChart r ((discCoord r z).1 + (discCoord r z).2 * I) = z := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have hn : ‖r⁻¹ * z‖ < 1 := by simpa [hr] using hz
  rw [discCoord, re_add_im, discChart, stripMap_stripInv hn, mul_inv_cancel_left₀ hr0]

/-- The coordinates of a point over the open strip are the given ones. -/
theorem discCoord_discChart {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    discCoord r (discChart r (p.1 + p.2 * I)) = p := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  rw [discCoord, discChart, inv_mul_cancel_left₀ hr0,
    stripInv_stripMap (re_coord_mem (prod_mono Ioo_subset_Icc_self subset_rfl hp))]
  simp

/-- They depend continuously on the point. -/
theorem continuousOn_discCoord : ContinuousOn (discCoord r) (ball 0 1) := by
  refine (continuous_re.prodMk continuous_im).comp_continuousOn (continuousOn_stripInv.comp
    (by fun_prop : Continuous fun z : ℂ => r⁻¹ * z).continuousOn fun z hz => ?_)
  have hn : ‖r⁻¹ * z‖ < 1 := by simpa [hr] using hz
  exact ⟨mem_closedBall_zero_iff.2 hn.le, fun h => by
    rcases h with h | h <;> rw [h] at hn <;> simp at hn⟩

end Coordinates

/-- The points of the open disc that lie farther than `ε` from the puncture and off the squares
about the points `Z₁ a` in the strip, or before the time `-c` and off the squares about the points
`Z₂ a` in the chart at `-1`. -/
def goodPoints (ε c δ : ℝ) {ι₁ ι₂ : Type*} (Z₁ : ι₁ → ℝ × ℝ) (Z₂ : ι₂ → ℝ × ℝ) : Set ℂ :=
  {z ∈ ball 0 1 | discCoord 1 z ∈ {p | ε < dist p 0} ∩ farFrom Z₁ δ ∨
    discCoord (-I) z ∈ {p | p.2 < -c} ∩ farFrom Z₂ δ}

/-- A point over the open strip far from the puncture and off the squares is one of them. -/
theorem discChart_one_mem_goodPoints {ε c δ : ℝ} {ι₁ ι₂ : Type*} {Z₁ : ι₁ → ℝ × ℝ}
    {Z₂ : ι₂ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h : p ∈ {p | ε < dist p 0} ∩ farFrom Z₁ δ) :
    discChart 1 (p.1 + p.2 * I) ∈ goodPoints ε c δ Z₁ Z₂ :=
  ⟨mem_ball_zero_iff.2 (norm_discChart_lt norm_one (by simpa using hp.1)),
    Or.inl (by rwa [discCoord_discChart norm_one hp])⟩

/-- So is one over an early point off the squares in the chart at `-1`. -/
theorem discChart_neg_I_mem_goodPoints {ε c δ : ℝ} {ι₁ ι₂ : Type*} {Z₁ : ι₁ → ℝ × ℝ}
    {Z₂ : ι₂ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h : p ∈ {p | p.2 < -c} ∩ farFrom Z₂ δ) :
    discChart (-I) (p.1 + p.2 * I) ∈ goodPoints ε c δ Z₁ Z₂ :=
  ⟨mem_ball_zero_iff.2 (norm_discChart_lt (by simp) (by simpa using hp.1)),
    Or.inr (by rwa [discCoord_discChart (by simp) hp])⟩

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- A triangle outside squares is smooth at these points and solves the equation there. -/
theorem IsTriangleOffSquares.contMDiffAt_and_equation {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {ε c A δ : ℝ} {ι₁ ι₂ : Type*}
    {Z₁ : ι₁ → ℝ × ℝ} {Z₂ : ι₂ → ℝ × ℝ} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {f : ℂ → SymmetricProductSpace D.Surface D.d}
    (hf : IsTriangleOffSquares e J ε c A δ Z₁ Z₂ x y v f)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J z p (J z p w) = -w) {z : ℂ}
    (hz : z ∈ goodPoints ε c δ Z₁ Z₂) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ f z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) f z I =
        J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) f z (1 : ℂ)) := by
  obtain ⟨hzb, h | h⟩ := hz
  · exact contMDiffAt_and_equation_of_cornerForm norm_one hJ hf.upper hzb
      ⟨Or.inl (discCoord_mem norm_one hzb).1.1, h⟩
  · exact contMDiffAt_and_equation_of_cornerForm (by simp) hJ hf.corner hzb h

/-- When the squares avoid the points off `B₁` and `B₂` in the two charts, the points off them
eventually contain a ball about each point of the open disc that is not in the image of these. -/
theorem eventually_closedBall_subset_goodPoints {ι₁ ι₂ : Type*} {Z₁ : ℕ → ι₁ → ℝ × ℝ}
    {Z₂ : ℕ → ι₂ → ℝ × ℝ} {δ : ℕ → ℝ} {ε c : ℝ}
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε → (turnCoord I p).2 < -c)
    {B₁ B₂ : Set (ℝ × ℝ)}
    (h₁ : ∀ p ∉ B₁, ∃ r > 0, ∀ᶠ n in atTop, closedBall p r ⊆ farFrom (Z₁ n) (δ n))
    (h₂ : ∀ p ∉ B₂, ∃ r > 0, ∀ᶠ n in atTop, closedBall p r ⊆ farFrom (Z₂ n) (δ n)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ ((fun p : ℝ × ℝ => discChart 1 (p.1 + p.2 * I)) '' B₁ ∪
      (fun p : ℝ × ℝ => discChart (-I) (p.1 + p.2 * I)) '' B₂)) :
    ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) := by
  have key : ∀ {r : ℂ}, ‖r‖ = 1 → ∀ {Q : Set (ℝ × ℝ)}, IsOpen Q → discCoord r z ∈ Q →
      ∀ {F : ℕ → Set (ℝ × ℝ)},
      (∃ r' > 0, ∀ᶠ n in atTop, closedBall (discCoord r z) r' ⊆ F n) →
      ∃ s > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall z s, w ∈ ball (0 : ℂ) 1 ∧
        discCoord r w ∈ Q ∩ F n := by
    rintro r hr Q hQ hzQ F ⟨r', hr', hev⟩
    obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (isOpen_ball.mem_nhds hz.1)
      (((continuousOn_discCoord hr).continuousAt (isOpen_ball.mem_nhds hz.1)).preimage_mem_nhds
        (inter_mem (hQ.mem_nhds hzQ) (closedBall_mem_nhds _ hr'))))
    exact ⟨s, hs, hev.mono fun n hn w hw => ⟨(hsub hw).1, (hsub hw).2.1, hn (hsub hw).2.2⟩⟩
  have hp := discCoord_mem norm_one hz.1
  have hpz := discChart_discCoord norm_one hz.1
  by_cases hd : ε < dist (discCoord 1 z) 0
  · obtain ⟨s, hs, hev⟩ := key norm_one (Q := {p | ε < dist p 0})
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)) hd
      (h₁ _ fun h => hz.2 (Or.inl ⟨_, h, hpz⟩))
    exact ⟨s, hs, hev.mono fun n hn w hw => ⟨(hn w hw).1, Or.inl (hn w hw).2⟩⟩
  · have hr : ‖(-I : ℂ)‖ = 1 := by simp
    have hturn : turnCoord I (discCoord 1 z) = discCoord (-I) z := by
      rw [discCoord, turnCoord, re_add_im, inv_one, one_mul,
        stripMap_stripInv (mem_ball_zero_iff.1 hz.1)]
      simp [discCoord, inv_neg]
    have hlt := hεc _ (prod_mono Ioo_subset_Icc_self subset_rfl hp)
      (fun h => hp.1.1.ne' (congrArg Prod.fst h)) (not_lt.1 hd)
    rw [hturn] at hlt
    obtain ⟨s, hs, hev⟩ := key hr (Q := {p | p.2 < -c}) (isOpen_lt continuous_snd continuous_const)
      hlt (h₂ _ fun h => hz.2 (Or.inr ⟨_, h, discChart_discCoord hr hz.1⟩))
    exact ⟨s, hs, hev.mono fun n hn w hw => ⟨(hn w hw).1, Or.inr (hn w hw).2⟩⟩

end FurtherProofs.NeckTriangles

end
