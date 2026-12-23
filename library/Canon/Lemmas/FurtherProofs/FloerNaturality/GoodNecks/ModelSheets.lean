/-
The sheets of the discs of a split path on the torus side of the neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.BlockChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SheetSpread

/-!
# Sheets on the torus side of the neck

A disc of the split path is read, near a simple point on the torus side of the neck, by the sheet
through this point and the other points.  That a functional is carried by the sheet is a property of
the whole sheet.

## Main results

* `FurtherProofs.FloerNaturality.exists_isSheetReading`: the reading.
* `FurtherProofs.FloerNaturality.eventually_isCarried_iff`: the functional is carried by all or
  nothing of the sheet.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}

/-- **The reading of a disc by a sheet on the torus side.** -/
theorem exists_isSheetReading (hc : (c.coord 0).target = ball 0 4) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) (J : A.PathsOf)
    {u : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ u openStrip) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) {x : SymmetricProductSpace (ModelSurface c) D.d} {e : ModelSurface c}
    (hxe : appendPoint (x, e) = u q₀) (hex : e ∉ points x) (he : e ∈ torusSide c) :
    ∃ (φ : OpenPartialHomeomorph (SymmetricProductSpace (ModelSurface c) D.d) (Fin D.d → ℂ))
      (ψ : OpenPartialHomeomorph (ModelSurface c) ℂ)
      (K : ℝ × (Fin D.d → ℂ) × ℂ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (O : Set (ℝ × ℝ))
      (v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) D.d) (b : ℝ × ℝ → ModelSurface c),
      IsSheetReading (splitPath (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c) χ J.1) u φ ψ K v b O ∧ q₀ ∈ O ∧ v q₀ = x ∧ b q₀ = e ∧
      ((∀ᶠ e' in 𝓝 e, χ e' = χ e) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ φ.target, ∀ τ ∈ ψ.target,
        K (s, a, τ) = K (s, a, ψ e)) := by
  obtain ⟨φ, ψ, K, hφ, hψ, hx, hψe, hn, hK, hi, hτ⟩ :=
    exists_blockChart hc hAV hχ hχI hχ0 J he hex
  have hB : IsBlockChart (splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) χ J.1) φ ψ K := ⟨hφ, hψ, hn, hK, hi⟩
  obtain ⟨O, v, b, hq, hv, hb, hm, hvc, hbc, hr⟩ := hB.exists_isReading hu hq₀ hx hψe hxe
  exact ⟨φ, ψ, K, O, v, b, ⟨hB, hm, ⟨hvc, hbc⟩, hr⟩, hq, hv, hb, hτ⟩

/-- The reading by a sheet at a time with distinct points. -/
theorem exists_isSheetReading_of_nodup (hc : (c.coord 0).target = ball 0 4) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) (J : A.PathsOf)
    {u : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ u openStrip) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) (hn : (points (u q₀)).Nodup) {e : ModelSurface c}
    (he : e ∈ points (u q₀)) (heT : e ∈ torusSide c) :
    ∃ (φ : OpenPartialHomeomorph (SymmetricProductSpace (ModelSurface c) D.d) (Fin D.d → ℂ))
      (ψ : OpenPartialHomeomorph (ModelSurface c) ℂ)
      (K : ℝ × (Fin D.d → ℂ) × ℂ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (O : Set (ℝ × ℝ))
      (v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) D.d) (b : ℝ × ℝ → ModelSurface c),
      IsSheetReading (splitPath (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c) χ J.1) u φ ψ K v b O ∧ q₀ ∈ O ∧ b q₀ = e ∧
      ((∀ᶠ e' in 𝓝 e, χ e' = χ e) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ φ.target, ∀ τ ∈ ψ.target,
        K (s, a, τ) = K (s, a, ψ e)) := by
  obtain ⟨x, hx⟩ := exists_appendPoint_eq he
  rw [← hx, points_appendPoint, Multiset.nodup_cons] at hn
  obtain ⟨φ, ψ, K, O, v, b, hr, hqO, -, hb, hK⟩ := exists_isSheetReading hc hAV hχ hχI hχ0 J hu
    hq₀ hx hn.1 heT
  exact ⟨φ, ψ, K, O, v, b, hr, hqO, hb, hK⟩

variable {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A' : AnalyticData (modelDiagram D c hc hdis)} {J' : A'.PathsOf}
  {P : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin (D.d + 1) → ℂ) → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1) → Fin (D.d + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (D.d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {ρ R : ℝ} {ξ : StripSections (D.d + 1) p}
  {l : Lp (Fin (D.d + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace (ModelSurface c) D.d) (Fin D.d → ℂ)}
  {ψ : OpenPartialHomeomorph (ModelSurface c) ℂ}
  {K : ℝ × (Fin D.d → ℂ) × ℂ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)}
  {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) D.d} {b : ℝ × ℝ → ModelSurface c}
  {O : Set (ℝ × ℝ)}

/-- **A functional is carried by all or nothing of a sheet.** -/
theorem eventually_isCarried_iff (hp : 2 < p) (hp' : p ≠ ⊤) (hP : J'.1 = P)
    (hu : IsDisc A' J' x y u)
    (hΦ : IsDiscChart (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (lowerTorus (modelDiagram D c hc hdis)) (upperTorus (modelDiagram D c hc hdis))
      x.1 y.1 Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hl : ∀ ξ', l (linearisation Φ P ξ ξ') = 0)
    (h : IsSheetReading P (stripForm u) φ ψ K v b O) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ O) :
    ∀ᶠ q in 𝓝 q₀, (IsCarried Φ (CR.rep ξ) (stripForm u) l q (b q) ↔
      IsCarried Φ (CR.rep ξ) (stripForm u) l q₀ (b q₀)) := by
  subst hP
  have hK : ∀ q ∈ O, ContDiffAt ℝ ∞ K (q.1, φ (v q), ψ (b q)) := fun q hq =>
    h.isBlockChart.contDiffAt (h.isReading.subset hq).1
      ⟨φ.map_source (h.mem q hq).1, ψ.map_source (h.mem q hq).2.1⟩
  obtain ⟨B, hB, hBk⟩ := h.isReading.eventually_killsBlock_iff (A := A') hp hp' hu hΦ hsec hl hK hq₀
  filter_upwards [hB, h.isReading.isOpen.mem_nhds hq₀] with q hq hqO
  rw [h.isCarried_iff hΦ hsec hqO, h.isCarried_iff hΦ hsec hq₀]
  exact ⟨hBk q hq q₀ (mem_of_mem_nhds hB), hBk q₀ (mem_of_mem_nhds hB) q hq⟩

end FurtherProofs.FloerNaturality

end
