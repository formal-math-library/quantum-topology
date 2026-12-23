import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.RankOneShift
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ShiftRebase
import Canon.Lemmas.NegativeDefiniteFilling.DegreeShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.RankOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.TorsionChernClass

/-!
# The degree at every turn

On the triple of a pushed frame let `P` have square `q < 0` at the basepoint of the `m`-th turn,
let the domains without jump at the longitude of the middle family have value zero on a class of
triangles, and let the signature be `-1`.  A class of value `l` on `P` then has at the `i`-th
basepoint the shift `((l - 2 P(z_i))² / q + 1) / 4`, so a class of index zero at the top point
raises the absolute degree from the incoming to the outgoing diagram at that basepoint by this
number and twice its multiplicity there (Ozsváth and Szabó, Lemma 2.19 and Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasTriangleShift_at_pushPoint`: the shift
  at every turn.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.deg_sub_at_pushPoint`: the degree at every
  turn. -/

open scoped Manifold ContDiff Real

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
  FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w ε : ℝ} {hε : 0 < ε}

omit [Nonempty S] in
/-- A domain without jump at the middle circle of the longitude pairs to zero with every one. -/
theorem hasIntersectionPairing_zero_of_last (G : TriangleFrame S t) (hε' : ε < 1 / 2)
    (hr : ε ≤ G.radius) {z : S}
    {P R : S → ℤ} {pa pb pc ra rb rc : Fin (t + 1) → ℤ}
    (hP : HasPeriodicBoundary G.lower G.meridianSystem (G.middleSystem hε (by linarith)) z P
      pa pb pc)
    (hR : HasPeriodicBoundary G.lower G.meridianSystem (G.middleSystem hε (by linarith)) z R
      ra rb rc) (h0 : rc (Fin.last t) = 0) :
    HasIntersectionPairing G.lower G.meridianSystem (G.middleSystem hε (by linarith)) z P R 0 := by
  refine ⟨pa, pb, pc, ra, rb, rc, hP, hR, ?_⟩
  rw [sum_sum_eq_last (fun i j =>
    algebraicIntersection_meridian_middle_eq_zero G hε hε' hr (i := i) (j := j)), h0]
  ring

/-- **The shift at every turn.**  With square `q < 0`, signature `-1`, and value zero of the
domains without jump at the longitude, the shift is `((l - 2 P(z_i))² / q + 1) / 4`. -/
theorem hasTriangleShift_at_pushPoint (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a)
    (hi : i ≤ a) (ht : 0 < t) (hε' : ε < 1 / 2) (hr : ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith) (3 / 10)))
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m))
    (hT' : IsTwoHandleTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a i) 1)
    (hσ : IsTripleSignature (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m) (-1))
    {P : S → ℤ} {qP : ℤ}
    (hP : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m) P P qP) (hqP : qP < 0)
    {x θ v : SymmetricProductSpace S (t + 1)}
    {ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε (by linarith))) x θ v}
    {l : ℤ} (hl : HasTriangleChernPairing (pushPoint F w a m) ψ P l)
    (hnull : ∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem ((h.frame ha hm).middleSystem hε (by linarith))
      (pushPoint F w a m) R ra rb rc → rc (Fin.last t) = 0 →
      HasTriangleChernPairing (pushPoint F w a m) ψ R 0) :
    HasTriangleShift (pushPoint F w a i) 1 ψ
      ((((l - 2 * P (pushPoint F w a i) : ℤ) : ℚ) ^ 2 / qP + 1) / 4) := by
  set G := h.frame ha hm with hG
  set c := G.middleSystem hε (show ε ≤ 1 by linarith) with hc_def
  set zm := pushPoint F w a m
  set zi := pushPoint F w a i
  obtain ⟨pa, pb, pc, -, -, -, hp, -⟩ := id hP
  obtain ⟨hTi, -⟩ := id hT'
  have hmem : ∀ {z}, IsPointedTriple G.lower G.meridianSystem c z →
      z ∈ offTriple G.lower G.meridianSystem c := fun {z} hz hmem => by
    rcases hmem with (hmem | hmem) | hmem
    exacts [hz.2.1.2.2.2 hmem, hz.2.2.1.2.2.2 hmem, hz.2.2.2.1.2.2.2 hmem]
  have hzm := hmem hT
  have hzi := hmem hTi
  have hA := fun j k => algebraicIntersection_meridian_middle_eq_zero G hε hε' hr (i := j) (j := k)
  have hlast : pc (Fin.last t) ≠ 0 := fun h0 => hqP.ne <| by
    rw [hP.eq_sum (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT) hp hp (fun _ _ => rfl)
      fun _ _ => rfl, sum_sum_eq_last hA, h0]
    ring
  have hother : ∀ k, ∀ u ∈ cross F.radius, F.torus u ∉ range (c (Fin.castSucc k)) := by
    rintro k u hu ⟨r, hr'⟩
    simp only [c, G, IsPush.frame, TriangleFrame.middleSystem, Fin.snoc_castSucc, graphCircle,
      circleDescent] at hr'
    exact F.band_ne_torus k _ (abs_middleGraph_lt hε (by linarith) _) u hu hr'
  have hl' := hasTriangleChernPairing_rebase hzm hzi hp.2.1 hl
  refine hasTriangleShift_of_null hT' (hTi.hasQuadraticIndex (by omega))
    (AbsoluteGrading.hasFreeSides_of_isPointedTriple hTi) (isTripleSignature_rebase hzi hσ)
    (hasIntersectionPairing_rebase hP) hqP hl' fun T hTp => ?_
  obtain ⟨ta, tb, tc, htp⟩ := hTp
  set T₀ : S → ℤ := fun p => T p - T zm with hT₀
  have ht₀ : HasPeriodicBoundary G.lower G.meridianSystem c zm T₀ ta tb tc :=
    hasPeriodicBoundary_rebase htp
  refine ⟨pc (Fin.last t), tc (Fin.last t), hlast, ?_⟩
  set D := pc (Fin.last t) • T₀ - tc (Fin.last t) • P with hD
  have hDb : HasPeriodicBoundary G.lower G.meridianSystem c zm D
      (pc (Fin.last t) • ta + (-tc (Fin.last t)) • pa)
      (pc (Fin.last t) • tb + (-tc (Fin.last t)) • pb)
      (pc (Fin.last t) • tc + (-tc (Fin.last t)) • pc) := by
    simpa [D, sub_eq_add_neg, neg_smul] using
      ht₀.combination (pc (Fin.last t)) (-tc (Fin.last t)) hp
  have hD0 : (pc (Fin.last t) • tc + (-tc (Fin.last t)) • pc) (Fin.last t) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- a domain without jump at the longitude takes one value at all turns
  have hDi : D zi = 0 := by
    have e := h.domain_sub_eq ha (c := c)
      (Diag.isCurveFamily_of_isSmoothEmbedding (G.isSmoothEmbedding_middleSystem hε (by linarith) hr)
        (G.disjoint_middleSystem hε (by linarith) hr)) hg
      (by simp [c, G, IsPush.frame, TriangleFrame.middleSystem]; rfl)
      hother (jc := pc (Fin.last t) • tc + (-tc (Fin.last t)) • pc) (by exact hDb) hm hi
    rw [hD0, hDb.2.1] at e
    simpa using e
  have heq : (fun p => D p - D zi) =
      pc (Fin.last t) • T - tc (Fin.last t) • fun p => P p - P zi := by
    funext p
    simp only [D, T₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, htp.2.1]
    ring
  refine ⟨?_, ?_⟩
  · have := hasTriangleChernPairing_rebase hzm hzi hDb.2.1 (hnull _ _ _ _ hDb hD0)
    rwa [heq, hDi, mul_zero, sub_zero] at this
  · have := hasIntersectionPairing_rebase (z' := zi)
      (hasIntersectionPairing_zero_of_last G hε' hr hp hDb hD0)
    rwa [heq] at this

variable {Q K : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hε₁ : ε ≤ 1} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}

/-- **The degree at every turn.**  Between the diagrams of the pairs of the lower circles at the
`i`-th basepoint a class of index zero at the top point, of value `l` on `P` at the `m`-th and
multiplicity `n` at the `i`-th, raises the absolute degree by
`((l - 2 P(z_i))² / q + 1) / 4 + 2 n`. -/
theorem deg_sub_at_pushPoint (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a) (hi : i ≤ a)
    (ht : 0 < t) (hr : ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε₁
      (3 / 10)))
    {hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε₁}
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε₁ k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple hs hS hc)}
    {hz : pushPoint F w a i ∈ Δ.marked}
    {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {A₁ B₁ : Set M₁} {ι₁ : S → M₁}
    {d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2) → ∀ z, u z = u 0}
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε₁) (pushPoint F w a m))
    (hT' : IsTwoHandleTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε₁) (pushPoint F w a i) 1)
    (hσ : IsTripleSignature (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε₁) (pushPoint F w a m) (-1))
    {P : S → ℤ} {qP : ℤ}
    (hP : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε₁) (pushPoint F w a m) P P qP) (hqP : qP < 0)
    {θ : SymmetricProductSpace S (t + 1)}
    (hθ : IsTopIntersectionPoint (range ∘ (h.frame ha hm).meridianSystem)
      (range ∘ (h.frame ha hm).middleSystem hε hε₁) (pushPoint F w a i) θ)
    {x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator}
    {y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator}
    {ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε₁)) x.1 θ y.1}
    {l : ℤ} (hl : HasTriangleChernPairing (pushPoint F w a m) ψ P l)
    (hnull : ∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem ((h.frame ha hm).middleSystem hε hε₁)
      (pushPoint F w a m) R ra rb rc → rc (Fin.last t) = 0 →
      HasTriangleChernPairing (pushPoint F w a m) ψ R 0)
    {n : ℤ}
    (hμ : IsTriangleIndex (range ∘ (h.frame ha hm).lower) (range ∘ (h.frame ha hm).meridianSystem)
      (range ∘ (h.frame ha hm).middleSystem hε hε₁) ψ 0)
    (hn : IsTriangleMultiplicity (pushPoint F w a i) ψ n) :
    deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁) y -
        deg (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀) x =
      (((l - 2 * P (pushPoint F w a i) : ℤ) : ℚ) ^ 2 / qP + 1) / 4 + 2 * n := by
  obtain ⟨s, hsx, -⟩ := SpinClass.existsUnique_mem_spinGenerators _ x
  obtain ⟨s', hsy, -⟩ := SpinClass.existsUnique_mem_spinGenerators _ y
  obtain ⟨p, -, hp⟩ := y.2.1
  have he : HasSameLowerHalf (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀)
      (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) := by
    refine ⟨fun (u : S) => ?_, rfl, rfl⟩
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S → S) u : ℂ →L[ℝ] ℂ).det
    rw [mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  have hr' :=
    hasTriangleShift_at_pushPoint h ha hm hi ht hs.lt_half hr hg hT hT' hσ hP hqP hl hnull
  suffices key : ∀ v, SymmetricProductSpace.mk p = v →
      ∀ (φ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
        (torus (range ∘ (h.frame ha hm).meridianSystem))
        (torus (range ∘ (h.frame ha hm).middleSystem hε hε₁)) x.1 θ v) {r : ℚ},
        v = y.1 → HasTriangleShift (pushPoint F w a i) 1 φ r →
        IsTriangleIndex (range ∘ (h.frame ha hm).lower) (range ∘ (h.frame ha hm).meridianSystem)
          (range ∘ (h.frame ha hm).middleSystem hε hε₁) φ 0 →
        IsTriangleMultiplicity (pushPoint F w a i) φ n →
        deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁) y -
          deg (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀) x = r + 2 * n from
    key _ hp ψ rfl hr' hμ hn
  rintro v rfl φ r hv hφr hφμ hφn
  exact hdeg.deg_sub_of_triangle
    (hasTorsionChernClass_of_isRationalHomologySphere o₀ hM₀ s)
    (hasTorsionChernClass_of_isRationalHomologySphere o₁ hM₁ s') hsx hsy (Nat.succ_pos t) he
    (h := rfl) (c := (h.frame ha hm).middleSystem hε hε₁) (fun _ _ => rfl) hT' hθ (p := p) hv hφr
    hφμ hφn

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
