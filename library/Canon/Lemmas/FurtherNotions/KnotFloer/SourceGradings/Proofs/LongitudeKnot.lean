/-
The longitude of a zero surgery is the knot of the marked diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeTurn
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.SameDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.SurfacePush

/-!
# The knot of a marked diagram is the longitude

The knot of a marked diagram is isotopic to the longitude of every zero surgery on it, a circle of
the Heegaard surface.  For the longitude is moved through the two basepoints, which cut off an arc
that misses the lower circles and one that misses the upper circles.  With these arcs pushed into
the two handlebodies it has the same diagram as the knot.

## Main results

* `FurtherNotions.KnotFloer.exists_isotopic_longitude`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **A knot on the surface through the basepoints.**  The two basepoints cut a circle of the
surface into an arc that misses the lower circles and one that misses the upper circles.  Then the
knot on it is isotopic to every knot of the marked diagram. -/
theorem exists_isotopic_surfaceKnot {γ : Circle → D.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * π) (h₁ : ∀ t ∈ Icc a b, γ (Circle.exp t) ∉ circleSet D.lower)
    (h₂ : ∀ t ∈ Icc b (a + 2 * π), γ (Circle.exp t) ∉ circleSet D.upper)
    {K : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion (γ (Circle.exp b)))
      (fun _ => D.inclusion (γ (Circle.exp a))) K) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      Φ '' range (K 0) = D.inclusion '' range γ := by
  obtain ⟨K', hK'⟩ := exists_surfaceKnot D hγ
  obtain ⟨Ψ, hΨ, hd⟩ := exists_isKnotDiagram_pushed D hγ hab hba h₁ h₂ hK'
  obtain ⟨Φ, hΦ, hr⟩ := exists_isotopic_of_isKnotDiagram hK hd
  have hr' : range (K'.mapDiffeo Ψ 0) = Ψ '' (D.inclusion '' range γ) := by
    rw [← Circle.exp_surjective.range_comp γ, ← range_comp, ← range_comp]
    exact congrArg range (funext fun t => congrArg Ψ (hK' t))
  refine ⟨Φ.trans Ψ.symm, hΦ.trans hΨ.symm, ?_⟩
  have : (Φ.trans Ψ.symm : Y → Y) '' range (K 0) = Ψ.symm '' (Φ '' range (K 0)) := by
    rw [← image_comp]
    rfl
  rw [this, hr, hr', ← image_comp]
  convert image_id _
  exact funext Ψ.symm_apply_apply

variable {z : D.Surface} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {i j : Fin (D.genus + 1 - 1)} {P : D.Surface → ℤ}

/-- **The knot of a marked diagram is isotopic to the longitude** of every zero surgery on it. -/
theorem exists_isotopic_longitude {K K' : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K)
    (h : IsZeroSurgeryTriple D.lower D.upper c D.basepoint z i j P)
    (hK' : ∀ t, K' 0 t = D.inclusion (c j (Circle.exp t))) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      Φ '' range (K 0) = range (K' 0) := by
  have := compactSpace_surface D
  have hT := h.isTwoHandleTriple.1.1
  have hc := hT.2.2.2.1.1 j
  obtain ⟨s, t, m, hst, honce, hm, hside⟩ := h.crosses
  have hcr := hT.2.2.2.2.2.2.1 i j s t hst
  have hne : D.basepoint ≠ z := fun e => disjoint_left.1 hK.disjoint_basepoints
    (mem_range_self 0) ⟨0, congrArg D.inclusion e.symm⟩
  have hsub : offTriple D.lower D.upper c ⊆ (circleSet D.lower ∪ circleSet D.upper)ᶜ :=
    fun p hp h' => hp (Or.inl h')
  obtain ⟨φ, x, y, hφ, hxy, hyx, hl, hu, hends⟩ := exists_turned_circle (A := circleSet D.lower)
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hT.2.1.1 k).contMDiff.continuous).isClosed)
    hT.2.2.1.1 hT.2.2.1.2.1 hc hst honce
    (disjoint_of_meet_once h.isTwoHandleTriple.1.2 h.ncard_eq_one).2 hcr (fun h' => hm (Or.inl h'))
    hne (Int.cast_ne_zero.2 hcr) (hside.mono fun r hr =>
      ⟨connectedComponentIn_mono _ hsub hr.1, connectedComponentIn_mono _ hsub hr.2⟩)
  have hγ := isSmoothEmbedding_comp_surfaceDiffeomorph φ hc
  obtain ⟨Φ, hΦ, hr⟩ : ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      Φ '' range (K 0) = D.inclusion '' range (φ ∘ c j) := by
    rcases hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact exists_isotopic_surfaceKnot hγ hxy hyx hl hu (by rwa [comp_apply, comp_apply, hx, hy])
    · -- the circle run backwards
      let ν : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
        ⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩
      have hν : ∀ t, ν (Circle.exp (-t)) = Circle.exp t := fun t => by
        show (Circle.exp (-t))⁻¹ = _
        rw [Circle.exp_neg, inv_inv]
      have hν' : ∀ t, ν (Circle.exp t) = Circle.exp (-t) := fun t => by
        rw [← hν (-t), neg_neg]
      obtain ⟨Φ, hΦ, hr⟩ := exists_isotopic_surfaceKnot (hγ.comp_diffeomorph ν) (a := -y) (b := -x)
        (neg_lt_neg hxy) (by linarith) (fun t ht => by
          rw [comp_apply, hν']
          exact hl _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun t ht => by
          rw [comp_apply, hν', ← Circle.periodic_exp (-t)]
          exact hu _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (K := K) (by simpa only [comp_apply, hν, hx, hy] using hK)
      exact ⟨Φ, hΦ, by rw [hr, (show Surjective ν from ν.surjective).range_comp]⟩
  obtain ⟨Ψ, hΨ, hΨφ⟩ := exists_isotopic_extension D hφ
  refine ⟨Φ.trans Ψ.symm, hΦ.trans hΨ.symm, ?_⟩
  have e : (Φ.trans Ψ.symm : Y → Y) '' range (K 0) = Ψ.symm '' (Φ '' range (K 0)) := by
    rw [← image_comp]
    rfl
  have e' : range (K' 0) = D.inclusion '' range (c j) := by
    rw [← Circle.exp_surjective.range_comp (c j), ← range_comp]
    exact congrArg range (funext hK')
  rw [e, hr, e', ← range_comp, ← range_comp, ← range_comp]
  exact congrArg range (funext fun u => by
    simp only [comp_apply, ← hΨφ, Diffeomorph.symm_apply_apply])

end FurtherNotions.KnotFloer

end
