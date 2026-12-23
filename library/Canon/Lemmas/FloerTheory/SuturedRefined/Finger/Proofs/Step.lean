/-
Lemmas only: selected generators along a small finger.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Step
import Canon.Lemmas.FloerTheory.SuturedRefined.Finger.Proofs.Pair
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths

/-!
# Selected generators along a small finger

For small fingers at a tangency of circles with a witness the crossings before the birth have a
short shift along the bands to the crossings after it, apart from the two new ones.  Closed sets
of generators that correspond under the shift are partners in both directions.

## Main results

* `FarFloer.Sutured.eventually_hasSelectedPartners_finger`: one tangency.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Based
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FarFloer.Signs (IsTangencyAt IsBandShift IsTranslateBy)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ}
  {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ}

/-- **Selected generators along a small finger.**  A shift as short as wished along the bands
moves every generator before the birth to one after it, and closed sets that correspond under it
are partners in both directions. -/
theorem eventually_hasSelectedPartners_finger
    (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ)
    (hmaps : HasHatFingerMaps D G a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      ∃ T : D.Surface → D.Surface,
        IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T ∧
        (∀ x : (withCircles (isDiagramFamily_lower D) hX hxX).Generator,
          ∃ v : (withCircles (isDiagramFamily_lower D) hY hxY).Generator,
            IsTranslateBy D.lower T x.1 v.1) ∧
        ∀ (S : Set (withCircles (isDiagramFamily_lower D) hX hxX).Generator)
          (S' : Set (withCircles (isDiagramFamily_lower D) hY hxY).Generator),
          IsClassClosed S → IsClassClosed S' →
          (∀ x v, IsTranslateBy D.lower T x.1 v.1 → (x ∈ S ↔ v ∈ S')) →
            HasSelectedPartners (withCircles (isDiagramFamily_lower D) hX hxX)
                (withCircles (isDiagramFamily_lower D) hY hxY) S S' ∧
              HasSelectedPartners (withCircles (isDiagramFamily_lower D) hY hxY)
                (withCircles (isDiagramFamily_lower D) hX hxX) S' S := by
  obtain ⟨δ₀, hδ₀, hev⟩ := hmaps
  filter_upwards [eventually_fingerData hc₀ hQ hwit hG W (lt_min hδ hδ₀), hev]
    with c hdata hc hX hxX hY hxY
  obtain ⟨hadX, hadY, p, p', T, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, side, hu, hT, hcr, hW,
    hfar, hwQ, hcK, hK₀, hside⟩ := hdata hX hxX hY hxY
  have hwQ := subset_union_left.trans hwQ
  have hmono : ∀ ε, min δ δ₀ ≤ ε →
      IsBandShift G ε D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T := by
    intro ε hε x hx
    obtain ⟨hmem, i, s, s', h₁, h₂, h₃, h₄, h₅⟩ := hT x hx
    exact ⟨hmem, i, s, s', h₁, h₂, h₃.trans_le hε, h₄, h₅⟩
  obtain ⟨⟨θ, hbirth⟩, θ', hdeath⟩ :=
    hc hX hxX hY hxY hadX hadY T (hmono δ₀ (min_le_right _ _))
  refine ⟨T, hmono δ (min_le_left _ _), fun x => ?_, fun S S' hS hS' hcompat => ?_⟩
  · obtain ⟨E, rest, e, hold, -⟩ := hcr.exists_birthGeneratorEquiv
    obtain ⟨r, hr, hrx⟩ := x.2.1
    exact ⟨e (.inl x), r, hr, hrx, (hold x r hr hrx).symm⟩
  · have hXX := hasSelectedPartners_self hadX hS
    have hYY := hasSelectedPartners_self hadY hS'
    exact ⟨hasSelectedPartners_of_death hcr hfar hwQ hcK hK₀ hside hW hadX hS' hS hcompat hYY hXX
        hu (hsq _ hadY) hdeath,
      hasSelectedPartners_of_birth hcr hfar hwQ hcK hK₀ hside hW hadX hS' hS hcompat hYY hXX
        hu (hsq _ hadY) (hsq _ hadX) hbirth⟩

end FarFloer.Sutured

end
