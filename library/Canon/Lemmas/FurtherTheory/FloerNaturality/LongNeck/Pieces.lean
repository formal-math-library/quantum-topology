/-
A triangle and a disc of a family of paths as pieces, and the glued equation of the long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Family
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# The pieces of a long neck

A triangle of a family `F` and a disc of a family of paths `S` that leaves its top vertex are two
nondegenerate pieces in joined chart families.  The family with `S` inserted at the top vertex of
`F` has in the glued chart the coefficients of the pieces on their sides.  So for every long neck
its equation has exactly one small zero near the spliced section, and it is regular.

## Main definitions

* `FloerAnalysis.IsTopPieces`: a triangle and a disc as pieces in joined charts.

## Main results

* `FloerAnalysis.IsTopPieces.exists_glued_coefficients`: the coefficients of the inserted family.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (Jets Coefficients)

/-- The time of the point of the disc at a point of the strip. -/
theorem stripTime_trianglePoint {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripTime (trianglePoint q) = q.2 := by
  rw [trianglePoint, stripTime, ← halfPlanePoint, halfPlanePoint_stripMap
    (exp_pi_I_mul_add_I_ne_zero (by simpa using hq.1.1) (by simpa using hq.1.2)),
    Complex.norm_exp, Real.log_exp, show ((π : ℂ) * Complex.I * (q.1 + q.2 * Complex.I)).re =
      -(π * q.2) by simp, neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v z : X}
  {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {u w : C(closedBall (0 : ℂ) 1, X)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ T₀ T' : ℝ}
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures k) p (Fin 0 → ℝ)}

/-- The triangle `u` of the family `F` and the disc `w` of the family of paths `S` that leaves its
top vertex are the two nondegenerate pieces `P` in joined chart families. -/
structure IsTopPieces (Tα Tβ Tγ : Set X) (x y v z : X) (F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (u w : C(closedBall (0 : ℂ) 1, X))
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures k) p (Fin 0 → ℝ)) :
    Prop where
  /-- The chart families are joined. -/
  joined : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R
  /-- The radius of the pieces. -/
  radius_eq : ∀ k, (P k).coeff.radius = ρ / 2
  /-- The pieces are nondegenerate. -/
  nondegenerate : ∀ k, (P k).IsNondegenerate
  /-- The leading coefficient of the triangle. -/
  lead_fst : ∀ q c, (P false).coeff.a q c =
    triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => F) q (0, c)
  /-- The term of order zero of the triangle. -/
  zero_fst : ∀ q c, (P false).coeff.b q c =
    scaledZero {0} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => F) q (0, c)
  /-- The leading coefficient of the disc. -/
  lead_snd : ∀ q c, (P true).coeff.a q c =
    Continuation.familyLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => S) q (0, c)
  /-- The term of order zero of the disc. -/
  zero_snd : ∀ q c, (P true).coeff.b q c =
    scaledZero ∅ (Continuation.familyZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => S) q (0, c)
  /-- The triangle is the zero of the first piece. -/
  sol_fst : ∀ q ∈ triangleStrip, stripForm u q = Φ₁ (q, rep (P false).sol q)
  /-- The disc is the zero of the second piece. -/
  sol_snd : ∀ q ∈ strip, stripForm w q = Φ₂ (q, rep (P true).sol q)

namespace IsTopPieces

variable (h : IsTopPieces Tα Tβ Tγ x y v z F S u w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P)
include h

/-- The pieces are joined. -/
theorem isJoinedPieces (hR₀ : R < R₀) (hp : 2 < p) (hp' : p ≠ ⊤) : IsJoinedPieces P R₀ :=
  h.joined.isJoinedPieces hR₀ rfl h.radius_eq h.zero_fst hp hp'

variable {J : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  (hF : ∀ ζ ∈ puncturedTriangle, ζ ∈ outgoingEnd T₀ → F ζ = J (stripCoordinate ζ))
  (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < -T', S t s = J s) (hT₀ : T₀ ≤ R) (hT' : T' ≤ R)
include hF hS hT₀ hT'

/-- **The glued coefficients** of the family with the strip inserted are those of the pieces on
their sides. -/
theorem exists_glued_coefficients (hR₀ : R < R₀) {T : ℝ} (hN : IsLongNeck vertexPunctures T)
    (hT : 2 * R₀ ≤ T) :
    ∃ c : Coefficients (puncturedMeasure (gluePunctures vertexPunctures T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ (max (P false).coeff.bound (P true).coeff.bound) 0 ∧
      (∀ q a, c.a q a = triangleLead (glueTop T Φ₁ Φ₂)
        (fun _ : EuclideanSpace ℝ (Fin 0) => insertTop T F fun s t => S t s) q (0, a)) ∧
      ∀ q a, c.b q a = scaledZero (gluePunctures vertexPunctures T) (triangleZero (glueTop T Φ₁ Φ₂)
        fun _ : EuclideanSpace ℝ (Fin 0) => insertTop T F fun s t => S t s) q (0, a) := by
  have hR := h.joined.fst.time_nonneg
  have hRT : R < T := by linarith
  set C' := gluePunctures vertexPunctures T
  have hs : ∀ k t q, scaleRatio (vertexPunctures k) C' t q *
      scale (vertexPunctures k) (moveTime t q) = scale C' q := fun k t q => by
    rw [scaleRatio, mul_assoc, mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one]
  obtain ⟨c, hca, hcb, hc⟩ := exists_gluedCoefficients P hN R₀ (by rw [h.radius_eq, h.radius_eq])
    (fun q a => triangleLead (glueTop T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => insertTop T F fun s t => S t s) q (0, a))
    (fun q a => scaledZero C' (triangleZero (glueTop T Φ₁ Φ₂)
      fun _ : EuclideanSpace ℝ (Fin 0) => insertTop T F fun s t => S t s) q (0, a)) fun k => by
    filter_upwards [ae_mem_puncturedStrip C'] with q hq hside a ha
    rw [puncturedStrip_glue rfl rfl T] at hq
    rw [h.radius_eq] at ha
    have hball : a ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 ha).trans_lt (half_lt_self h.joined.fst.radius_pos))
    have htime := stripTime_trianglePoint hq.1
    cases k
    · have ht : q.2 < 2 * T - R := by
        simp only [neckSide, cond_false, mem_Iic] at hside
        linarith
      have hfam : insertTop T F (fun s t => S t s) (trianglePoint q) = F (trianglePoint q) :=
        insertTop_eq_left hF hS (hT₀.trans hRT.le) (trianglePoint_mem hq) (by linarith)
      obtain ⟨e₁, e₂⟩ := h.joined.triangle_coefficients_left
        (J := fun _ : EuclideanSpace ℝ (Fin 0) => insertTop T F fun s t => S t s) hq ht
        (a := (0, a)) hball
      have hm : moveTime (glueShift T false) q = q := by simp [moveTime, glueShift]
      simp only [scaledZero]
      rw [h.lead_fst, h.zero_fst, hm, e₁, e₂, scaledZero, smul_smul,
        ← hs false (glueShift T false) q, hm]
      simp only [triangleLead, triangleZero, hfam]
      exact ⟨trivial, rfl⟩
    · simp only [neckSide, cond_true, mem_Ici] at hside
      have ht : R < q.2 := by linarith
      have hm : moveTime (glueShift T true) q = q + (0, -(2 * T)) := by
        ext <;> simp [moveTime, glueShift, sub_eq_add_neg]
      have hfam : insertTop T F (fun s t => S t s) (trianglePoint q) = S (q.2 - 2 * T) q.1 := by
        rw [insertTop_eq_right hF hS (hT'.trans_lt hRT) (trianglePoint_mem hq) (by linarith),
          htime, IsTriangleEnd.stripCoordinate_trianglePoint hq.1]
      have hmV : (q + (0, -(2 * T)), a) ∈ V₂ :=
        h.joined.snd.subset_source ⟨⟨by simpa using hq.1.1, mem_univ _⟩, hball⟩
      obtain ⟨e₁, e₂⟩ := h.joined.coefficients_right (T := T)
        (fun _ => insertTop T F (fun s t => S t s) (trianglePoint q)) (q := (q, a)) ht hmV
      simp only [scaledZero, triangleLead, triangleZero]
      rw [h.lead_snd, h.zero_snd, hm, e₁, e₂, scaledZero, smul_smul,
        ← hs true (glueShift T true) q, hm]
      constructor <;>
        simp [Continuation.familyLead, Continuation.familyZero, TR.chartLead, TR.chartZero,
          GLUB.chartA, GLUB.chartB, GLUB.flatPath, hfam, sub_eq_add_neg, vertexPunctures, C']
  exact ⟨c, hc, fun q a => by rw [hca], fun q a => by rw [hcb]⟩

end IsTopPieces

end FloerAnalysis
