import Canon.Lemmas.Skein.RogerYang.Independence.LaurentTrace
import Canon.Published2.DecoratedRepresentation

/-!
# Framed representations

A framed representation of the proofs has one sign for each deck transformation and each cusp. Up
to the choice of these signs it is a decorated representation that is generic for the
triangulation.

## Main results

* `Published2.Links.RogerYang.exists_isFramed_iff`
* `Published2.Links.RogerYang.edgeDet_eq`
-/

open FareySet IdealTriangulation Skein.RogerYang Matrix
open scoped MatrixGroups

namespace Published2.Links.RogerYang

variable {S E G C K : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  (T : IdealTriangulation G p cusp K)

/-- Two vectors of the plane are independent when their determinant is not zero. -/
theorem linearIndependent_iff_cuspDet {u w : Fin 2 → ℂ} :
    LinearIndependent ℂ ![u, w] ↔ cuspDet u w ≠ 0 := by
  have h := (linearIndependent_rows_iff_isUnit (A := of ![u, w])).trans
    ((isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)
  rw [det_fin_two] at h
  refine h.trans (Iff.of_eq (congrArg (· ≠ 0) ?_))
  simp [cuspDet, mul_comm]

/-- **A representation and vectors at the cusps are framed, for some signs, if and only if** they
form a decorated representation that is generic for the triangulation. -/
theorem exists_isFramed_iff {r : G →* SL(2, ℂ)} {v : C → Fin 2 → ℂ} :
    (∃ ε : G → C → ℂ, (∀ a c, ε a c * ε a c = 1) ∧ IsFramed T ε r v) ↔
      ∃ D : DecoratedRepresentation G C ℂ, D.rep = r ∧ D.vector = v ∧
        D.IsGeneric {e | T.IsEdge e} := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨⟨r, v, fun c hc => ?_, fun a c => ?_⟩, rfl, rfl, fun c d hcd =>
      linearIndependent_iff_cuspDet.2 (h.det_ne_zero c d hcd)⟩
    · obtain ⟨x, y, z, ⟨-, hxy, hyz, -⟩, rfl | rfl | rfl⟩ := exists_isCorner_of_cusp
        T.not_crosses T.finite_crosses T.exists_crosses T.exists_three c
      exacts [h.det_ne_zero _ _ hxy (by simp [cuspDet, hc]),
        h.det_ne_zero _ _ hxy (by simp [cuspDet, hc]),
        h.det_ne_zero _ _ hyz (by simp [cuspDet, hc])]
    · rw [h.mulVec_eq]
      rcases mul_self_eq_one_iff.1 (hε a c) with h1 | h1 <;> simp [h1]
  · rintro ⟨D, rfl, rfl, hD⟩
    have hs (a : G) (c : C) : ∃ e : ℂ, e * e = 1 ∧
        (D.rep a).1 *ᵥ D.vector c = e • D.vector (a • c) := by
      rcases D.vector_smul a c with h | h
      · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
      · exact ⟨-1, by ring, by rw [h, neg_one_smul, neg_neg]⟩
    choose ε h1 h2 using hs
    exact ⟨ε, h1, h2, fun c d hcd => linearIndependent_iff_cuspDet.1 (hD c d hcd)⟩

/-- **The determinants along the edges are the lambda lengths** at the chosen lifts. -/
theorem edgeDet_eq (D : DecoratedRepresentation G C ℂ) (e : K) :
    edgeDet T D.vector e = D.lambdaLength (edgeLift T e).1 (edgeLift T e).2 := by
  simp [edgeDet, cuspDet, DecoratedRepresentation.lambdaLength, det_fin_two]

end Published2.Links.RogerYang
