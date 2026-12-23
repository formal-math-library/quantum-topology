/-
The summand of instanton knot homology in the degree of the genus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.KnotSpan
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rows.Genus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.ProductClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SurfaceTheory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.VisibleClosure

/-!
# The summand in the degree of the genus

On a closure of a knot on which the capped Seifert surface of least genus is visible the summand of
instanton knot homology in the degree of the genus is not zero.

## Main results

* `InstantonKnot.khi_genus_ne_bot`: the summand in the degree of the genus.
* `InstantonKnot.khi_genus_of_hasSameSummands`: the genus is the highest degree.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP Sutured

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

theorem IsOddSurface.isOddCurve {G : KnotClosure K} {w : Set G.Y} {g : ℕ}
    (h : IsOddSurface w G.closure.dual g) : IsOddCurve G.closure w := by
  refine ⟨h.isTransverseCurve, ?_⟩
  rw [show G.closure.surface = _ from Set.ext fun y => (G.closure.dual_eq_one y).symm]
  exact h.odd_ncard

/-- **The summand of a visible surface** is not zero. -/
theorem IsVisibleClosure.exists_khi_ne_bot (L : Laws) {G : KnotClosure K} {w : Set G.Y}
    {E : G.Y → ℂ} {g : ℕ} (h : IsVisibleClosure G w E g) {κ : (G.Y → ℂ) → ℂ}
    (hκ : IsWeight G.Y G.orientation w κ) (hκE : κ E = complexity E) :
    ∃ D : KnotData K, D.khi g ≠ ⊥ := by
  have h1 := h.isOddSurface_dual
  have := connectedSpace_knotClosure G
  have hadd := hκ.isAdditive L
  obtain ⟨-, _, _, a, d, x, hx0, hx2, hx⟩ := hκ
  let D : KnotData K := ⟨G, w, h1.isOddCurve, h.disjoint_inclM, a, d, _, rfl⟩
  refine ⟨D, ?_⟩
  rw [khi_eq]
  refine (Submodule.ne_bot_iff _).2 ⟨x, ⟨⟨?_, hx2⟩, ?_⟩, hx0⟩
  · have h2 := hx _ h1.toIsCircleMap
    obtain ⟨k, hk, hz⟩ := L.exists_eq_two_mul (A := h1.marked G.orientation) h1 d
      ((Submodule.ne_bot_iff _).2 ⟨x, ⟨h2, hx2⟩, hx0⟩)
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
    rw [hz] at h2
    have h3 : 2 * ((D.geometry.closure.genus : ℤ) : ℂ) - 2 = 2 * ((0 : ℤ) : ℂ) := by
      rw [show D.geometry.closure.genus = 1 from h.genus_eq_one]
      norm_num
    exact h3 ▸ h2
  · have h2 := hx _ (isCircleMap_cappedDual G)
    have h3 : complexity E = 2 * g := by
      rw [complexity, h.isOddSurface.isOfType.eulerCharacteristic_eq_of_compact.2]
      push_cast
      ring
    rw [hadd.eq_of_sameClassOn h.isOddSurface.toIsCircleMap (isCircleMap_cappedDual G)
      h.sameClassOn, hκE, h3] at h2
    have h4 : ((2 * g : ℤ) : ℂ) = 2 * ((g : ℤ) : ℂ) := by push_cast; rfl
    rw [h4] at h2
    exact h2

/-- **The summand in the degree of the genus is not zero**, if the knot is not trivial. -/
theorem exists_khi_ne_bot (L : Laws) (hK : 0 < Knot.genus K) :
    ∃ D : KnotData K, D.khi (Knot.genus K) ≠ ⊥ := by
  obtain ⟨G, w, E, h⟩ := exists_isVisibleClosure K
  obtain ⟨a, b, hV⟩ := h.visible hK _ L.isSurfaceTheory.isVisibility.isInductive
  obtain ⟨κ, hκ, hκE⟩ := hV G.orientation w h.isOddSurface.isOdd
  exact h.exists_khi_ne_bot L hκ hκE

/-- **Instanton knot homology of the unknot** is a line. -/
theorem exists_finrank_suturedHomology_eq_one (L : Laws) (hK : Knot.genus K = 0) :
    ∃ D : KnotData K, finrank ℂ ↥D.knotHomology = 1 := by
  obtain ⟨G, w, θ, S, _, _, _, hG, hM, h1, hθ, hP⟩ := exists_product_closure K hK
  have := connectedSpace_knotClosure G
  obtain ⟨a, ⟨d⟩⟩ := L.exists_data (h1.marked G.orientation)
  have h2 {σ : G.Y → ℂ} (hσ : IsOddSurface w σ 1) :
      topEigenspace (d.muOfMap σ) d.muPoint 1 = End.maxGenEigenspace d.muPoint 2 := by
    have h3 := (IsNull.mk hσ.toIsCircleMap (.inr hσ)).maxGenEigenspace_le L
      (A := h1.marked G.orientation) d
    exact (congrArg (End.maxGenEigenspace (d.muOfMap σ) · ⊓ End.maxGenEigenspace d.muPoint 2)
      (show 2 * ((1 : ℤ) : ℂ) - 2 = 0 by norm_num)).trans (inf_eq_right.2 h3)
  refine ⟨⟨G, w, h1.isOddCurve, hM, a, d, _, rfl⟩, ?_⟩
  have h3 := (d.suturedHomology_closure (C := G.closure) h1.isOddCurve.meetsOddly).trans
    (congrArg (topEigenspace (d.muOfMap G.closure.dual) d.muPoint) hG)
  exact (congrArg (fun V : Submodule ℂ d.homology => finrank ℂ ↥V)
    (h3.trans ((h2 h1).trans (h2 hθ).symm))).trans
      (L.finrank_topEigenspace (A := h1.marked G.orientation) one_pos hθ hP d)

/-- **The summand in the degree of the genus is not zero**, for all data, if they have the same
summands and these span. -/
theorem khi_genus_ne_bot (L : Laws)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    (hspan : ∀ D : KnotData K, D.knotHomology ≤ ⨆ i, D.khi i)
    {D₀ : KnotData K} (h₀ : IsOddSurface D₀.curve D₀.geometry.cappedDual (Knot.genus K + 1)) :
    D₀.khi (Knot.genus K) ≠ ⊥ := by
  obtain ⟨D, i, hi, hD⟩ : ∃ (D : KnotData K) (i : ℤ), (i ≠ Knot.genus K → Knot.genus K = 0) ∧
      D.khi i ≠ ⊥ := by
    rcases Nat.eq_zero_or_pos (Knot.genus K) with hK | hK
    · obtain ⟨D, hD⟩ := exists_finrank_suturedHomology_eq_one L hK
      by_contra! h
      rw [le_bot_iff.1 ((hspan D).trans (iSup_le fun i => (h D i fun _ => hK).le)),
        finrank_bot] at hD
      exact zero_ne_one hD
    · obtain ⟨D, hD⟩ := exists_khi_ne_bot L hK
      exact ⟨D, _, fun h => (h rfl).elim, hD⟩
  have h1 : D₀.khi i ≠ ⊥ := fun h => hD (by
    rw [← Submodule.subsingleton_iff_eq_bot] at h ⊢
    exact (hI D D₀ i).some.toEquiv.subsingleton)
  by_cases h2 : i = Knot.genus K
  · rwa [← h2]
  · refine (h1 (khi_eq_bot L h₀ ?_)).elim
    have h3 := hi h2
    rw [h3] at h2 ⊢
    exact abs_pos.2 h2

/-- **The genus of a knot** is the highest degree of its instanton knot homology, if the closures of
the knot have the same summands for the grading by the capped Seifert surface and for the trivial
one. -/
theorem khi_genus_of_hasSameSummands (L : Laws)
    (hI : ∀ D D' : KnotData K, (Marked.ofKnotData D).HasSameSummands (.ofKnotData D') L ∧
      (Marked.ofKnotData D).ungraded.HasSameSummands (Marked.ofKnotData D').ungraded L) :
    Nonempty (KnotData K) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧
          ∀ i : ℤ, (Knot.genus K : ℤ) < i ∨ i < -(Knot.genus K : ℤ) → D.khi i = ⊥ := by
  obtain ⟨D₀, h₀⟩ := exists_knotData_genus L K
  have h1 (D D' : KnotData K) (i : ℤ) := nonempty_khi_equiv (hI D D').1 i
  have h2 := suturedHomology_le_iSup_khi_of_hasSameSummands hI
  exact khi_genus_of_laws L h1 h2 h₀ (khi_genus_ne_bot L h1 h2 h₀)

end FurtherProofs.InstantonKnot

end
