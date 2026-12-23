/-
Instanton knot homology and the genus of a knot from the laws of instanton homology.
-/
import Canon.Knot.Complement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Span

/-!
# The genus from the laws of instanton homology

On a closure in which the bundle is odd on the capped Seifert surface of least genus `g`, the
eigenvalues of this surface are even integers between `-2 g` and `2 g`.  So the summands of
instanton knot homology outside the degrees from `-g` to `g` vanish, for these data and hence for
all.

## Main results

* `InstantonKnot.khi_eq_bot`: the summands which vanish.
* `InstantonKnot.khi_genus_of_laws`: the summands of all data.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis

variable {L : Laws} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The summands of degree above the genus of an odd capped surface vanish. -/
theorem khi_eq_bot (L : Laws) {D : KnotData K} {g : ℕ}
    (h : IsOddSurface D.curve D.geometry.cappedDual (g + 1)) {i : ℤ} (hi : (g : ℤ) < |i|) :
    D.khi i = ⊥ := by
  have := connectedSpace_knotClosure D.geometry
  rw [khi_eq]
  by_contra h0
  obtain ⟨k, hk, hik⟩ := L.exists_eq_two_mul (A := .ofKnotData D) h D.orientations (z := 2 * i)
    fun h1 => h0 (le_bot_iff.1 (h1 ▸ fun x hx => ⟨hx.2, hx.1.2⟩))
  have h2 : i = k := by exact_mod_cast mul_left_cancel₀ two_ne_zero hik
  rw [h2] at hi
  push_cast at hk
  omega

/-- **The genus of a knot** is the highest degree of its instanton knot homology, if the closures of
the knot have the same summands, the summands span, and on one closure the bundle is odd on a capped
Seifert surface of least genus and the top summand is not zero. -/
theorem khi_genus_of_laws (L : Laws)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    (hspan : ∀ D : KnotData K,
      D.knotHomology ≤ ⨆ i, D.khi i)
    {D₀ : KnotData K}
    (h₀ : IsOddSurface D₀.curve D₀.geometry.cappedDual (Knot.genus K + 1))
    (hne : D₀.khi (Knot.genus K) ≠ ⊥) :
    Nonempty (KnotData K) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧
          (⨆ i, D.khi i) = D.knotHomology ∧
          iSupIndep D.khi ∧ D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧
          ∀ i : ℤ, (Knot.genus K : ℤ) < i ∨ i < -(Knot.genus K : ℤ) → D.khi i = ⊥ := by
  have key {D : KnotData K} {i : ℤ} : D.khi i = ⊥ ↔ D₀.khi i = ⊥ := by
    rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
    exact (hI D D₀ i).some.toEquiv.subsingleton_congr
  refine ⟨⟨D₀⟩, fun D => ⟨finiteDimensional_khi D, le_antisymm (iSup_khi_le D) (hspan D),
    iSupIndep_khi D, key.not.2 hne, fun i hi => key.2 (khi_eq_bot L h₀ (lt_abs.2 ?_))⟩⟩
  omega

end FurtherProofs.InstantonKnot
