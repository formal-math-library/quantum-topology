/-
Knots with an L-space surgery and vanishing Walker number: the endgame.
-/
import Canon.Bridge.Proofs.Knot.GenusZeroUnknot
import Canon.Lemmas.GridConcordance.EulerCharacteristic.FiniteRank
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.Sign
import Canon.Surgery.UnknotCharacterisation.Proofs.Alternating

/-!
# The unknot among knots with L-space surgeries

The Walker number `Γ` of the Alexander polynomial separates the unknot's polynomial from those of
the other knots with an L-space surgery.  With rank at most one in each Alexander grading the
hat grid homology over the field with two elements then lives in grading zero only.

## Main results

* `Knot.subsingleton_hatGridHomology_of_finrank_le_one`
* `Knot.isotopicB_unknot_of_lSpace_of_gamma_eq_zero`
-/

noncomputable section

open Metric
open scoped Manifold DirectSum LaurentPolynomial

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open Module

/-- If the hat grid homology of a knot over a field of characteristic two has rank at most one
in the Alexander grading `j` and the normalised Alexander polynomial has coefficient zero at
`j`, then that homology vanishes. -/
theorem subsingleton_hatGridHomology_of_finrank_le_one
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K) (i : Fin n) (j : ℤ)
    (hle : finrank (ZMod 2)
      (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (hj : Δ.coeff j = 0) :
    Subsingleton (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) := by
  classical
  have hS : Grid.IsSignFunction (n := n) (ZMod 2) (fun _ => 1) := Or.inl (by decide)
  set H : ℤ → ℤ → ModuleCat (ZMod 2) :=
    fun d s => G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ) with hH
  have hfin : ∀ d s, Module.Finite (ZMod 2) (H d s) :=
    fun d s => G.finite_gridHomology (ZMod 2) _ _ _ _
  have hF := GridConcordance.finite_setOf_finrank_gridHomology_ne_zero hG i (ZMod 2) hS
  set F := hF.toFinset.image Prod.fst
  have hout : ∀ d, d ∉ F → finrank (ZMod 2) (H d j) = 0 := fun d hd => by
    by_contra h
    exact hd (Finset.mem_image.2 ⟨(d, j), hF.mem_toFinset.2 h, rfl⟩)
  have hdirect : finrank (ZMod 2) (⨁ d : ℤ, H d j) = ∑ d ∈ F, finrank (ZMod 2) (H d j) :=
    Module.finrank_directSum_of_subsingleton (fun d => H d j) F fun d hd =>
      Module.finrank_zero_iff.1 (hout d hd)
  have hzero : ∀ d, finrank (ZMod 2) (H d j) = 0 := by
    intro d₀
    by_contra hne
    have hd₀ : d₀ ∈ F := by_contra fun h => hne (hout d₀ h)
    have hother : ∀ d, d ≠ d₀ → finrank (ZMod 2) (H d j) = 0 := fun d hd => by
      by_contra h
      have hdF : d ∈ F := by_contra fun h' => h (hout d h')
      have := Finset.sum_le_sum_of_subset (f := fun d => finrank (ZMod 2) (H d j))
        (show ({d, d₀} : Finset ℤ) ⊆ F by simp [Finset.insert_subset_iff, hdF, hd₀])
      rw [Finset.sum_pair hd, ← hdirect] at this
      have : finrank (ZMod 2) (⨁ d : ℤ, H d j) ≤ 1 := hle
      omega
    have hchi := GridConcordance.gradedEulerChar_gridHomology_eq_normalizedAlexander hG i hΔ
      (ZMod 2) hS
    set f : ℤ × ℤ → ℤ[T;T⁻¹] := fun p => AddMonoidAlgebra.single p.2
      ((p.1.negOnePow : ℤ) * (finrank (ZMod 2) (H p.1 p.2) : ℤ)) with hf
    have hsup : (Function.support f).Finite :=
      hF.subset (Module.support_gradedEulerChar_term_subset fun d s => H d s)
    let φ : ℤ[T;T⁻¹] →+ ℤ :=
      (Finsupp.applyAddHom j).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    have hφ : φ (∑ᶠ p, f p) = ((d₀.negOnePow : ℤ) * (finrank (ZMod 2) (H d₀ j) : ℤ)) := by
      rw [φ.map_finsum hsup, finsum_eq_single _ (d₀, j)]
      · change (f (d₀, j)).coeff j = _
        simp only [hf, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · rintro ⟨d, s⟩ h
        change (f (d, s)).coeff j = 0
        by_cases hs : s = j
        · subst hs
          simp [hf, hother d fun e => h (by rw [e])]
        · simp only [hf, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hs)]
    have hval : φ (∑ᶠ p, f p) = Δ.coeff j := congrArg φ hchi
    rw [hφ, hj] at hval
    rcases mul_eq_zero.1 hval with h | h
    · exact Units.ne_zero _ h
    · exact hne (by exact_mod_cast h)
  have : ∀ d, Subsingleton (H d j) := fun d => Module.finrank_zero_iff.1 (hzero d)
  exact ⟨fun x y => DFinsupp.ext fun d => (this d).elim _ _⟩

open Casson.IsWalkerInvariant in
/-- **The endgame for L-space surgeries.**  Let the knot `K` have the four properties of knots
with a positive L-space surgery, let its normalised Alexander polynomial have Walker number
`Γ = 0`, and let the hat grid homology over the field with two elements detect its genus.  Then
`K` is the unknot. -/
theorem isotopicB_unknot_of_lSpace_of_gamma_eq_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hrank : (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K) ∧
      ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K → ∀ (i : Fin n) (j : ℤ),
        Module.Finite (ZMod 2)
            (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ∧
          finrank (ZMod 2)
            (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (hmem : ∀ i : ℤ, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (halt : ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
      (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0)
    (htop : ∃ d : ℤ, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} d ∧ Δ.coeff d = 1)
    (hgamma : gamma Δ = 0)
    (hdetect : ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K → ∀ i : Fin n,
      Nontrivial (⨁ d : ℤ,
        G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => ((genus K : ℤ) : ℚ))) :
    K.IsotopicB unknot.toSphere := by
  refine isotopicB_unknot_toSphere_of_genus_eq_zero K ?_
  by_contra hg
  obtain ⟨n, G, hG⟩ := hrank.1
  have hone : Δ = 1 :=
    LaurentPolynomial.eq_one_of_alternating_of_gamma_eq_zero hΔ.2.1 hΔ.2.2 hmem halt htop hgamma
  have hn : 0 < n := by
    obtain ⟨c⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card G.Component by
      rw [hG.card_eq]; exact one_pos)
    exact (Quotient.out c).pos
  have := subsingleton_hatGridHomology_of_finrank_le_one hG ⟨0, hn⟩ (genus K : ℤ)
    (hrank.2 n G hG ⟨0, hn⟩ _).2 hΔ (by
      rw [hone, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (by exact_mod_cast hg))
  exact not_subsingleton_iff_nontrivial.2 (hdetect n G hG ⟨0, hn⟩) this

end FurtherProofs.RationalSurgery.Knot
