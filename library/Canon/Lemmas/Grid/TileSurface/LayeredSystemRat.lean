/-
Lemmas only: layered systems give the greatest grading of hat homology over the rationals.
-/
import Canon.Lemmas.Grid.RationalCoefficients
import Canon.Lemmas.Grid.TileSurface.LayeredSystem
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror

/-!
# The top grading over the rationals

A layered system of grading `g` with nonzero counts makes the rational hat homology nonzero in the
Alexander grading `g`, on every diagram of the knot
(`Grid.Diagram.IsLayeredSystem.nontrivial_directSum_gridHomology_rat`).  The gradings above `g`
carry none, as they carry no integral homology.
-/

open scoped DirectSum Manifold

namespace Grid.Diagram

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : Diagram n} {T : ι → RectB n} {σ : ι → ℤˣ}
  {a : ι → ℤ} {lev : ι → ℕ}

open Classical in
/-- **Rational hat homology in the grading of a layered system is nonzero.** -/
theorem IsLayeredSystem.nontrivial_directSum_gridHomology_rat
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (h : G.IsLayeredSystem T σ a lev) {g : ℤ}
    (hg : ((Finset.univ.filter fun t => lev t = 0).card : ℤ) - n + 1 = 2 * g)
    (hpos : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    (hneg : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T (fun t => -σ t) Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S : SignAssignment m) (i : Fin m) :
    Nontrivial (⨁ d : ℤ, G'.gridHomology ℚ S.sign {i} d fun _ => (g : ℚ)) := by
  obtain ⟨Q, C, hfam, hcount⟩ := h.exists_isTopFamily hK hg hpos hneg
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hK.card_eq.le
  have hG : ∀ k l, G.comp k = G.comp l := fun k l => Subsingleton.elim _ _
  obtain ⟨start, -⟩ := presents_iff_exists_presentsAt.mp hK
  obtain ⟨S₀⟩ := nonempty_signAssignment n
  obtain ⟨d, hd⟩ := hfam.exists_nontrivial_gridHomology_univ hG hcount ℚ (S₀.isSignFunction ℚ)
  obtain ⟨j, hj⟩ :=
    exists_nontrivial_gridHomology_singleton hG ℚ (S₀.isSignFunction ℚ) (start 0) hd
  have hint : Nontrivial
      (G.gridHomology ℤ S₀.sign {start 0} (d + j) fun _ => ((g + j : ℤ) : ℚ)) := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact not_subsingleton _ (G.subsingleton_gridHomology_rat S₀ {start 0} _ _ hc)
  have hle := (h.isGreatest_nontrivial_gridHomology hK hg hpos hneg G hK S₀ (start 0)).2
    ((DirectSum.nontrivial_iff_exists _).2 ⟨_, hint⟩)
  have hj0 : g + j = g := by omega
  rw [hj0] at hj
  refine (DirectSum.nontrivial_iff_exists _).2 ⟨d + j, ?_⟩
  have := G.finite_gridHomology ℚ S₀.sign {start 0} (d + j) fun _ => (g : ℚ)
  have := G'.finite_gridHomology ℚ S.sign {i} (d + j) fun _ => (g : ℚ)
  refine Module.nontrivial_of_finrank_pos (R := ℚ) ?_
  rw [GridConcordance.finrank_gridHomology_rat_eq_of_presents hK' hK S S₀ i (start 0)]
  exact Module.finrank_pos

end Grid.Diagram
