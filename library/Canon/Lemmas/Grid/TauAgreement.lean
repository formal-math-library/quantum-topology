/-
The grid τ-invariant of a knot and the least level of the complex `Ĉ(G)`.
-/
import Canon.Grid.Tau
import Canon.Lemmas.FloerAnalysis.ALG.TensorV
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.Grid.UnitVariables

/-!
# The two descriptions of the grid `τ`-invariant agree

Let `G` be a grid diagram of a knot.  Minus the greatest Alexander grading of a class of the minus
grid homology of `G` that no power of a variable kills is the least level of the complex `Ĉ(G)`
with a non-zero class (`Grid.Diagram.isHatTau_iff_eq_tau`).

With all variables set to one, the classes of the first description are those of the tilde complex
of the diagram with exchanged decorations, which takes an Alexander grading `A` to
`-A - (n - 1)`.  That diagram presents the reversed knot, so its tilde complex is `C ⊗ W^(n-1)`,
where `C` is a model of `Ĉ(G)`, and has its least class `n - 1` levels below that of `C`.
-/

namespace Grid.Diagram

open GridConcordance
open scoped Manifold

/-- The tensor product with the `m`-th power of `W` has a non-zero class `m` levels lower. -/
theorem inducedFiltration_tensor_wPower_ne_bot_iff (C : GridConcordance.FilteredComplex) (m : ℕ)
    (k : ℤ) :
    _root_.FilteredComplex.inducedFiltration (C.tensor (wPower m)).d
        (C.tensor (wPower m)).filtration k ≠ ⊥ ↔
      _root_.FilteredComplex.inducedFiltration C.d C.filtration (k + m) ≠ ⊥ := by
  rw [FloerAnalysis.inducedFiltration_ne_bot_iff_exists_hasClass,
    FloerAnalysis.inducedFiltration_ne_bot_iff_exists_hasClass]
  simp only [FloerAnalysis.hasClass_tensor_iff (rfl : (wPower m).d = 0)]
  constructor
  · rintro ⟨e, b, h⟩
    refine ⟨_, h.mono ?_⟩
    have := FloerAnalysis.lowCount_le b
    change k - -(lowCount b : ℤ) ≤ k + m
    omega
  · rintro ⟨e, h⟩
    have hm : lowCount (fun _ : Fin m => true) = m := by simp [lowCount]
    refine ⟨e - m, fun _ => true, ?_⟩
    change FloerAnalysis.HasClass C (e - m - -(lowCount (fun _ : Fin m => true) : ℤ))
      (k - -(lowCount (fun _ : Fin m => true) : ℤ))
    rwa [hm, sub_neg_eq_add, sub_neg_eq_add, sub_add_cancel]

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The two descriptions of the grid `τ`-invariant agree.**  For a grid diagram `G` of a knot the
least level of `Ĉ(G)` with a non-zero class is `τ(G)`, minus the greatest Alexander grading of a
class of the minus grid homology that no power of a variable kills. -/
theorem isHatTau_iff_eq_tau {n : ℕ} {G : Diagram n} (hG : G.Presents K) (t : ℤ) :
    G.IsHatTau t ↔ t = G.tau := by
  obtain ⟨C₀, h₀⟩ := FloerAnalysis.Grid.exists_isHatKnotComplex hG
  rw [h₀.isHatTau_iff hG t]
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have hS := presents_swapMarks hG
  have e := tildeComplex_equivalent_tensor_wPower (i := 0) hS.comp_eq
    (h₀.reverse.2 _ (swapMarks G) hS 0)
  have key : ∀ a : ℤ, (∃ d : ℤ, ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d
      fun _ => (a : ℚ), ∀ (i : Fin (m + 2)) (j : ℕ),
        (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ j • ξ ≠ 0) ↔
      _root_.FilteredComplex.inducedFiltration C₀.d C₀.filtration (-a) ≠ ⊥ := by
    intro a
    have h1 := inducedFiltration_ne_bot_iff_of_filteredHomotopyEquiv e.filteredHomotopyEquiv
      (-a - (m + 1 : ℕ))
    rw [inducedFiltration_tensor_wPower_ne_bot_iff, sub_add_cancel] at h1
    rw [UnitVariables.exists_nonTorsion_iff_hasClass hG.comp_eq 0 a,
      UnitVariables.hasClass_univ_iff, ← h1, _root_.FilteredComplex.inducedFiltration_ne_bot_iff]
    have h2 : Finsupp.supported (ZMod 2) (ZMod 2)
        {x : Equiv.Perm (Fin (m + 2)) | a ≤ G.totalAlexander x} =
        (tildeComplex (swapMarks G)).filtration (-a - (m + 1 : ℕ)) := by
      refine congrArg _ (Set.ext fun x => ?_)
      change a ≤ G.totalAlexander x ↔ (swapMarks G).totalAlexander x ≤ -a - (m + 1 : ℕ)
      rw [FloerAnalysis.Grid.totalAlexander_swapMarks hG.comp_eq]
      omega
    rw [h2]
    rfl
  have hmax := G.isGreatest_sSup_nonTorsion hG.comp_eq 0
  have hmin : IsLeast {k | _root_.FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥}
      G.tau := by
    refine ⟨(key _).1 hmax.1, fun k hk => ?_⟩
    have h1 := hmax.2 ((key (-k)).2 (by rwa [neg_neg]))
    unfold tau
    omega
  exact ⟨fun h => h.unique hmin, fun h => h ▸ hmin⟩

end Grid.Diagram
