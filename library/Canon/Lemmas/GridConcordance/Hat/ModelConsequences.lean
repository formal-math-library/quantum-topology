/-
What a finitely generated model of the filtered hat complex of a knot determines.
-/
import Canon.GridConcordance.HatComplex
import Canon.KnotFloer.GridTau
import Canon.Lemmas.Grid.HatTauExists
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Hat.ModelHomology
import Canon.Lemmas.GridConcordance.Hat.LeastLevel

/-!
# Consequences of a finitely generated model of the knot filtration

Let the finitely generated filtered complex `C` be filtered chain homotopy equivalent to `Ĉ(G)`
for the grid diagrams `G` of a knot `K`.

## Main results

* `GridConcordance.IsHatKnotComplex.finrank_ker_d`: the homology is one-dimensional.
* `GridConcordance.IsHatKnotComplex.isGridTau_iff`: the least level is `τ`.
-/

open scoped Manifold

namespace GridConcordance

open Grid

/-- A homotopy to the identity, rewritten with the negative of the homotopy. -/
private theorem eq_id_sub_sub {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {u d h : A →ₗ[R] A} (e : d ∘ₗ h + h ∘ₗ d = u - LinearMap.id) :
    u = LinearMap.id - d ∘ₗ (-h) - (-h) ∘ₗ d := by
  rw [eq_sub_iff_add_eq] at e
  rw [← e, LinearMap.comp_neg, LinearMap.neg_comp]
  abel

/-- The homotopy equivalence of the definition, in the form of the library's relation for one
filtration. -/
theorem FilteredHomotopyEquivalent.filteredHomotopyEquiv {R A B : Type*} [Ring R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] {gradeA : ℤ → Submodule R A}
    {levelA : ℤ → Submodule R A} {dA : A →ₗ[R] A} {gradeB : ℤ → Submodule R B}
    {levelB : ℤ → Submodule R B} {dB : B →ₗ[R] B}
    (h : FilteredHomotopyEquivalent gradeA levelA dA gradeB levelB dB) :
    _root_.FilteredComplex.FilteredHomotopyEquiv dA levelA dB levelB := by
  obtain ⟨-, -, f, g, k, k', -, -, -, -, hf, hg, hk, hk', hfd, hgd, hgf, hfg⟩ := h
  refine ⟨f, g, -k, -k', hfd, hgd, ?_, ?_, hf, hg, fun s x hx => neg_mem (hk s x hx),
    fun s x hx => neg_mem (hk' s x hx)⟩
  · exact eq_id_sub_sub hgf
  · exact eq_id_sub_sub hfg

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {C : FilteredComplex}

namespace IsHatKnotComplex

/-- For every diagram of the knot the invariant `τ` of the diagram is the least level of a
model. -/
theorem isHatTau_iff (h : IsHatKnotComplex K C) {n : ℕ} {G : Diagram n} (hG : G.Presents K)
    (t : ℤ) :
    G.IsHatTau t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  exact isHatTau_iff_of_filteredHomotopyEquiv hG.comp_eq 0
    (h.2 _ G hG 0).filteredHomotopyEquiv.symm t

/-- **The least level of a model is `τ`.** -/
theorem isGridTau_iff (h : IsHatKnotComplex K C) (t : ℤ) :
    KnotFloer.IsGridTau K t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t := by
  obtain ⟨n, G, hG⟩ := h.1
  exact ⟨fun ht => (h.isHatTau_iff hG t).1 (ht.2 n G hG),
    fun ht => ⟨h.1, fun n' G' hG' => (h.isHatTau_iff hG' t).2 ht⟩⟩

/-- **The homology of a model is the field with two elements.** -/
theorem finrank_ker_d (h : IsHatKnotComplex K C) :
    Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1 := by
  obtain ⟨n, G, hG⟩ := h.1
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨-, -, f, g, k, k', -, -, -, -, -, -, -, -, hfd, hgd, hgf, hfg⟩ := h.2 _ G hG 0
  exact finrank_ker_eq_finrank_range_add_one G 0 C.d_comp_d f g k k' hfd hgd hgf hfg

end IsHatKnotComplex

end GridConcordance
