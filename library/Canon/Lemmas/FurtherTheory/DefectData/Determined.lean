/-
Defect data are determined by their readings.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleEquivalence
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleWordUnique

/-!
# The adjacency maps from source, target and folding maps

Two adjacency maps on the same labels with the same source, target and folding maps agree on
surface and line labels.

## Main statements

* `FurtherTheory.AdjacencyReading.adjacency_surface_eq`
* `FurtherTheory.AdjacencyReading.adjacency_line_eq`
-/

noncomputable section

namespace FurtherTheory.AdjacencyReading

open DefectTQFT StratifiedComplex

universe u

variable {D : DefectTQFT.DefectData.{u} 3}
  {adj : ∀ i : Fin 3, D.Label i.castSucc → ℤˣ → Class D.Label (i + 1)}
  {hn : ∀ i x, adj i x (-1) = (adj i x 1).reverse}
  {hs : ∀ i x ε, ∃ S, Class.mk S = adj i x ε ∧ IsDefectSphere adj (i := i) S}
  (A : DefectTQFT.AdjacencyReading D)
  (B : DefectTQFT.AdjacencyReading ⟨D.Label, adj, hn, hs⟩)

/-- The sphere around a surface is the pair of its source and target. -/
theorem adjacency_surface (x : D.Label 2) :
    D.adjacency 2 x 1 = Class.mk (twoPointSphere (A.source x) (A.target x)) := by
  obtain ⟨S, hS, ⟨φ⟩⟩ := A.surface_sphere x
  obtain ⟨ψ⟩ := (isSignedPair_twoPointSphere (A.source x) (A.target x)).nonempty_chart
  obtain ⟨C, -⟩ := φ.exists_spaceChart (isTame_pointPair _ _)
  obtain ⟨C', -⟩ := ψ.exists_spaceChart (isTame_pointPair _ _)
  obtain ⟨e, -⟩ := C.exists_iso C'
  exact hS.symm.trans (class_mk_eq_mk_iff.2 ⟨e⟩)

include A B in
/-- Equal sources and targets give equal spheres around surfaces, of both signs. -/
theorem adjacency_surface_eq (hsrc : A.source = B.source) (htgt : A.target = B.target)
    (x : D.Label 2) (ε : ℤˣ) : D.adjacency 2 x ε = adj 2 x ε := by
  have h : D.adjacency 2 x 1 = adj 2 x 1 :=
    (adjacency_surface A x).trans (by rw [hsrc, htgt]; exact (adjacency_surface B x).symm)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h
  · exact (D.adjacency_neg 2 x).trans ((congrArg Class.reverse h).trans (hn 2 x).symm)

include A B in
/-- Equal source, target and folding maps give equal spheres around lines, of both signs. -/
theorem adjacency_line_eq (hsrc : A.source = B.source) (htgt : A.target = B.target)
    (hfold : A.fold = B.fold) (X : D.Label 1) (ε : ℤˣ) :
    D.adjacency 1 X ε = adj 1 X ε := by
  have h : D.adjacency 1 X 1 = adj 1 X 1 := by
    obtain ⟨S, hS, hsph⟩ := D.exists_isDefectSphere 1 X 1
    obtain ⟨C⟩ := exists_cyclicOrder hsph (adjacency_surface A)
    have hC := C.label_cases hsph.1 (adjacency_surface A)
    obtain ⟨a₀, ha₀, -, ⟨χ⟩⟩ := C.exists_chart hC
    obtain ⟨S', hS', a, l, hf, ⟨φ⟩⟩ := A.line_sphere X
    obtain ⟨Q, hQ, b, m, hg, ⟨ψ⟩⟩ := B.line_sphere X
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
    obtain ⟨C₁, -⟩ := χ.exists_spaceChart (isTame_middleSquare _ _ _ _)
    obtain ⟨C₂, -⟩ := φ.exists_spaceChart (isTame_middleSquare _ _ _ _)
    obtain ⟨C₃, -⟩ := C₂.exists_comp_iso e (isTame_middleSquare _ _ _ _).isVolume
    obtain ⟨hr, hr'⟩ := SpaceChart.word_isRotated C₁ C₃
    rw [hfold] at hf
    have hlm := hf.symm.trans hg
    have hm : l ~r m ∧ (m = [] → a = b) := by
      by_cases hl : l = []
      · by_cases hm : m = []
        · rw [if_pos hl, if_pos hm] at hlm
          exact ⟨by rw [hl, hm], fun _ => Sum.inl.inj hlm⟩
        · rw [if_pos hl, if_neg hm] at hlm
          cases hlm
      · by_cases hm : m = []
        · rw [if_neg hl, if_pos hm] at hlm
          cases hlm
        · rw [if_neg hl, if_neg hm] at hlm
          exact ⟨Cycle.coe_eq_coe.1 (Sum.inr.inj hlm), fun h => absurd h hm⟩
    rw [hsrc, htgt] at hC
    refine hS.symm.trans ((class_mk_eq_mk_iff.2 ?_).trans hQ)
    refine C.equivalent_of_chart hC ψ (hr.trans hm.1) fun h0 => ?_
    have hw : C.word = [] := List.isRotated_nil_iff.1 (h0 ▸ hr.trans hm.1)
    exact ha₀.trans (by rw [hr' hw, hm.2 h0])
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h
  · exact (D.adjacency_neg 1 X).trans ((congrArg Class.reverse h).trans (hn 1 X).symm)

end FurtherTheory.AdjacencyReading

end
