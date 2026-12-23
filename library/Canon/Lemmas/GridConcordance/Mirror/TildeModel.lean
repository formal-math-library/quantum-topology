/-
The tilde complex of a knot diagram as the hat model tensored with powers of `W`.
-/
import Canon.Lemmas.GridConcordance.Invariance.HatEquivalence
import Canon.Lemmas.GridConcordance.Mirror.HatTilde
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered

/-!
# The tilde complex and the hat complex

For a grid diagram of a knot with `n` columns, the filtered tilde complex is filtered homotopy
equivalent to every finitely generated model of `Ĉ(G)` tensored with the power `W^(n-1)` of the
two-dimensional complex `W`.

## Main results

* `GridConcordance.tildeComplex_equivalent_tensor_wPower`.
-/

open Grid

namespace GridConcordance

variable {m : ℕ}

/-- The lower generators of `W^k`, counted as a sum. -/
theorem sum_toNat_eq_lowCount {k : ℕ} (b : Fin k → Bool) :
    ∑ t, ((b t).toNat : ℤ) = lowCount b := by
  rw [lowCount, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun t _ => by cases b t <;> rfl

/-- The differential of `C ⊗ W^k` is that of the copies of `C`. -/
theorem tensor_wPower_d (C : FilteredComplex) (k : ℕ) :
    (C.tensor (wPower k)).d = copiesDifferential (Fin k → Bool) C.d := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  refine (FilteredComplex.tensorD_single C (wPower k) p).trans ?_
  refine Eq.trans ?_ ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).symm
  rw [show (wPower k).d = 0 from rfl, LinearMap.zero_apply, map_zero, add_zero]
  rfl

/-- **The tilde complex from a model of the hat complex.**  For a grid diagram of a knot with
`m + 1` columns the tilde complex is equivalent to each model of `Ĉ(G)` tensored with `W^m`. -/
theorem tildeComplex_equivalent_tensor_wPower {G : Diagram (m + 1)}
    (hG : ∀ i j, G.comp i = G.comp j) {i : Fin (m + 1)} {C : FilteredComplex}
    (hC : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      C.grading C.filtration C.d) :
    (tildeComplex G).Equivalent (C.tensor (wPower m)) := by
  obtain ⟨g, hg⟩ := isLevelQuasiIso_of_homotopyEquiv hC
  obtain ⟨φ, hφ⟩ := exists_isLevelQuasiIso_tilde G hG i (deg := C.maslov) (lev := C.level)
    (D := C.d) (fun x => (Finsupp.mem_supported _ _).2 fun y hy =>
      ⟨C.maslov_of_mem_support x y hy, C.level_le_of_mem_support x y hy⟩) g hg m rfl
  have hM : ∀ e, spanGroup (fun p : C.Generator × (Fin m → Bool) =>
      C.maslov p.1 - ∑ t, ((p.2 t).toNat : ℤ) = e) =
      ((C.tensor (wPower m)).grading e).toAddSubgroup := fun e => by
    simp only [sum_toNat_eq_lowCount, sub_eq_add_neg]
    rfl
  have hA : ∀ s, spanGroup (fun p : C.Generator × (Fin m → Bool) =>
      C.level p.1 - ∑ t, ((p.2 t).toNat : ℤ) ≤ s) =
      ((C.tensor (wPower m)).filtration s).toAddSubgroup := fun s => by
    simp only [sum_toNat_eq_lowCount, sub_eq_add_neg]
    rfl
  simp only [hM, hA, ← tensor_wPower_d] at hφ
  refine (GradedFiltered.filteredHomotopyEquivalent (C.tensor (wPower m)).gradedFiltered
    (tildeComplex G).gradedFiltered (C.tensor (wPower m)).isComplex.exists_level_eq_top
    (tildeComplex G).isComplex.exists_level_eq_top φ hφ.map_grade hφ.map_level hφ.map_d
    (fun s e x hx hdx hy => ?_) fun s e y hy hdy => ?_).symm
  · obtain ⟨y, ⟨hy₁, hy₂⟩, hdy⟩ := hy
    obtain ⟨x', h1, h2, h3⟩ := hφ.injective s e x hx.1 hx.2 hdx ⟨y, hy₁, hy₂, hdy⟩
    exact ⟨x', ⟨h1, h2⟩, h3⟩
  · obtain ⟨x, h1, h2, h3, y', h4, h5, h6⟩ := hφ.surjective s e y hy.1 hy.2 hdy
    exact ⟨x, ⟨h1, h2⟩, h3, y', ⟨h4, h5⟩, h6⟩

end GridConcordance
