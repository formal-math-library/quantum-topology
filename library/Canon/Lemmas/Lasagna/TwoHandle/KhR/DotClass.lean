/-
The class of `N - 1` dots in `gl_N` foam homology.
-/
import Canon.Lemmas.ComplementaryLemmas.FoamUnit.NoInputs
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam

/-!
# The class of `N - 1` dots

## Main results

* `Lasagna.Theory.exists_isDot_iff_eq`: the class of `N - 1` dots spans the homology of the unknot in
  the top bidegree.
-/

noncomputable section

namespace Lasagna.Theory

open FoamCat

variable {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N}

/-- **The class of `N - 1` dots** in functorial `gl_N` foam homology over a field: the homology of
the unknot is a line in the top bidegree `(0, N - 1)`, and exactly one of its vectors is the class of
`N - 1` dots. -/
theorem exists_isDot_iff_eq (hN : 0 < N) (hA : IsFoamKhRAlgebra A) :
    ∃ x : A.space roundUnknot (0, (N : ℤ) - 1), x ≠ 0 ∧ (∀ y, ∃ c : k, y = c • x) ∧
      ∀ y, A.IsDot y ↔ y = x := by
  obtain ⟨⟨x, hx, hspan⟩, -⟩ := exists_isDot_and_spans_of_isFoamKhRAlgebra hN hA
  have hline (y : A.space roundUnknot (0, (N : ℤ) - 1)) : ∃ c : k, y = c • x := by
    obtain ⟨c, hc⟩ := (hspan _ y).resolve_left fun h => lt_irrefl _ h.2
    exact ⟨c, DirectSum.of_injective (β := fun q => A.space roundUnknot q) _
      (hc.trans (DirectSum.of_smul k (M := fun q => A.space roundUnknot q) _ c x).symm)⟩
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  have hu : A.unitClass ≠ 0 := ComplementaryLemmas.FoamUnit.unitClass_ne_zero hA
  have hx' : DirectSum.of (fun p => A.space emptySphereLink p) _ (A.evaluate E (fun _ => _)
      fun _ => x) = A.unitClass := hx E hE Diagram.noBalls Diagram.noBalls_carrier
  refine ⟨x, fun h => hu ?_, hline, fun y => ⟨fun hy => ?_, fun h => h ▸ hx⟩⟩
  · rw [← hx', h, (A.evaluate E fun _ => _).map_coord_zero () rfl, map_zero]
  · obtain ⟨c, rfl⟩ := hline y
    have hy' : DirectSum.of (fun p => A.space emptySphereLink p) _ (A.evaluate E (fun _ => _)
        fun _ => c • x) = A.unitClass := hy E hE Diagram.noBalls Diagram.noBalls_carrier
    have hlin := (A.evaluate E fun _ => (0, (N : ℤ) - 1)).map_smul_univ (fun _ => c) fun _ => x
    rw [Fintype.prod_unique] at hlin
    rw [hlin, DirectSum.of_smul, hx'] at hy'
    rw [show c = 1 from smul_left_injective k hu (hy'.trans (one_smul k _).symm), one_smul]

end Lasagna.Theory

end
