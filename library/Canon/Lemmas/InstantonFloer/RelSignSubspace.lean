/-
The relative sign of two framings on smaller spaces of unknowns.
-/
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# The relative sign on a subspace

Two borders that are framings of a linear map for large spaces of unknowns and right-hand sides, and
for smaller ones as well, have the same relative sign for both.

## Main result

* `SingularInstanton.relSign_eq_of_le`
-/

namespace SingularInstanton

open Border

/-- **Smaller spaces of unknowns and right-hand sides** give the same relative sign, if the borders
are framings for them. -/
theorem relSign_eq_of_le {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D : U → T} {U0 U1 : Submodule ℝ U} {T0 T1 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {f g : Border U T} (hU : U1 ≤ U0) (hT : T1 ≤ T0) (hf : f.IsFraming D U0 T0 Q0)
    (hf' : f.IsFraming D U1 T1 Q0) (hg : g.IsFraming D U0 T0 Q0) (hg' : g.IsFraming D U1 T1 Q0) :
    relSign D U1 T1 Q0 f g = relSign D U0 T0 Q0 f g := by
  by_cases h : f.n + g.m = g.n + f.m
  · have h0 := hg.isUniquelySolvable_pad f.m (add_comm f.m g.m) h
    have h1 := hg'.isUniquelySolvable_pad f.m (add_comm f.m g.m) h
    have key {w : T} (hw : w ∈ T1) (y : Fin (f.n + g.m) → ℝ) :
        solve D U1 (g.padψ (f.m + g.m)) (g.padQ (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m))
            (w, y) =
          solve D U0 (g.padψ (f.m + g.m)) (g.padQ (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m))
            (w, y) := by
      obtain ⟨h2, h3⟩ := solve_spec (h1.existsUnique w hw y).exists
      exact (solve_eq (h0.existsUnique w (hT hw) y) ⟨hU h2, h3⟩).symm
    have h2 : ∀ j, f.padψ (f.m + g.m) j ∈ T1 := hf'.padψ_mem T1.zero_mem _
    simp only [relSign, hf, hf', hg, hg', h, true_and, if_true]
    refine congrArg (fun M : Matrix (Fin (f.m + g.m) ⊕ Fin (f.n + g.m)) _ ℝ =>
      (SignType.sign M.det : ℤ)) (Matrix.ext fun l k => ?_)
    rcases k with j | i
    · simp only [compMatrix, Matrix.of_apply, Sum.elim_inl, key (T1.sub_mem (h2 j) (h1.mem j))]
    · simp only [compMatrix, Matrix.of_apply, Sum.elim_inr, key T1.zero_mem]
  · simp [relSign, h]

end SingularInstanton
