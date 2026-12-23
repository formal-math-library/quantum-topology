/-
Chains of long manifolds with a cut are long manifolds with several cuts.
-/
import Canon.Published.CobordismCategory.LongCuts
import Canon.Published2.LongManifold.Cuts

/-!
# Long manifolds with one and with several cuts

`Published2.LongManifold.exists_equiv_longCuts`: the chains of `p + 1` long manifolds with a cut in
`ℝ^q × ℝ`, that is the simplices of dimension `p` of the nerve of their ordered set, are the long
manifolds with `p + 1` cuts that lie in `ℝ^q × ℝ`.  For `q = ∞` these are all long manifolds with
`p + 1` cuts.
-/

open Bundle HigherBord CobordismProgram Published.CobordismCategory

namespace Published2.LongManifold

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The chains of `p + 1` long manifolds with a cut in `ℝ^q × ℝ` are the long manifolds with
`p + 1` cuts in `ℝ^q × ℝ`: they have the same manifolds and the same cuts. -/
theorem exists_equiv_longCuts (d p l : ℕ) (q : ℕ∞) :
    ∃ e : (Fin (p + 1) →o LongCut F E d q l) ≃
        {W : LongCuts F E d p l // ∀ z ∈ W.graph, ∀ i : ℕ, q ≤ i → z.1.1.1 i = 0},
      ∀ c i, (e c).1.graph = (c i).graph ∧ (e c).1.cut i = (c i).cut := by
  have hg (c : Fin (p + 1) →o LongCut F E d q l) (i : Fin (p + 1)) :
      (c 0).graph = (c i).graph := (c.monotone (Fin.zero_le i)).1
  refine ⟨⟨fun c => ⟨⟨(c 0).graph, (c 0).isFamily, fun i => (c i).cut, fun i => (c i).isSmooth_cut,
    fun i j h => (c.monotone h).2.1, fun i j => ?_, fun i => ?_⟩, (c 0).coordinate_eq_zero⟩,
    fun W => ⟨fun i => ⟨W.1.graph, W.1.isFamily, W.2, W.1.cut i, W.1.isSmooth_cut i,
      W.1.isTransverseAt i⟩, fun i j h => ⟨rfl, W.1.monotone_cut h, W.1.isOpen_cut_eq i j⟩⟩,
    fun c => OrderHom.ext _ _ (funext fun i => LongCut.ext (hg c i) rfl), fun W => rfl⟩,
    fun c i => ⟨hg c i, rfl⟩⟩
  · obtain h | h := le_total i j
    · exact (c.monotone h).2.2
    · simpa only [eq_comm] using (c.monotone h).2.2
  · rw [hg c i]
    exact (c i).transverse

end Published2.LongManifold
