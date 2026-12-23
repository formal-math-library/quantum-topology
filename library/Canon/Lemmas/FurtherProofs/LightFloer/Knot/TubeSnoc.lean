/-
Lemmas of `TubeSnoc`, with lighter imports.
-/
import Canon.Knot.Tube

/-!
# Tubes with a component appended

The lemmas of `Knot.TubeSnoc` that the proofs of the Floer groups use.

## Main results

* `Knot.Tube.exists_snoc'`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A tube of a link and a tube of a knot whose solid tori are disjoint form the tube of the link
with the knot appended. -/
theorem exists_snoc' {L : Link (𝓡 3) M n} {K : Link (𝓡 3) M 1} (T : Tube L) (U : Tube K)
    (h : ∀ i x y, T i x ≠ U 0 y) :
    ∃ (L' : Link (𝓡 3) M (n + 1)) (T' : Tube L'),
      (∀ (i : Fin n) x, T' i.castSucc x = T i x) ∧ (∀ x, T' (Fin.last n) x = U 0 x) ∧
      (∀ (i : Fin n) t, L' i.castSucc t = L i t) ∧ ∀ t, L' (Fin.last n) t = K 0 t := by
  have hc : ∀ i t s, L i t ≠ K 0 s := fun i t s e => h i (t, 0) (s, 0) (by rw [T.core, U.core, e])
  let L' : Link (𝓡 3) M (n + 1) :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := Fin.lastCases (K 0) fun a => L a
      contMDiff' := Fin.lastCases (by rw [Fin.lastCases_last]; exact K.contMDiff 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact L.contMDiff a
      periodic' := Fin.lastCases (by rw [Fin.lastCases_last]; exact K.periodic 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact L.periodic a
      mfderiv_ne_zero' := Fin.lastCases (fun t => by
          rw [Fin.lastCases_last]; exact K.mfderiv_ne_zero 0 t)
        fun a t => by rw [Fin.lastCases_castSucc]; exact L.mfderiv_ne_zero a t
      injective' := fun a b s t e => by
        induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
        · exact ⟨rfl, (K.injective e).2⟩
        · exact absurd e.symm (hc _ _ _)
        · exact absurd e (hc _ _ _)
        · exact ⟨congrArg _ (L.injective e).1, (L.injective e).2⟩ }
  have hL0 : ∀ (i : Fin n) t, L' i.castSucc t = L i t := fun i t =>
    congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → M) i) t
  have hL1 : ∀ t, L' (Fin.last n) t = K 0 t := fun t =>
    congrFun (Fin.lastCases_last (motive := fun _ => ℝ → M)) t
  let T' : Tube L' :=
    { toFun := Fin.lastCases (U 0) fun a => T a
      contMDiff' := Fin.lastCases (by rw [Fin.lastCases_last]; exact U.contMDiff 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact T.contMDiff a
      periodic' := Fin.lastCases (by rw [Fin.lastCases_last]; exact U.periodic 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact T.periodic a
      mfderiv_injective' := Fin.lastCases (fun p => by
          rw [Fin.lastCases_last]; exact U.mfderiv_injective 0 p)
        fun a p => by rw [Fin.lastCases_castSucc]; exact T.mfderiv_injective a p
      injective' := fun a b s t w w' e => by
        induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
        · exact ⟨rfl, (U.injective e).2⟩
        · exact absurd e.symm (h _ _ _)
        · exact absurd e (h _ _ _)
        · exact ⟨congrArg _ (T.injective e).1, (T.injective e).2⟩
      core' := Fin.lastCases (fun t => by rw [Fin.lastCases_last, hL1]; exact U.core 0 t)
        fun a t => by rw [Fin.lastCases_castSucc, hL0]; exact T.core a t }
  exact ⟨L', T', fun i x => congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ × ℂ → M) i) x,
    fun x => congrFun (Fin.lastCases_last (motive := fun _ => ℝ × ℂ → M)) x, hL0, hL1⟩

end Knot.Tube
