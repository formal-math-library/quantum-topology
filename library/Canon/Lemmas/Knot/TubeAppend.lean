/-
The tube of two links with disjoint solid tori.
-/
import Canon.Knot.Tube

/-!
# Tubes of two links together

## Main results

* `Knot.Tube.exists_append`: tubes of two links whose solid tori are disjoint form a tube of the
  two links together.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m n : ℕ}

/-- Tubes `T` and `U` of two links whose solid tori are disjoint form a tube of a link with the
components of the first link followed by those of the second. -/
theorem exists_append {L : Link (𝓡 3) M m} {K : Link (𝓡 3) M n} (T : Tube L) (U : Tube K)
    (h : ∀ i j x y, T i x ≠ U j y) :
    ∃ (L' : Link (𝓡 3) M (m + n)) (T' : Tube L'),
      (∀ i, T' (Fin.castAdd n i) = T i) ∧ ∀ j, T' (Fin.natAdd m j) = U j := by
  have hc : ∀ i j t s, L i t ≠ K j s := fun i j t s e =>
    h i j (t, 0) (s, 0) (by rw [T.core, U.core, e])
  let L' : Link (𝓡 3) M (m + n) :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := Fin.addCases L K
      contMDiff' := Fin.addCases (fun i => by rw [Fin.addCases_left]; exact L.contMDiff i)
        fun j => by rw [Fin.addCases_right]; exact K.contMDiff j
      periodic' := Fin.addCases (fun i => by rw [Fin.addCases_left]; exact L.periodic i)
        fun j => by rw [Fin.addCases_right]; exact K.periodic j
      mfderiv_ne_zero' := Fin.addCases
        (fun i t => by rw [Fin.addCases_left]; exact L.mfderiv_ne_zero i t)
        fun j t => by rw [Fin.addCases_right]; exact K.mfderiv_ne_zero j t
      injective' := fun a b s t e => by
        induction a using Fin.addCases <;> induction b using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] at e
        · exact ⟨congrArg _ (L.injective e).1, (L.injective e).2⟩
        · exact absurd e (hc _ _ _ _)
        · exact absurd e.symm (hc _ _ _ _)
        · exact ⟨congrArg _ (K.injective e).1, (K.injective e).2⟩ }
  let T' : Tube L' :=
    { toFun := Fin.addCases T U
      contMDiff' := Fin.addCases (fun i => by rw [Fin.addCases_left]; exact T.contMDiff i)
        fun j => by rw [Fin.addCases_right]; exact U.contMDiff j
      periodic' := Fin.addCases (fun i => by rw [Fin.addCases_left]; exact T.periodic i)
        fun j => by rw [Fin.addCases_right]; exact U.periodic j
      mfderiv_injective' := Fin.addCases
        (fun i p => by rw [Fin.addCases_left]; exact T.mfderiv_injective i p)
        fun j p => by rw [Fin.addCases_right]; exact U.mfderiv_injective j p
      injective' := fun a b s t w w' e => by
        induction a using Fin.addCases <;> induction b using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] at e
        · exact ⟨congrArg _ (T.injective e).1, (T.injective e).2⟩
        · exact absurd e (h _ _ _ _)
        · exact absurd e.symm (h _ _ _ _)
        · exact ⟨congrArg _ (U.injective e).1, (U.injective e).2⟩
      core' := Fin.addCases
        (fun i t => by
          show Fin.addCases (motive := fun _ => ℝ × ℂ → M) T U _ _ =
            Fin.addCases (motive := fun _ => ℝ → M) L K _ _
          rw [Fin.addCases_left, Fin.addCases_left]
          exact T.core i t)
        fun j t => by
          show Fin.addCases (motive := fun _ => ℝ × ℂ → M) T U _ _ =
            Fin.addCases (motive := fun _ => ℝ → M) L K _ _
          rw [Fin.addCases_right, Fin.addCases_right]
          exact U.core j t }
  exact ⟨L', T', fun i => Fin.addCases_left (motive := fun _ => ℝ × ℂ → M) i,
    fun j => Fin.addCases_right (motive := fun _ => ℝ × ℂ → M) j⟩

end Knot.Tube

end
