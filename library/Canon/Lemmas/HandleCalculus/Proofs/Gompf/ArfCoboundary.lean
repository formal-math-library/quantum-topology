/-
Twists along the edges make the Arf invariants of the triangles zero.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EdgeTwist
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.CommonCycle
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Arf invariants which form a coboundary

Let a map to a triangulated four-manifold be standard over the edges, with an Arf invariant over
each triangle.  If the invariants of the triangles of each cycle modulo two have the sum zero, then
they form a coboundary.  The twists along the edges where it is not zero make all of them zero.

## Main results

* `HandleCalculus.Gompf.exists_mulVec_eq`: a linear system has a solution if its right side is
  orthogonal to the relations of the left side.
* `HandleCalculus.Gompf.exists_forall_hasArf_zero`: the homotopic map with vanishing invariants.
-/

open Matrix
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

namespace HandleCalculus.Gompf

/-- A linear system has a solution if its right side is orthogonal to the relations of the left
side. -/
theorem exists_mulVec_eq {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K)
    {b : m → K} (h : ∀ z, z ᵥ* A = 0 → z ⬝ᵥ b = 0) : ∃ c, A *ᵥ c = b := by
  classical
  by_contra hb
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range A.mulVecLin) (x := b) (by simpa using hb) inferInstance
  obtain ⟨z, rfl⟩ := (dotProductEquiv K m).surjective f
  refine hf (h z (dotProduct_eq_zero _ fun c => ?_))
  rw [← dotProduct_mulVec]
  exact (Submodule.mem_bot K).1 (hf' ▸ ⟨A *ᵥ c, ⟨c, rfl⟩, rfl⟩)

/-- **After twists all Arf invariants are zero**, if they have the sum zero over each cycle of
triangles. -/
theorem exists_forall_hasArf_zero {M N : ClosedFour} {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) {f : C(M.carrier, N.carrier)} (hf : IsStandardOver f (skeleton T 2))
    {o : T.Simplex 2 → ZMod 2} (ho : ∀ s : T.Simplex 2, HasArf f (T.simplex s.1) (o s))
    (hz : ∀ z, z ᵥ* incidence T = 0 → z ⬝ᵥ o = 0) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ IsStandardOver g (skeleton T 2) ∧
      ∀ s : T.Simplex 2, HasArf g (T.simplex s.1) 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_mulVec_eq (incidence T) hz
  have key : ∀ S : Finset (T.Simplex 1), ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      IsStandardOver g (skeleton T 2) ∧
        ∀ s : T.Simplex 2, HasArf g (T.simplex s.1) (o s + ∑ t ∈ S, incidence T s t * c t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨f, .refl f, hf, by simpa using ho⟩
    | insert t S ht ih =>
      obtain ⟨g, hg, hgs, hgo⟩ := ih
      simp only [Finset.sum_insert ht]
      obtain h0 | h1 : c t = 0 ∨ c t = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c t)
      · exact ⟨g, hg, hgs, by simpa [h0] using hgo⟩
      · obtain ⟨g', hg', hgs', hgo'⟩ := exists_twist hT hgs hgo t
        refine ⟨g', hg.trans hg', hgs', fun s => ?_⟩
        rw [h1, mul_one, add_comm (incidence T s t), ← add_assoc]
        exact hgo' s
  obtain ⟨g, hg, hgs, hgo⟩ := key Finset.univ
  refine ⟨g, hg, hgs, fun s => ?_⟩
  have h := hgo s
  rwa [show ∑ t, incidence T s t * c t = o s from congrFun hc s, CharTwo.add_self_eq_zero] at h

end HandleCalculus.Gompf
