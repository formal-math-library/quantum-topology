/-
The complement of a string link and the exterior of its tubular neighbourhoods.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.SingularHomology.TubeExteriorHomotopy

/-!
# The exterior of a string link

## Main result

* `DiscStringLink.exists_homotopyEquiv_complement`: the complement of a string link is homotopy
  equivalent to that of an open tubular neighbourhood.
-/

open Metric Set Topology unitInterval

namespace DiscStringLink

/-- **The complement of a string link is that of an open tubular neighbourhood, up to homotopy.**
The neighbourhood consists of the points `t i (s, z)` with `‖z‖ < 1`, for disjoint open embeddings
`t i` of `[0, 1] × ℂ` in the cylinder with the strings as cores.  The inclusion of its complement in
that of the strings is a homotopy equivalence. -/
theorem exists_homotopyEquiv_complement {n : ℕ} {L : Fin n → ℝ → ℂ × ℝ}
    {t : Fin n → I × ℂ → closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1} (ht : ∀ i, IsOpenEmbedding (t i))
    (hd : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))
    (hL : ∀ i (s : I), (t i (s, 0) : ℂ × ℝ) = L i s) :
    ∃ e : ContinuousMap.HomotopyEquiv {x | ∀ i s z, ‖z‖ < 1 → t i (s, z) ≠ x} (complement L),
      ∀ x, (e x : ℂ × ℝ) = x.1 := by
  have h1 : {x | ∀ i s z, ‖z‖ < 1 → t i (s, z) ≠ x} =
      SingularHomology.TubeRemoval.exterior t univ := by
    ext x
    simp [SingularHomology.TubeRemoval.exterior]
  have h2 : ∀ x, x ∈ SingularHomology.TubeRemoval.coresCompl t univ ↔ (x : ℂ × ℝ) ∈ complement L :=
    fun x => by
      simp only [SingularHomology.TubeRemoval.coresCompl, complement, mem_compl_iff, mem_iUnion,
        mem_sdiff, x.2, true_and, mem_univ, exists_const]
      refine not_congr (exists_congr fun i => ⟨?_, ?_⟩)
      · rintro ⟨⟨u, z⟩, rfl : z = 0, rfl⟩
        exact ⟨u, u.2, (hL i u).symm⟩
      · rintro ⟨u, hu, h⟩
        exact ⟨(⟨u, hu⟩, 0), rfl, Subtype.ext ((hL i ⟨u, hu⟩).trans h)⟩
  obtain ⟨e, he⟩ := SingularHomology.TubeRemoval.exists_homotopyEquiv t univ ht hd finite_univ
  let f : SingularHomology.TubeRemoval.coresCompl t univ ≃ₜ complement L :=
    { toFun x := ⟨x.1, (h2 _).1 x.2⟩
      invFun x := ⟨⟨x.1, x.2.1⟩, (h2 _).2 x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(Homeomorph.setCongr h1).toHomotopyEquiv.trans (e.trans f.toHomotopyEquiv), fun x =>
    congrArg Subtype.val (he _)⟩

end DiscStringLink
