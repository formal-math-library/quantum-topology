/-
The signs of ordered triangles in lifted tetrahedra are official incidence numbers.
-/
import Canon.Lemmas.Links2.Proofs.TorusTheorem.BaseWeight
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.TriangleSign
import Canon.Published2.SimplicialOrientation.Incidence

/-!
# The sign of an ordered triangle in a tetrahedron

In the proof of the sphere theorem a tetrahedron `q` of a covering lies over a tetrahedron of a
simplicial complex `K`, which is oriented by a relation `P` between four points.  The sign
`Canon.SphereTheorem.triangleSign` of an ordered triangle of `q` is that of the order of the
vertices which ends with the missing vertex.  The official incidence number
`Published2.SimplicialOrientation.incidence` of the triangle below is the sign of the order which
starts with the missing vertex, and this order is obtained by an odd permutation.

## Main result

* `Published2.Links.SphereTheorem.triangleSign_eq`: the sign is minus the incidence number.
-/

open Geometry
open Canon.SphereTheorem (triangleSign)
open Published2.SimplicialOrientation (incidence)
open scoped Classical

namespace Published2.Links.SphereTheorem

/-- Let `P` hold for the orders of the tetrahedra of `K` that are positive for the orientation `ω`,
and let `c` send the four points of `q` to the vertices of a tetrahedron of `K`.  The sign in `q` of
a list of three points of `q` is minus the official incidence number of the list below it, and the
sign of all other lists is zero. -/
theorem triangleSign_eq {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} {ω : K.Orientation 3} {P : E → E → E → E → Prop}
    (hP : BaseWeight.IsSignOf P ω) {c : X → E} {q : Finset X} (hq : q.card = 4)
    (hc : Set.InjOn c q) (hK : q.image c ∈ K.faces) (τ : Fin 3 → X) :
    triangleSign P c q τ = if ∀ i, τ i ∈ q then -incidence ω (q.image c) (c ∘ τ) else 0 := by
  have hcard : (Finset.univ.image τ).card ≤ 3 := Finset.card_image_le
  split_ifs with hτ
  · have hsub : ∀ d ∈ q, insert d (Finset.univ.image τ) ⊆ q := fun d hd =>
      Finset.insert_subset hd (Finset.image_subset_iff.2 fun i _ => hτ i)
    -- only the missing vertex contributes to the incidence number
    have hsum : incidence ω (q.image c) (c ∘ τ) =
        ∑ d ∈ q, if insert d (Finset.univ.image τ) = q then ω.toFun (Fin.cons (c d) (c ∘ τ))
          else 0 := by
      rw [incidence, Finset.sum_image hc]
      refine Finset.sum_congr rfl fun d hd => if_congr ?_ rfl rfl
      rw [← Finset.image_image, ← Finset.image_insert]
      refine ⟨fun h => Finset.eq_of_subset_of_card_le (hsub d hd) ?_, fun h => by rw [h]⟩
      rw [← Finset.card_image_of_injOn hc, ← h]
      exact Finset.card_image_le
    rw [hsum]
    by_cases hd : ∃ d, d ∉ Finset.univ.image τ ∧ q = insert d (Finset.univ.image τ)
    · obtain ⟨d, hd, hdq⟩ := hd
      have hdm : d ∈ q := hdq ▸ Finset.mem_insert_self _ _
      have hother : ∀ e ∈ q, e ≠ d → (if insert e (Finset.univ.image τ) = q then
          ω.toFun (Fin.cons (c e) (c ∘ τ)) else 0) = 0 := fun e _ he => if_neg fun h =>
        (Finset.mem_insert.1 (h.symm ▸ hdm)).elim (he ·.symm) hd
      rw [Canon.SphereTheorem.triangleSign_eq hd hdq, Finset.sum_eq_single_of_mem d hdm hother,
        if_pos hdq.symm]
      -- the two orders of the four points differ by an odd permutation
      let v : Fin 4 → E := ![c (τ 0), c (τ 1), c (τ 2), c d]
      have himg : Finset.univ.image v = q.image c := by
        rw [hdq, Finset.image_insert, Finset.image_image, TriangleSurface.image_univ_fin_four]
        ext x
        simp [v, Fin.exists_fin_succ, eq_comm]
        tauto
      have hv : K.IsOrderedFace v := by
        refine ⟨?_, himg ▸ hK⟩
        have h := Finset.card_image_iff.1 (show (Finset.univ.image v).card = Finset.univ.card by
          rw [himg, Finset.card_image_of_injOn hc, hq, Finset.card_fin])
        rwa [Finset.coe_univ, Set.injOn_univ] at h
      have hcons : (Fin.cons (c d) (c ∘ τ) : Fin 4 → E) = v ∘ (finRotate 4).symm :=
        funext fun i => by fin_cases i <;> rfl
      have hPv : P (c (τ 0)) (c (τ 1)) (c (τ 2)) (c d) ↔ ω.toFun v = 1 := hP v hv
      rw [hcons, ω.toFun_comp_perm, show Equiv.Perm.sign (finRotate 4).symm = -1 by decide]
      rcases ω.toFun_eq_one_or v hv with h | h <;> simp [hPv, h]
    · rw [triangleSign, dif_neg hd, Finset.sum_eq_zero, neg_zero]
      intro d _
      refine if_neg fun h => hd ⟨d, fun hdτ => ?_, h.symm⟩
      rw [Finset.insert_eq_of_mem hdτ] at h
      rw [h] at hcard
      omega
  · refine dif_neg ?_
    rintro ⟨d, -, hd⟩
    exact hτ fun i => hd ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ i))

end Published2.Links.SphereTheorem
