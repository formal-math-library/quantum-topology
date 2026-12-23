/-
The numbers of covers that belong to the graphs of genus zero are not zero.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Existence
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Graphs

/-!
# Covers of every graph of genus zero

Every graph of fixed maps of genus zero is the limit of covers of the sphere: at each vertex there
are factorisations of genus zero with the degrees of the edges as cycle lengths.

## Main results

* `GromovWitten.hurwitzWeight_ne_zero`.
-/

open Finset GromovWitten.TorusKnotBrane GromovWitten.FixedMaps

namespace GromovWitten

variable {d a b e : ℕ}

/-- **The number of covers that belong to a graph of genus zero** is not zero, with all branch
points of the vertices over `0` at `0`. -/
theorem hurwitzWeight_ne_zero (hd : 0 < d) (Γ : FixedGraph 0 d 0 a b e) :
    hurwitzWeight (∑ u, branchNumber Γ (.inl u)) Γ ≠ 0 := by
  have he : 0 < e := Nat.pos_of_ne_zero fun he => by
    subst he
    exact hd.ne Γ.degree_sum
  rw [hurwitzWeight, if_pos rfl]
  refine div_ne_zero (prod_ne_zero_iff.2 fun v _ => ?_)
    (prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Γ.degree_pos i).ne')
  have hpos : ∀ k ∈ edgeDegrees Γ.ends (fun i => Γ.degree i) v, 0 < k :=
    List.forall_mem_map.2 fun i _ => Γ.degree_pos i
  have hne := edgeDegrees_ne_nil Γ.connected he (fun i => Γ.degree i) v
  refine coeff_transitiveSeries_ne_zero hpos hne ?_
  have h1 := List.length_pos_of_ne_nil hne
  have h2 := List.length_le_sum_of_one_le _ hpos
  have h3 := sum_edgeDegrees_add_length (ends := Γ.ends) (fun i => Γ.degree i) v
  have h4 : (Γ.genus v : ℕ) = 0 := by omega
  rw [branchNumber, h4, ← h3]
  omega

end GromovWitten
