import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.Homology

/-!
# Closed walks on the sphere cross themselves evenly

On a map of genus zero the edges along a closed path are the boundary of a set of 2-cells, modulo
two. So an edge with one 2-cell on both of its sides occurs an even number of times.

## Main results

* `CombinatorialMapB.flip_mem_of_isPath`: a closed path without repetitions that runs along such an
  edge also runs back.
* `CombinatorialMapB.isPath_iterate`: the walk around a 2-cell is a path.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- A closed path on the sphere that runs along an edge with one 2-cell on both of its sides runs
back along it as well, if it takes no dart twice. -/
theorem flip_mem_of_isPath (hM : M.HasGenus 0) {γ : List D} {u : V} (hγ : M.IsPath γ u u)
    (hnd : γ.Nodup) {d : D} (hd : d ∈ γ) (hf : M.face d = M.face (M.flip d)) : M.flip d ∈ γ := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype F := Fintype.ofFinite F
  have hc : M.pathChain γ ∈ M.cycleSpace := (M.mem_cycleSpace _).2 fun v => by
    rw [M.star_dotProduct_pathChain v γ u u hγ]
    exact CharTwo.add_self_eq_zero _
  have htop : M.boundariesInCycles = ⊤ := by
    have h1 := M.card_homology 0 hM
    rw [pow_zero, Nat.card_eq_one_iff_unique] at h1
    exact Submodule.Quotient.subsingleton_iff.1 h1.1
  obtain ⟨f, hf'⟩ : (⟨M.pathChain γ, hc⟩ : M.cycleSpace) ∈ M.boundariesInCycles :=
    htop ▸ Submodule.mem_top
  have hzero : M.pathChain γ (M.edge d) = 0 := by
    have := congrFun hf' (M.edge d)
    rw [Fintype.linearCombination_apply, Finset.sum_apply] at this
    refine this.symm.trans (Finset.sum_eq_zero fun p _ => ?_)
    rw [Pi.smul_apply, M.dual_star_edge, hf, CharTwo.add_self_eq_zero, smul_zero]
  by_contra hno
  have hone : (γ.map M.edge).count (M.edge d) = 1 := by
    rw [List.count, List.countP_map, ← List.count_eq_one_of_mem hnd hd, List.count]
    refine List.countP_congr fun x hx => ?_
    simp only [Function.comp_apply, beq_iff_eq]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rcases (M.edge_eq_iff d x).1 e.symm with rfl | rfl
    exacts [rfl, absurd hx hno]
  rw [pathChain, hone] at hzero
  exact one_ne_zero hzero

/-- The walk around a 2-cell is a path. -/
theorem isPath_iterate : ∀ (n : ℕ) (x : D), M.IsPath (List.iterate (⇑(M.rot⁻¹ * M.flip)) x n)
    (M.vert x) (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] x))
  | 0, _ => rfl
  | n + 1, x => by
    refine ⟨rfl, ?_⟩
    have h : M.vert ((M.rot⁻¹ * M.flip) x) = M.vert (M.flip x) := by
      rw [← M.vert_rot_eq, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [← h]
    exact isPath_iterate n _

end CombinatorialMapB
