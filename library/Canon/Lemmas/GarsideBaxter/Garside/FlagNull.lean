import Canon.Lemmas.GarsideBaxter.Garside.GermGroup
import Canon.Lemmas.GarsideBaxter.Polyhedron.OrderFlag

/-!
# The flag complex of a Garside germ is finitely null

In the group of a germ two elements have a meet, right multiplication by the element `Δ` preserves
the order by positive quotients, and every element lies below a power of `Δ`. So the flag complex
of the simple elements is finitely null.

* `GarsideBaxter.GarsideGerm.isFinitelyNull_flag`: the flag complex is finitely null.
-/

namespace GarsideBaxter.GarsideGerm

open Polyhedron

variable {P : Type*} {G : GarsideGerm P}

/-- The flag complex of the simple elements of a germ is finitely null. -/
theorem isFinitelyNull_flag : IsFinitelyNull (flag (Set.range G.gen)) := by
  have e : {x | x ∈ G.pos ∧ x⁻¹ * G.delta ∈ G.pos} = Set.range G.gen :=
    Set.ext fun _ => mem_range_gen_iff.symm
  rw [← e]
  exact isFinitelyNull_flag_of_glb delta_mem_pos (fun _ => eq_one_of_mem_pos_of_inv_mem_pos)
    (fun _ => delta_inv_mul_mul_delta_mem_pos_iff)
    (fun g => (exists_delta_pow_mul_mem_pos g).imp fun k hk => hk k le_rfl) exists_glb

end GarsideBaxter.GarsideGerm
