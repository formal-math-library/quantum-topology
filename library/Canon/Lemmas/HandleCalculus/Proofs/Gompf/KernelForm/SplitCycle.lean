/-
Cycles that are the difference of chains of two open sets.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Push

/-!
# Cycles split in two parts

Let a cycle be the difference of a chain of an open set `A` and one of an open set `U`, which
together cover the space.  If it bounds, then the common boundary of the two chains bounds in
`A ∩ U`.

## Main result

* `Canon.EdgeTwist.exists_boundary_eq_of_sub`
-/

open Finsupp Set

noncomputable section

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {k : ℕ} (θ : EdgeTwist X R)

/-- If the difference of a chain of `A` and one of `U` is homologous to zero, then their common
boundary bounds in `A ∩ U`. -/
theorem exists_boundary_eq_of_sub {A U : Set X} (hA : IsOpen A) (hU : IsOpen U)
    (hAU : A ∪ U = univ) {a b : TwistedChains X R (k + 1)} (ha : a ∈ twistedWithin R A (k + 1))
    (hb : b ∈ twistedWithin R U (k + 1)) {r : TwistedChains X R (k + 2)}
    (hr : a - b = θ.boundary (k + 1) r) :
    ∃ e ∈ twistedWithin R (A ∩ U) (k + 1), θ.boundary k e = θ.boundary k a := by
  have hmem : θ.boundary (k + 1) r ∈ twistedWithin R A (k + 1) ⊔ twistedWithin R U (k + 1) :=
    hr ▸ sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
  obtain ⟨u, hu, v, hv, w, -, h⟩ := θ.exists_add_boundary_eq hA hU
    (hAU ▸ twistedWithin_univ (R := R).ge trivial) hmem
  rw [← h, map_add, boundary_boundary, add_zero, map_add, sub_eq_iff_eq_add'] at hr
  have he : a - θ.boundary (k + 1) u = b + θ.boundary (k + 1) v := by
    rw [hr]
    abel
  refine ⟨a - θ.boundary (k + 1) u, ?_, by rw [map_sub, boundary_boundary, sub_zero]⟩
  rw [twistedWithin_inter]
  exact ⟨sub_mem ha (θ.boundary_mem_within hu), he ▸ add_mem hb (θ.boundary_mem_within hv)⟩

end Canon.EdgeTwist

end
