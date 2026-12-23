/-
Lagrangian submodules under a linear equivalence that carries one bilinear form to another.
-/
import Canon.LinearAlgebra.Lagrangian

/-!
# Transport of Lagrangian submodules

A linear equivalence that carries a bilinear form to another one carries the Lagrangian
submodules of the first to those of the second.  On a closed oriented surface this is how the
Lagrangian subgroups of the first cohomology, for the cup product pairing, correspond under
Poincaré duality to those of the first homology, for the intersection pairing.

## Main results

* `LinearMap.BilinForm.isLagrangianB_map_equiv_iff`: for a linear equivalence `e` with
  `ω (e a) (e b) = β a b`, the image of `L` under `e` is Lagrangian for `ω` if and only if `L` is
  Lagrangian for `β`.
-/

namespace LinearMap.BilinForm

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- **Lagrangian submodules correspond under an isometry**: if the linear equivalence `e` carries
the form `β` to the form `ω`, then the image of a submodule `L` under `e` is Lagrangian for `ω`
if and only if `L` is Lagrangian for `β`. -/
theorem isLagrangianB_map_equiv_iff (e : V ≃ₗ[R] W) {β : LinearMap.BilinForm R V}
    {ω : LinearMap.BilinForm R W} (h : ∀ a b, ω (e a) (e b) = β a b) (L : Submodule R V) :
    ω.IsLagrangianB (L.map (e : V →ₗ[R] W)) ↔ β.IsLagrangianB L := by
  constructor
  · rintro ⟨h0, hmax⟩
    refine ⟨fun a ha b hb => ?_, fun L' hL' h0' => ?_⟩
    · rw [← h]
      exact h0 _ (Submodule.mem_map_of_mem ha) _ (Submodule.mem_map_of_mem hb)
    · have key := hmax (L'.map (e : V →ₗ[R] W)) (Submodule.map_mono hL') (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (h a b).trans (h0' a ha b hb))
      intro x hx
      obtain ⟨y, hy, hxy⟩ := key (Submodule.mem_map_of_mem hx)
      rwa [← e.injective hxy]
  · rintro ⟨h0, hmax⟩
    refine ⟨?_, fun L' hL' h0' => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (h a b).trans (h0 a ha b hb)
    · have key := hmax (L'.comap (e : V →ₗ[R] W))
        (fun x hx => hL' (Submodule.mem_map_of_mem hx))
        (fun a ha b hb => (h a b).symm.trans (h0' _ ha _ hb))
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact Submodule.mem_map_of_mem (key hy)

end LinearMap.BilinForm
