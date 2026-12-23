/-
Irreducible flat connections over the components of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.IrreducibleParts

/-!
# Flat connections over the components

The flat connections over a component of a slice are the restrictions of the connections over the
slice which are flat over the component.  So they are irreducible if these are so.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.isIrreducibleOver_component`
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

/-- **Flat connections over a component** are irreducible if those over the slice which are flat
over the component are irreducible there. -/
theorem isIrreducibleOver_component {N : SliceDatum (𝓡 3)} {R : Set N.Slice}
    (h : ∀ a, N.bundle.IsConnection a → ∀ x, (∀ y ∈ connectedComponent x, ∀ i j,
      N.bundle.curvature a i j y = 0) → N.bundle.IsIrreducibleOver (R ∩ connectedComponent x) a)
    (k : ConnectedComponents N.Slice) {b : (N.component k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : (0 : SliceTerm (N.component k).bundle).IsCritical b) :
    (N.component k).bundle.IsIrreducibleOver (N.inclusion k ⁻¹' R) b := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
  have hj := N.isClopenPart_component x
  obtain ⟨a, rfl, ha⟩ : ∃ a, a ∘ N.inclusion x = b ∧ N.bundle.IsConnection a :=
    ⟨_, Function.extend_comp hj.injective b 0, hj.isConnection_extend hb.1⟩
  have h1 := h a ha x fun y hy i j => by
    obtain ⟨z, rfl⟩ : ∃ z, N.inclusion x z = y := ⟨⟨y, ConnectedComponents.coe_eq_coe'.2 hy⟩, rfl⟩
    exact (QuaternionBundle.curvature_comp hj.isIdentification (hj.mem_source z)
      (ha.1.isDiffAt _) i j).symm.trans (hb.curvature_eq_zero i j z)
  exact fun f hf y hy => h1.comp hj f (fun z hz => hf z hz.1) y
    ⟨hy, ConnectedComponents.coe_eq_coe'.1 y.2⟩

end FurtherProofs.Orbifold.SliceDatum
