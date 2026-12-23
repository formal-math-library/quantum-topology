/-
The action of a quotient on an abelian kernel.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group

/-!
# The action of a quotient on an abelian kernel

When the kernel of a surjective homomorphism `π : G →* Q` is commutative, conjugation makes `Q`
act on it.  `LinkHomotopy.kernelAct π s a` conjugates `a` by any preimage of `s`.
-/

namespace LinkHomotopy

variable {G Q G' Q' : Type*} [Group G] [Group Q] [Group G'] [Group Q']

/-- The kernel of `π` is commutative. -/
def CommKernel (π : G →* Q) : Prop :=
  ∀ a ∈ π.ker, ∀ b ∈ π.ker, Commute a b

/-- The conjugate of `a` by a chosen preimage of `s`. -/
noncomputable def kernelAct (π : G →* Q) (s : Q) (a : G) : G :=
  Function.invFun π s * a * (Function.invFun π s)⁻¹

variable {π : G →* Q}

/-- On the kernel, the action of the image of `g` is conjugation by `g`. -/
theorem kernelAct_map (hπ : CommKernel π) {a : G} (ha : a ∈ π.ker) (g : G) :
    kernelAct π (π g) a = g * a * g⁻¹ := by
  have h : π (Function.invFun π (π g)) = π g := Function.invFun_eq ⟨g, rfl⟩
  have hk : g⁻¹ * Function.invFun π (π g) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hc := hπ _ hk a ha
  rw [kernelAct]
  calc Function.invFun π (π g) * a * (Function.invFun π (π g))⁻¹
      = g * (g⁻¹ * Function.invFun π (π g) * a) * (Function.invFun π (π g))⁻¹ := by group
    _ = g * (a * (g⁻¹ * Function.invFun π (π g))) * (Function.invFun π (π g))⁻¹ := by rw [hc.eq]
    _ = g * a * g⁻¹ := by group

/-- The action preserves the kernel. -/
theorem kernelAct_mem (s : Q) {a : G} (ha : a ∈ π.ker) : kernelAct π s a ∈ π.ker :=
  (inferInstance : π.ker.Normal).conj_mem a ha _

/-- The action is multiplicative in the quotient. -/
theorem kernelAct_mul (hπ : CommKernel π) (hsurj : Function.Surjective π) (s t : Q) {a : G}
    (ha : a ∈ π.ker) : kernelAct π (s * t) a = kernelAct π s (kernelAct π t a) := by
  obtain ⟨g, rfl⟩ := hsurj s
  obtain ⟨k, rfl⟩ := hsurj t
  rw [← map_mul, kernelAct_map hπ ha, kernelAct_map hπ ha,
    kernelAct_map hπ (Subgroup.Normal.conj_mem inferInstance a ha k)]
  group

/-- The trivial element of the quotient acts trivially. -/
theorem kernelAct_one (hπ : CommKernel π) {a : G} (ha : a ∈ π.ker) : kernelAct π 1 a = a := by
  rw [← map_one π, kernelAct_map hπ ha]
  group

/-- The action is natural in the homomorphism. -/
theorem map_kernelAct {π' : G' →* Q'} {φ : G →* G'} {ψ : Q →* Q'} (hπ : CommKernel π)
    (hπ' : CommKernel π') (hsurj : Function.Surjective π) (hcomm : ∀ g, π' (φ g) = ψ (π g))
    (s : Q) {a : G} (ha : a ∈ π.ker) :
    φ (kernelAct π s a) = kernelAct π' (ψ s) (φ a) := by
  obtain ⟨g, rfl⟩ := hsurj s
  have ha' : φ a ∈ π'.ker := by rw [MonoidHom.mem_ker, hcomm, MonoidHom.mem_ker.1 ha, map_one]
  rw [kernelAct_map hπ ha, ← hcomm, kernelAct_map hπ' ha']
  simp

end LinkHomotopy
