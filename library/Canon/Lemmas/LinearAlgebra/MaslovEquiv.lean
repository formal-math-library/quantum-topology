/-
The Maslov index and linear equivalences.
-/
import Canon.LinearAlgebra.MaslovIndex
import Mathlib.LinearAlgebra.QuadraticForm.Isometry

/-!
# The Maslov index is natural under linear equivalences

## Main results

* `LinearMap.BilinForm.maslovIndexB_compl₁₂`: for a form pulled back along a linear equivalence,
  the Maslov index of three subspaces is that of their images.
-/

noncomputable section

namespace LinearMap.BilinForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- For the pull-back of a form `B` along a linear equivalence `e`, the Maslov index of three
subspaces is the Maslov index for `B` of their images under `e`. -/
theorem maslovIndexB_compl₁₂ (B : LinearMap.BilinForm ℝ W) (e : V →ₗ[ℝ] W)
    (he : Function.Bijective e) (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovIndexB (B.compl₁₂ e e) L₁ L₂ L₃ = maslovIndexB B (L₁.map e) (L₂.map e) (L₃.map e) := by
  have hmem : ∀ x : V × V, x ∈ maslovDomain L₁ L₂ L₃ ↔
      (e x.1, e x.2) ∈ maslovDomain (L₁.map e) (L₂.map e) (L₃.map e) := by
    intro x
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, ← map_add,
      Submodule.mem_map]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨⟨_, h₁, rfl⟩, ⟨_, h₂, rfl⟩⟩, ⟨_, h₃, rfl⟩⟩
    · rintro ⟨⟨⟨a, h₁, ha⟩, ⟨b, h₂, hb⟩⟩, ⟨c, h₃, hc⟩⟩
      obtain rfl := he.1 ha
      obtain rfl := he.1 hb
      obtain rfl := he.1 hc
      exact ⟨⟨h₁, h₂⟩, h₃⟩
  let F : maslovDomain L₁ L₂ L₃ →ₗ[ℝ] maslovDomain (L₁.map e) (L₂.map e) (L₃.map e) :=
    ((e.prodMap e).comp (maslovDomain L₁ L₂ L₃).subtype).codRestrict _ fun x => (hmem x.1).1 x.2
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ heq
      have heq' : (e a, e b) = (e c, e d) := congrArg Subtype.val heq
      rw [Prod.mk.injEq] at heq'
      exact Subtype.ext (Prod.ext (he.1 heq'.1) (he.1 heq'.2))
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨x, rfl⟩ := he.2 a
      obtain ⟨y, rfl⟩ := he.2 b
      exact ⟨⟨(x, y), (hmem (x, y)).2 h⟩, rfl⟩
  have heq : QuadraticMap.Equivalent (maslovForm (B.compl₁₂ e e) L₁ L₂ L₃)
      (maslovForm B (L₁.map e) (L₂.map e) (L₃.map e)) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofBijective F hF
       map_app' := fun x => by
        show maslovForm B (L₁.map e) (L₂.map e) (L₃.map e) (F x) = _
        have hv : (F x : W × W) = (e x.1.1, e x.1.2) := rfl
        simp [maslovForm, hv, map_add] }⟩
  unfold maslovIndexB
  rw [heq.sigPos_eq, heq.sigNeg_eq]

end LinearMap.BilinForm
