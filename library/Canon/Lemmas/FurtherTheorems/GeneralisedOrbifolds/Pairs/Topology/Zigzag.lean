/-
A bordism with its incoming end bent is the bordism glued to a bent cylinder.
-/
import Canon.Lemmas.Bordism.Dual

/-!
# Bending a bordism with a bent cylinder

A bordism `W : M → N` may be read as a bordism `∅ → N ⊔ M̄`.  This bent bordism is a gluing of the
bent cylinder over `M` and of `W ⊔ M̄`, and `W` comes back from it by a zigzag.

## Main results

* `BordismB.Hom.mk_bendIn_comp`: `W` from its bent form.
* `BordismB.exists_isGluing_bendIn`: the bent form as a gluing.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **A bordism from its bent form**: the bent bordism beside a cylinder, followed by a bent
cylinder that joins the two ends `M̄` and `M`. -/
theorem Hom.mk_bendIn_comp (W : BordismB M N) :
    (Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) ▷ M ≫
        (α_ N M.reverse M).hom ≫ N ◁ ε_ M M.reverse ≫ (ρ_ N).hom =
      (λ_ M).hom ≫ (Hom.mk W : M ⟶ N) := by
  obtain ⟨a₁, a₂, h⟩ := exists_isGluing_cylinder_self W
  obtain ⟨b₁, b₂, hC⟩ := exists_isGluing_self_cylinder (cylinder M)
  obtain ⟨c₁, c₂, hD⟩ := exists_isGluing_self_cylinder W
  have h1 : (Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) ▷ M ≫
      (α_ N M.reverse M).hom =
      Hom.mk ((W.bendIn.sum (cylinder M)).relabelOut (sumAssoc N M.reverse M)
        (preserves_sumAssoc N M.reverse M)) :=
    Hom.mk_comp_ofDiffeo _ _ _
  have h2 : (λ_ M).hom ≫ (Hom.mk W : M ⟶ N) ≫ (ρ_ N).inv =
      Hom.mk ((W.relabelIn (emptySum M) (preserves_emptySum M)).relabelOut (sumEmpty N).symm
        (preserves_symm (sumEmpty N) (preserves_sumEmpty N))) := by
    rw [← Category.assoc, show (λ_ M).hom ≫ (Hom.mk W : M ⟶ N) =
      Hom.mk (W.relabelIn (emptySum M) (preserves_emptySum M)) from Hom.ofDiffeo_comp_mk _ _ _]
    exact Hom.mk_comp_ofDiffeo _ _ _
  have h3 : (Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) ▷ M ≫
      (α_ N M.reverse M).hom ≫ N ◁ ε_ M M.reverse =
      (λ_ M).hom ≫ (Hom.mk W : M ⟶ N) ≫ (ρ_ N).inv := by
    rw [← Category.assoc, h1, h2]
    exact Hom.mk_comp_mk_eq_of_isGluing (h.zigzag hC hD)
  rw [← cancel_mono (ρ_ N).inv]
  simpa using h3

/-- **The bent form of a bordism** is a gluing of the bent cylinder and of the bordism beside a
cylinder. -/
theorem exists_isGluing_bendIn (W : BordismB M N) :
    ∃ j₁ j₂, IsGluing (cylinder M).bendIn (W.sum (cylinder M.reverse)) W.bendIn j₁ j₂ := by
  refine Hom.mk_comp_mk_eq_mk_iff.1 ?_
  have h := (tensorRightHomEquiv (𝟙_ (ClosedOrientedManifold m)) M M.reverse N).symm_apply_eq.1
    (Hom.mk_bendIn_comp W)
  change η_ M M.reverse ≫ (Hom.mk W : M ⟶ N) ▷ M.reverse = _
  rw [h]
  simp [tensorRightHomEquiv, unitors_equal]

end BordismB
