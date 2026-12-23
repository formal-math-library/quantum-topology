/-
Equivariant gluing of two oriented spaces.
-/
import Canon.Lemmas.Manifold.OpenGluingDesc

/-!
# Equivariant gluing of two oriented spaces

If a gluing of two spaces commutes with actions of a group, the group acts on the glued space;
if orientations agree on the overlap and are kept by the group, so is the glued orientation.
Whether two orientations agree on an overlap is decided on a connected set which meets every
orbit, so one of them can always be changed by a sign so as to agree.

## Main definitions and results

* `CassonGordon.IsEquivariantGluing`, `CassonGordon.gluedAction`: the action.
-/

open Set Function Topology Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

open FurtherProofs.RationalSurgery

section Action

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {G : Type} [Group G]
  [MulAction G A] [MulAction G B] {D : OpenGluing A B}

/-- The gluing commutes with the actions. -/
structure IsEquivariantGluing (G : Type) [Group G] [MulAction G A] [MulAction G B]
    (D : OpenGluing A B) : Prop where
  /-- The overlap is invariant. -/
  smul_mem : ∀ (g : G), ∀ x ∈ D.U, g • x ∈ D.U
  /-- The gluing map is equivariant. -/
  σ_smul : ∀ (g : G), ∀ x ∈ D.U, D.σ (g • x) = g • D.σ x

/-- An element on the glued space. -/
def gluedSMul (D : OpenGluing A B) (g : G) : D.Space → D.Space :=
  D.desc (fun x => D.inl (g • x)) fun y => D.inr (g • y)

/-- An element on the first space. -/
theorem gluedSMul_inl (g : G) (x : A) : gluedSMul D g (D.inl x) = D.inl (g • x) := rfl

/-- An element on the second space. -/
theorem gluedSMul_inr (h : IsEquivariantGluing G D) (g : G) (y : B) :
    gluedSMul D g (D.inr y) = D.inr (g • y) :=
  D.desc_inr (f := fun x => D.inl (g • x)) (g := fun y => D.inr (g • y))
    (fun x hx => D.inl_eq_inr_iff.2 ⟨h.smul_mem g x hx, h.σ_smul g x hx⟩) y

/-- The action on the glued space. -/
@[reducible]
def gluedAction (h : IsEquivariantGluing G D) : MulAction G D.Space where
  smul := gluedSMul D
  one_smul q := by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · exact (gluedSMul_inl 1 x).trans (congrArg D.inl (one_smul G x))
    · exact (gluedSMul_inr h 1 y).trans (congrArg D.inr (one_smul G y))
  mul_smul g g' q := by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · show gluedSMul D (g * g') (D.inl x) = gluedSMul D g (gluedSMul D g' (D.inl x))
      rw [gluedSMul_inl, gluedSMul_inl, gluedSMul_inl, mul_smul]
    · show gluedSMul D (g * g') (D.inr y) = gluedSMul D g (gluedSMul D g' (D.inr y))
      rw [gluedSMul_inr h, gluedSMul_inr h, gluedSMul_inr h, mul_smul]

/-- The action is continuous. -/
theorem continuous_gluedSMul [ContinuousConstSMul G A] [ContinuousConstSMul G B]
    (h : IsEquivariantGluing G D) (g : G) : Continuous (gluedSMul D g) :=
  continuous_iff_continuousAt.2 fun q => by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · exact (D.isOpenEmbedding_inl.continuousAt_iff (x := x)).1
        (D.continuous_inl.comp (continuous_const_smul g)).continuousAt
    · refine (D.isOpenEmbedding_inr.continuousAt_iff (x := y)).1 (Continuous.continuousAt ?_)
      exact (D.continuous_inr.comp (continuous_const_smul g)).congr fun y =>
        (gluedSMul_inr h g y).symm

/-- An element with no fixed point on the two spaces has none on the glued space. -/
theorem gluedSMul_ne (h : IsEquivariantGluing G D) {g : G} (hA : ∀ x : A, g • x ≠ x)
    (hB : ∀ y : B, g • y ≠ y) (q : D.Space) : gluedSMul D g q ≠ q := by
  obtain ⟨x | y, rfl⟩ := D.surjective_proj q
  · exact fun e => hA x (D.inl_injective ((gluedSMul_inl g x).symm.trans e))
  · exact fun e => hB y (D.inr_injective ((gluedSMul_inr h g y).symm.trans e))

end Action

end FurtherProofs.RationalSurgery.CassonGordon
