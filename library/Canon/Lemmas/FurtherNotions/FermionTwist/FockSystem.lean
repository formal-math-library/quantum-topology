import Canon.Lemmas.FurtherNotions.FermionTwist.Boundary
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Values
import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Maps
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The Fock spaces of a bordism

The Fock spaces of the spinors on a bordism over the parameters form a local system.

## Main definitions

* `FurtherNotions.endValues B s`: the spinors on the bordism `B` over the parameter `s`, with their
  values at the ends.
* `FurtherNotions.fockSystem B`: the local system of Fock spaces.
* `FurtherNotions.fockMap h`: the isomorphisms of Fock spaces that belong to a map of bordisms.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

open EndValues

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S} {Y₀ Y₁ : LineObject S}
  {Y₀' Y₁' : LineObject S'}

/-- The spinors on a bordism over a parameter, with their values at the ends. -/
def endValues (B : LineBordism Y₀ Y₁) (s : S.space) :
    EndValues (pairing Y₁ s) (pairing Y₀ s) (BordismSpinors B s) where
  outgoing := outgoingValue B s
  incoming := incomingValue B s
  isSymm_outgoing := isSymm_pairing Y₁ s
  isSymm_incoming := isSymm_pairing Y₀ s
  nondegenerate_outgoing := nondegenerate_pairing Y₁ s
  nondegenerate_incoming := nondegenerate_pairing Y₀ s
  exists_iff := exists_boundary_iff B s

/-- The parallel transport of spinors and of their values at the ends. -/
def moveHom (B : LineBordism Y₀ Y₁) (s t : S.space) : Hom (endValues B s) (endValues B t) :=
  ⟨moveSpinors _ _ s t, moveSpinors _ _ s t, moveSpinors _ _ s t⟩

theorem eventually_isIso_moveHom (B : LineBordism Y₀ Y₁) (s : S.space) :
    ∀ᶠ t in 𝓝 s, (moveHom B s t).IsIso := by
  filter_upwards [eventually_move B.family B.core s,
    eventually_move Y₀.toLineFamily (range Y₀.incl) s,
    eventually_move Y₁.toLineFamily (range Y₁.incl) s, eventually_pairing_move Y₁ s,
    eventually_pairing_move Y₀ s, eventually_move_pull B.isIsometricGerm_outgoing s,
    eventually_move_pull B.isIsometricGerm_incoming s] with t h h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h.1, h₁.1, h₀.1, h₂, h₃, fun x => (h₄ x).symm, fun x => (h₅ x).symm⟩

theorem eventually_moveHom_comp (B : LineBordism Y₀ Y₁) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∀ᶠ r in 𝓝 t, (moveHom B t r).comp (moveHom B s t) = moveHom B s r := by
  filter_upwards [eventually_move B.family B.core s,
    eventually_move Y₀.toLineFamily (range Y₀.incl) s,
    eventually_move Y₁.toLineFamily (range Y₁.incl) s] with t h h₀ h₁
  filter_upwards [h.2, h₀.2, h₁.2] with r h h₀ h₁
  exact Hom.ext (LinearMap.ext h) (LinearMap.ext h₁) (LinearMap.ext h₀)

instance (B : LineBordism Y₀ Y₁) (s : S.space) : Module.Finite ℝ (Fock (endValues B s).filling) :=
  have : Module.Finite ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ (BordismSpinors B s))) :=
    .of_basis (Module.finBasis ℝ _).ExteriorAlgebra
  .of_surjective (Fock.mk _) (Fock.mk_surjective _)

/-- The local system of the Fock spaces of a bordism. -/
def fockSystem (B : LineBordism Y₀ Y₁) : LocalSystem S where
  fibre s := Fock (endValues B s).filling
  parity s := Fock.parity _
  parity_parity s := Fock.parity_parity _
  move s t := (moveHom B s t).move
  move_parity s := .of_forall fun t x => Hom.move_parity _ x
  move_move s := by
    filter_upwards [eventually_isIso_moveHom B s, eventually_moveHom_comp B s] with t h h'
    refine ⟨h.bijective_move, ?_⟩
    filter_upwards [eventually_isIso_moveHom B t, h'] with r h₁ h₂
    exact h.move_move h₁ h₂

/-- The pullback of spinors and of their values at the ends. -/
def pullHom {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} (φ : LineBordism.Map f B' B)
    (t : S'.space) : Hom (endValues B (f t)) (endValues B' t) :=
  ⟨pullBordism φ t, pullObject φ.onTarget t, pullObject φ.onSource t⟩

section Map

variable {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B}

theorem outgoingValue_pull (φ : LineBordism.Map f B' B) (t : S'.space)
    (x : BordismSpinors B (f t)) : outgoingValue B' t (pullBordism φ t x) =
      pullObject φ.onTarget t (outgoingValue B (f t) x) :=
  pullSpinors_comm _ _ _ _ φ.outgoing_comp.symm t x

theorem incomingValue_pull (φ : LineBordism.Map f B' B) (t : S'.space)
    (x : BordismSpinors B (f t)) : incomingValue B' t (pullBordism φ t x) =
      pullObject φ.onSource t (incomingValue B (f t) x) :=
  pullSpinors_comm _ _ _ _ φ.incoming_comp.symm t x

theorem isIso_pullHom (h : φ.IsFibrewise) (t : S'.space) : (pullHom φ t).IsIso where
  bijective := bijective_pullBordism h t
  bijective_outgoing := bijective_pullObject h.2.1 t
  bijective_incoming := bijective_pullObject h.1 t
  form_outgoing := pairing_pullObject h.2.1 t
  form_incoming := pairing_pullObject h.1 t
  outgoing := outgoingValue_pull φ t
  incoming := incomingValue_pull φ t

theorem eventually_moveHom_pullHom (φ : LineBordism.Map f B' B) (t : S'.space) : ∀ᶠ r in 𝓝 t,
    (moveHom B' t r).comp (pullHom φ t) = (pullHom φ r).comp (moveHom B (f t) (f r)) := by
  filter_upwards [eventually_move_pull φ.isIsometric t,
    eventually_move_pull φ.onSource.isIsometric t,
    eventually_move_pull φ.onTarget.isIsometric t] with r h h₀ h₁
  exact Hom.ext (LinearMap.ext h) (LinearMap.ext h₁) (LinearMap.ext h₀)

/-- The isomorphisms of Fock spaces that belong to a map of bordisms. -/
def fockMap (h : φ.IsFibrewise) : LocalSystem.Map f (fockSystem B) (fockSystem B') where
  app t := (pullHom φ t).move
  app_parity t x := Hom.move_parity _ x
  app_move t := by
    filter_upwards [eventually_moveHom_pullHom φ t, eventually_isIso_moveHom B' t,
      f.toContinuousMap.continuous.continuousAt.eventually (eventually_isIso_moveHom B (f t))]
      with r hr h₁ h₂ x
    exact ((isIso_pullHom h t).move_move h₁ hr x).trans
      (h₂.move_move (isIso_pullHom h r) rfl x).symm

end Map

end FurtherNotions

end
