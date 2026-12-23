import Canon.Lemmas.Links.Proofs.LieBialgebra.CanonicalDimodule

/-!
# Modules of a quasitriangular Lie bialgebra as dimodules

Let `r = ∑ i, a i ⊗ b i` be a quasitriangular structure on a Lie bialgebra `L`. For a module of the
Lie algebra the dimodule `LieBialgebra.Dimodule.ofAction` has the coaction `v ↦ ∑ i, b i ⊗ a i v`,
and the Drinfeld–Yetter module `Published.LieBialgebra.DrinfeldYetterModule.ofQuasitriangular` has
the coaction `v ↦ ∑ i, a i ⊗ b i v`. The dimodules of `L` are the Drinfeld–Yetter modules of the Lie
bialgebra with the opposite cobracket, on which the flipped tensor `∑ i, b i ⊗ a i` is a
quasitriangular structure. So the two constructions agree, with the flip of `r`.

## Main results

* `Published.Links.QuasitriangularDimodule.equiv_ofQuasitriangular`: the two constructions agree.
* `Published.Links.QuasitriangularDimodule.isQuasitriangular_comm_iff`: every quasitriangular
  structure of the Lie bialgebra with the opposite cobracket is such a flip.
-/

open TensorProduct LieBialgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.QuasitriangularDimodule

open Published.LieBialgebra DrinfeldYetter CanonicalDimodule

variable {k g V : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] {L : LieBialgebra k g}
  {r : g ⊗[k] g} [AddCommGroup V] [Module k V]

/-- The quasitriangular structures of a Lie bialgebra are the flips of those of the Lie bialgebra
with the opposite cobracket. -/
theorem isQuasitriangular_comm_iff :
    (opposite L).IsQuasitriangular (TensorProduct.comm k g g r) ↔ L.IsQuasitriangular r := by
  refine ⟨fun h => ?_, isQuasitriangular_comm⟩
  have h' := isQuasitriangular_comm h
  rwa [TensorProduct.comm_comm, isQuasitriangular_opposite_iff, isQuasitriangular_opposite_iff,
    neg_neg] at h'

/-- For a quasitriangular structure `r` the tensor `r + r₂₁` is invariant. -/
theorem lie_add_comm_eq_zero (h : L.IsQuasitriangular r) (x : g) :
    ⁅x, r + TensorProduct.comm k g g r⁆ = 0 := by
  have h₁ := LinearMap.congr_fun h.1 x
  have h₂ := LinearMap.congr_fun (isQuasitriangular_comm h).1 x
  rw [lie_add, ← LieAlgebra.coboundaryCobracket_apply k r, ← h₁,
    ← LieAlgebra.coboundaryCobracket_apply k, ← h₂, opposite_cobracket, LinearMap.neg_apply,
    add_neg_cancel]

/-- **Modules of a quasitriangular Lie bialgebra.** For a quasitriangular structure `r` of a Lie
bialgebra `L` the dimodule `LieBialgebra.Dimodule.ofAction` of an action of the Lie algebra is the
Drinfeld–Yetter module `Published.LieBialgebra.DrinfeldYetterModule.ofQuasitriangular` of the flip
of `r`, with the same action. The hypotheses on `r` say that it is a quasitriangular structure, by
`lie_add_comm_eq_zero`, and the flips are all the structures on the other side, by
`isQuasitriangular_comm_iff`. -/
theorem equiv_ofQuasitriangular (hL : ∀ x, L.cobracket x = ⁅x, r⁆)
    (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0) (act : g →ₗ[k] Module.End k V)
    (hact : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x) :
    letI := lieRingModule (Dimodule.ofAction (L := L) hL hr hinv act hact)
    haveI := lieModule (Dimodule.ofAction (L := L) hL hr hinv act hact)
    equiv L V ⟨_, this, .ofQuasitriangular
        (isQuasitriangular_comm (L := L) ⟨LinearMap.ext hL, hr⟩) V⟩ =
      Dimodule.ofAction hL hr hinv act hact := by
  let _ := lieRingModule (Dimodule.ofAction (L := L) hL hr hinv act hact)
  have _ := lieModule (Dimodule.ofAction (L := L) hL hr hinv act hact)
  rw [← (isCanonical_iff (L := L) ⟨LinearMap.ext hL, hr⟩ (ofDimodule
    (Dimodule.ofAction hL hr hinv act hact) fun _ _ => rfl)).1 rfl]
  rfl

end Published.Links.QuasitriangularDimodule
