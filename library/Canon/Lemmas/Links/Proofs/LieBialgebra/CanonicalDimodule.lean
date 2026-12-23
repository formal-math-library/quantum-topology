import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldYetter
import Canon.Lemmas.Quantization.QuasitriangularDimodule
import Canon.Published.LieBialgebra.Quasitriangular

/-!
# The canonical modules of a quasitriangular Lie bialgebra

A quasitriangular structure `r = ∑ i, a i ⊗ b i` makes every module of a Lie bialgebra `g` a
Drinfeld–Yetter module. Dimodules have the signs for which they are the Drinfeld–Yetter modules of
the Lie bialgebra with the opposite cobracket. This one has the quasitriangular structure
`∑ i, b i ⊗ a i`, and the dimodules with the coaction `v ↦ ∑ i, b i ⊗ a i · v` are the
Drinfeld–Yetter modules that it gives.

## Main results

* `Published.Links.CanonicalDimodule.isQuasitriangular_comm`: the quasitriangular structure of the
  Lie bialgebra with the opposite cobracket.
* `Published.Links.CanonicalDimodule.isCanonical_iff`: the canonical dimodules.
* `Published.Links.CanonicalDimodule.isCanonical_neg_iff`: the same over one Lie bialgebra.
-/

open TensorProduct LieBialgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.CanonicalDimodule

open Published.LieBialgebra Published.Links.DrinfeldYetter

variable {k g V : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] {L : LieBialgebra k g}
  {r : g ⊗[k] g} [AddCommGroup V] [Module k V]

/-- The Yang–Baxter expression of the flipped tensor is the negative of that of the tensor, with the
three factors in the opposite order. -/
theorem classicalYangBaxter_comm (r : g ⊗[k] g) :
    LieAlgebra.classicalYangBaxter k (TensorProduct.comm k g g r) =
      -TensorProduct.assoc k g g g (TensorProduct.comm k g (g ⊗[k] g)
        ((TensorProduct.comm k g g).toLinearMap.lTensor g
          (LieAlgebra.classicalYangBaxter k r))) := by
  have h : LieAlgebra.yangBaxterMap k g ∘ₗ
      TensorProduct.map (TensorProduct.comm k g g).toLinearMap
        (TensorProduct.comm k g g).toLinearMap ∘ₗ
      (TensorProduct.comm k (g ⊗[k] g) (g ⊗[k] g)).toLinearMap =
      -(TensorProduct.assoc k g g g).toLinearMap ∘ₗ
        (TensorProduct.comm k g (g ⊗[k] g)).toLinearMap ∘ₗ
        (TensorProduct.comm k g g).toLinearMap.lTensor g ∘ₗ LieAlgebra.yangBaxterMap k g :=
    TensorProduct.ext_fourfold' fun p q u v => by
      rw [LinearMap.neg_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comm_tmul, map_tmul,
        LieAlgebra.yangBaxterMap_tmul, map_add, LinearMap.lTensor_tmul, assoc_tmul]
      rw [← lie_skew p u, ← lie_skew q u, ← lie_skew q v]
      simp only [neg_tmul, tmul_neg]
      abel
  exact LinearMap.congr_fun h (r ⊗ₜ r)

/-- With `r` the flipped tensor is a quasitriangular structure of the Lie bialgebra with the
opposite cobracket. -/
theorem isQuasitriangular_comm (h : L.IsQuasitriangular r) :
    (opposite L).IsQuasitriangular (TensorProduct.comm k g g r) := by
  refine ⟨LinearMap.ext fun x => ?_, ?_⟩
  · rw [opposite_cobracket, LinearMap.neg_apply, ← L.comm_cobracket, h.1,
      LieAlgebra.coboundaryCobracket_apply, LieAlgebra.coboundaryCobracket_apply]
    clear h
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]
    | add s t hs ht => rw [map_add, lie_add, lie_add, map_add, hs, ht]
  · rw [LieAlgebra.IsClassicalYangBaxter, classicalYangBaxter_comm, h.2, map_zero, map_zero,
      map_zero, neg_zero]

/-- The quasitriangular structures of the Lie bialgebra with the opposite cobracket are the
negatives of those of the Lie bialgebra. -/
theorem isQuasitriangular_opposite_iff :
    (opposite L).IsQuasitriangular r ↔ L.IsQuasitriangular (-r) := by
  have h1 : LieAlgebra.classicalYangBaxter k (-r) = LieAlgebra.classicalYangBaxter k r := by
    rw [← LieAlgebra.yangBaxterMap_self, neg_tmul, tmul_neg, neg_neg]
    rfl
  have h2 : LieAlgebra.coboundaryCobracket k (-r) = -LieAlgebra.coboundaryCobracket k r :=
    LinearMap.ext fun x => lie_neg x r
  rw [LieBialgebra.IsQuasitriangular, LieBialgebra.IsQuasitriangular,
    LieAlgebra.IsClassicalYangBaxter, LieAlgebra.IsClassicalYangBaxter, h1, h2, opposite_cobracket,
    neg_eq_iff_eq_neg]

section Modules

variable [LieRingModule g V] [LieModule k g V]

/-- A Drinfeld–Yetter module is determined by its coaction. -/
theorem eq_ofQuasitriangular_iff (h : L.IsQuasitriangular r) (M : DrinfeldYetterModule L V) :
    M = .ofQuasitriangular h V ↔ M.coaction = insertAct (act k g V) r := by
  rw [show insertAct (act k g V) r = (DrinfeldYetterModule.ofQuasitriangular h V).coaction from
    LinearMap.ext (insertAct_act r)]
  refine ⟨congrArg _, fun h => ?_⟩
  cases M
  cases h
  rfl

/-- **The canonical dimodules.** Let `r` be a quasitriangular structure of a Lie bialgebra. A
Drinfeld–Yetter module is canonical as a dimodule, in the sense of
`LieBialgebra.Dimodule.IsCanonical`, exactly when it is the Drinfeld–Yetter module
`Published.LieBialgebra.DrinfeldYetterModule.ofQuasitriangular` of its underlying module. Here
`equiv` is the correspondence of all dimodules with Drinfeld–Yetter modules, which keeps the action
and the coaction. -/
theorem isCanonical_iff (h : L.IsQuasitriangular r) (M : DrinfeldYetterModule (opposite L) V) :
    (equiv L V ⟨_, ‹_›, M⟩).IsCanonical r ↔ M = .ofQuasitriangular (isQuasitriangular_comm h) V :=
  (eq_ofQuasitriangular_iff _ _).symm

/-- The canonical dimodules over one Lie bialgebra: when the coaction is negated, they are the
Drinfeld–Yetter modules of the quasitriangular structure `-∑ i, b i ⊗ a i`. -/
theorem isCanonical_neg_iff (h : L.IsQuasitriangular r) (M : DrinfeldYetterModule L V) :
    (equiv L V ⟨_, ‹_›, neg M⟩).IsCanonical r ↔
      M = .ofQuasitriangular (isQuasitriangular_opposite_iff.1 (isQuasitriangular_comm h)) V := by
  rw [eq_ofQuasitriangular_iff, map_neg, ← neg_eq_iff_eq_neg]
  rfl

end Modules

end Published.Links.CanonicalDimodule
