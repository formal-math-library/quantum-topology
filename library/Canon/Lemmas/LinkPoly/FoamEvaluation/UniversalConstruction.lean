import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Linear algebra of universal constructions

A universal construction gives to an object the module spanned by the cobordisms into it, divided
by the kernel of the pairing with the cobordisms out of it.

* `LinkPoly.UniversalConstruction.descend`: a map with an adjoint acts on the quotients.
* `LinkPoly.UniversalConstruction.pairingBasis`: dual families that expand the pairing give a
  basis of the quotient, which is then free of finite rank.
-/

open Submodule

noncomputable section

namespace LinkPoly.UniversalConstruction

variable {R S T S' T' P : Type*} [CommRing R] [AddCommGroup S] [Module R S]
  [AddCommGroup T] [Module R T] [AddCommGroup S'] [Module R S'] [AddCommGroup T'] [Module R T']
  [AddCommGroup P] [Module R P]

/-- A map with an adjoint carries the kernel of one pairing into that of the other. -/
theorem ker_le_comap (B : S →ₗ[R] T →ₗ[R] P) (B' : S' →ₗ[R] T' →ₗ[R] P) (f : S →ₗ[R] S')
    (h : ∀ v, ∃ w, ∀ u, B' (f u) v = B u w) :
    LinearMap.ker B ≤ (LinearMap.ker B').comap f := fun u hu => by
  rw [mem_comap, LinearMap.mem_ker]
  ext v
  obtain ⟨w, hw⟩ := h v
  rw [hw, LinearMap.mem_ker.1 hu]
  rfl

/-- The map of the quotients by the kernels of two pairings induced by a map with an adjoint. -/
def descend (B : S →ₗ[R] T →ₗ[R] P) (B' : S' →ₗ[R] T' →ₗ[R] P) (f : S →ₗ[R] S')
    (h : ∀ v, ∃ w, ∀ u, B' (f u) v = B u w) :
    (S ⧸ LinearMap.ker B) →ₗ[R] S' ⧸ LinearMap.ker B' :=
  mapQ _ _ f (ker_le_comap B B' f h)

/-- The induced map sends the class of `u` to that of `f u`. -/
@[simp]
theorem descend_mk (B : S →ₗ[R] T →ₗ[R] P) (B' : S' →ₗ[R] T' →ₗ[R] P) (f : S →ₗ[R] S')
    (h : ∀ v, ∃ w, ∀ u, B' (f u) v = B u w) (u : S) :
    descend B B' f h (Submodule.Quotient.mk u) = Submodule.Quotient.mk (f u) :=
  rfl

/-- Classes are equal exactly when the pairing cannot tell the elements apart. -/
theorem mk_eq_mk_iff (B : S →ₗ[R] T →ₗ[R] P) (u u' : S) :
    (Submodule.Quotient.mk u : S ⧸ LinearMap.ker B) = Submodule.Quotient.mk u' ↔
      ∀ v, B u v = B u' v := by
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.ext_iff]

section PairingBasis

variable {ι : Type*} [Fintype ι] (B : S →ₗ[R] T →ₗ[R] R) (x : ι → S) (y : ι → T)

/-- The coordinates of a class: its pairings with the dual family. -/
def coordinates : (S ⧸ LinearMap.ker B) →ₗ[R] ι → R :=
  (LinearMap.ker B).liftQ (LinearMap.pi fun i => B.flip (y i)) fun u hu => by
    rw [LinearMap.mem_ker] at hu ⊢
    ext i
    simp [hu]

/-- **A basis from dual families.**  If `B (x i) (y j)` is `δ i j` and the pairing expands as
`B u v = ∑ i, B u (y i) * B (x i) v`, the classes of the `x i` are a basis of the quotient. -/
def pairingBasis [DecidableEq ι] (hdual : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hexp : ∀ u v, B u v = ∑ i, B u (y i) * B (x i) v) :
    Module.Basis ι R (S ⧸ LinearMap.ker B) :=
  Module.Basis.ofEquivFun <| LinearEquiv.ofLinearMap
    (f := coordinates B y)
    (g := ∑ i, (LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk (x i))) ∘ₗ LinearMap.proj i)
    (by
      refine LinearMap.ext fun c => funext fun j => ?_
      simp [coordinates, hdual])
    (by
      refine LinearMap.ext fun q => ?_
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.id_coe, id_eq]
      simp only [← Submodule.mkQ_apply, ← map_smul]
      rw [← map_sum]
      refine (mk_eq_mk_iff B _ u).2 fun v => ?_
      simp [coordinates, hexp u v])

/-- The basis consists of the classes of the first family. -/
theorem pairingBasis_apply [DecidableEq ι]
    (hdual : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hexp : ∀ u v, B u v = ∑ i, B u (y i) * B (x i) v) (i : ι) :
    pairingBasis B x y hdual hexp i = Submodule.Quotient.mk (x i) := by
  simp [pairingBasis, Pi.single_apply]

end PairingBasis

end LinkPoly.UniversalConstruction
