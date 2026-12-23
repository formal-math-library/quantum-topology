import Canon.Lemmas.Links.Proofs.TwistedDouble.CentralRep
import Canon.Lemmas.Links.TwistedDouble.CenterModule
import Canon.Lemmas.TwistedQuantumDouble.CenterOfLineMat

/-!
# Central objects of modules over the twisted quantum double, in two versions

A module over the twisted quantum double `D^ω(G)` with a homogeneous basis gives an object of the
Drinfeld centre of `Vec_G^ω`. So does a family of square matrices that moves degrees by conjugation
and multiplies with the scalars of the product of `D^ω(G)`. The two objects are equal when the
matrices are those of the action on the basis; every family is of this form, for exactly one module
up to isomorphism. Here `k` is a field, `G` is finite and `ω` is normalized, as modules over
`D^ω(G)` require; families of matrices give central objects without these assumptions.

## Main definitions

* `Published.Links.ModuleCenter.lineMatData`: the matrices of a module with a homogeneous basis.
* `Published.Links.ModuleCenter.moduleOf`: the module of a family of matrices.

## Main results

* `Published.Links.ModuleCenter.halfBraiding_eq_iff`: the half-braidings are equal exactly if the
  matrices are those of the module.
* `Published.Links.ModuleCenter.exchange_eq_iff`: the same for the exchange isomorphisms.
* `Published.Links.ModuleCenter.lineMatData_moduleOf`: every family of matrices is that of a module
  with a homogeneous basis.
* `Published.Links.ModuleCenter.nonempty_moduleOf_iso`: the matrices determine the module.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

noncomputable section

namespace Published.Links.ModuleCenter

open Published.TwistedDouble
open TwistedQuantumDouble (LineMatData centerOfLineMat)

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c}
  {M : TwistedQuantumDouble.Rep (onTriples ω) hω} {ι : Type} [Fintype ι] [DecidableEq ι]
  {b : Basis ι k M} {d : ι → G}

/-- The matrices by which the elements of `G` act on a module over the twisted quantum double with a
homogeneous basis. -/
def lineMatData (hb : ∀ i, M.proj (d i) (b i) = b i) : LineMatData ω ι where
  deg := d
  N := moduleMat b d
  eq_zero _ _ _ h := moduleMat_eq_zero hb h
  map_one := moduleMat_one hb
  mul_apply g h i j := (theta_mul_moduleMat hb g h i j).symm

variable (hω) in
/-- The module over the twisted quantum double of a family of matrices, on the columns. -/
def moduleOf (L : LineMatData ω ι) : TwistedQuantumDouble.Rep (onTriples ω) hω :=
  centerModule hω (centerOfLineMat L)

omit [Fintype G] [DecidableEq G] in
/-- The exchange matrices of the central object of a family of matrices. -/
theorem exchange_centerOfLineMat (L : LineMatData ω ι) (g : G) :
    exchange (centerOfLineMat L) g = L.N g :=
  Matrix.ext fun i j => TwistedQuantumDouble.centerLineMat_centerOfLineMat L g i j

/-- The standard basis of the module of a family of matrices is homogeneous. -/
theorem proj_moduleOf (L : LineMatData ω ι) (i : ι) :
    (moduleOf hω L).proj (L.deg i) (Pi.basisFun k ι i) = Pi.basisFun k ι i := by
  rw [Pi.basisFun_apply]
  exact proj_single hω (centerOfLineMat L) i

omit [Fintype G] [DecidableEq G] in
/-- A family of matrices is determined by its degrees and its matrices. -/
theorem lineMatData_ext {L L' : LineMatData ω ι} (h : L.deg = L'.deg) (h' : ∀ g, L.N g = L'.N g) :
    L = L' := by
  obtain ⟨_, N, _, _, _⟩ := L
  obtain ⟨_, N', _, _, _⟩ := L'
  obtain rfl := h
  obtain rfl : N = N' := funext h'
  rfl

/-- Every family of matrices is that of a module with a homogeneous basis. -/
theorem lineMatData_moduleOf (L : LineMatData ω ι) :
    lineMatData (proj_moduleOf (hω := hω) L) = L := by
  refine lineMatData_ext rfl fun g => Matrix.ext fun i j => ?_
  refine (congrFun (congrArg _ (Pi.basisFun_apply k ι j)) i).trans ?_
  refine (centerModule_op hω (centerOfLineMat L) _ _ _ i).trans ((if_pos rfl).trans ?_)
  rw [exchange_centerOfLineMat]
  exact congrFun (Matrix.mulVec_single_one (L.N g) j) i

/-- The half-braiding `TwistedQuantumDouble.LineMatData.halfBraiding` of a family of matrices is the
half-braiding `Published.TwistedDouble.moduleHalfBraiding` of a module with a homogeneous basis of
the same degrees exactly if the matrices are those of the action on the module. Every family of
matrices occurs here (`lineMatData_moduleOf`), and so does every module with a homogeneous basis. -/
theorem halfBraiding_eq_iff (L : LineMatData ω ι) (hb : ∀ i, M.proj (L.deg i) (b i) = b i) :
    L.halfBraiding = moduleHalfBraiding hb ↔ L = lineMatData hb := by
  refine ⟨fun h => lineMatData_ext rfl fun g => ?_, fun h => halfBraiding_ext fun g => ?_⟩
  · have e (β : HalfBraiding L.obj) (hβ : β = moduleHalfBraiding hb) :
        exchange (DrinfeldCenter.mk L.obj β) g = moduleMat b L.deg g := by
      rw [hβ]
      exact exchange_moduleHalfBraiding hb g
    exact (exchange_centerOfLineMat L g).symm.trans (e _ h)
  · exact (exchange_centerOfLineMat L g).trans ((congrArg (LineMatData.N · g) h).trans
      (exchange_moduleHalfBraiding hb g).symm)

/-- The exchange isomorphisms `TwistedQuantumDouble.LineMatData.exchange` of a family of matrices
are the isomorphisms `Published.TwistedDouble.moduleExchange` of a module with a homogeneous basis
of the same degrees exactly if the matrices are those of the action on the module. Every family of
matrices occurs here (`lineMatData_moduleOf`), and so does every module with a homogeneous basis. -/
theorem exchange_eq_iff (L : LineMatData ω ι) (hb : ∀ i, M.proj (L.deg i) (b i) = b i) :
    (∀ U, L.exchange U = moduleExchange hb U) ↔ L = lineMatData hb := by
  rw [← halfBraiding_eq_iff]
  refine ⟨fun h => ?_, fun h U => congrArg (fun β => β.β U) h⟩
  exact CentralRep.halfBraiding_ext (funext h)

/-- The module of the matrices of a module with a homogeneous basis is that module. -/
theorem nonempty_moduleOf_iso (hb : ∀ i, M.proj (d i) (b i) = b i) :
    Nonempty (moduleOf hω (lineMatData hb) ≅ M) := by
  have h : (lineMatData hb).halfBraiding = moduleHalfBraiding hb :=
    (halfBraiding_eq_iff (lineMatData hb) hb).2 rfl
  rw [moduleOf, centerOfLineMat, h]
  exact ⟨centerModuleIso hb⟩

end Published.Links.ModuleCenter
