/-
The top of the tower of a complex with a variable.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The top of a tower

A complex over the field with two elements has a variable.  Its homology modulo torsion and the
multiples of the variable is an additive functor on homotopy classes of chain maps.

## Main definitions

* `FurtherProofs.FloerNaturality.lowCycles`: the multiples of the variable up to torsion.
* `FurtherProofs.FloerNaturality.towerTop`: the functor.

## Main results

* `FurtherProofs.FloerNaturality.topMap_eq`: homotopic maps agree at the top.
* `FurtherProofs.FloerNaturality.finrank_top_eq_one`: the top is a line if a cycle spans it.
-/

open CategoryTheory FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

section Cycles

variable {M M' : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup M'] [Module (ZMod 2) M']
  {U δ : Module.End (ZMod 2) M} {U' δ' : Module.End (ZMod 2) M'} {φ ψ : M →ₗ[ZMod 2] M'} {v : M}

variable (U δ) in
/-- The cycles that are homologous to multiples of the variable up to torsion. -/
def lowCycles : Submodule (ZMod 2) M :=
  .span _ {v | δ v = 0 ∧ ∃ (n : ℕ) (w : M), δ w = 0 ∧ (U ^ n) (v - U w) ∈ LinearMap.range δ}

/-- Boundaries are low. -/
theorem mem_lowCycles_of_mem_range (h : v ∈ LinearMap.range δ) (hv : δ v = 0) : v ∈ lowCycles U δ :=
  Submodule.subset_span ⟨hv, 0, 0, map_zero δ, by rwa [map_zero, sub_zero]⟩

/-- Chain maps carry cycles to cycles. -/
theorem mem_ker_of_isEquivariantChainMap (h : IsEquivariantChainMap U δ U' δ' φ) (v : M)
    (hv : v ∈ LinearMap.ker δ) : φ v ∈ LinearMap.ker δ' := by
  have e := LinearMap.congr_fun h.2 v
  rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero] at e
  exact e.symm

/-- Chain maps carry low cycles to low cycles. -/
theorem map_mem_lowCycles (h : IsEquivariantChainMap U δ U' δ' φ) (hv : v ∈ lowCycles U δ) :
    φ v ∈ lowCycles U' δ' := by
  have hU : ∀ (n : ℕ) x, φ ((U ^ n) x) = (U' ^ n) (φ x) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      exact congrArg _ (LinearMap.congr_fun h.1 x)
  refine (Submodule.map_span_le φ _ _).2 ?_ (Submodule.mem_map_of_mem hv)
  rintro v ⟨hv, n, w, hw, u, hu⟩
  refine Submodule.subset_span ⟨mem_ker_of_isEquivariantChainMap h v hv, n, φ w,
    mem_ker_of_isEquivariantChainMap h w hw, φ u, ?_⟩
  have h₁ : φ (δ u) = δ' (φ u) := LinearMap.congr_fun h.2 u
  have h₂ : φ (U w) = U' (φ w) := LinearMap.congr_fun h.1 w
  rw [← h₁, hu, hU, map_sub, h₂]

/-- The map of the tops of the towers. -/
def topMap (h : IsEquivariantChainMap U δ U' δ' φ) :
    (LinearMap.ker δ ⧸ (lowCycles U δ).submoduleOf (LinearMap.ker δ)) →ₗ[ZMod 2]
      (LinearMap.ker δ' ⧸ (lowCycles U' δ').submoduleOf (LinearMap.ker δ')) :=
  Submodule.mapQ _ _ (φ.restrict (mem_ker_of_isEquivariantChainMap h)) fun v hv =>
    show φ v ∈ lowCycles U' δ' from map_mem_lowCycles h hv

/-- **Homotopic maps agree at the top.** -/
theorem topMap_eq (h : IsEquivariantChainMap U δ U' δ' φ) (h' : IsEquivariantChainMap U δ U' δ' ψ)
    (H : AreEquivariantlyHomotopic U δ U' δ' φ ψ) : topMap h = topMap h' := by
  obtain ⟨-, -, K, -, hK⟩ := H
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => (Submodule.Quotient.eq _).2 ?_)
  have hv := sub_mem (mem_ker_of_isEquivariantChainMap h v v.2)
    (mem_ker_of_isEquivariantChainMap h' v v.2)
  have e := LinearMap.congr_fun hK v
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 v.2,
    map_zero, add_zero] at e
  exact mem_lowCycles_of_mem_range ⟨K v, e.symm⟩ hv

/-- **The top is a line** if one cycle spans it. -/
theorem finrank_top_eq_one (hv : δ v = 0) (hn : v ∉ lowCycles U δ)
    (h : ∀ w, δ w = 0 → ∃ c : ZMod 2, w - c • v ∈ lowCycles U δ) : Module.finrank (ZMod 2)
      (LinearMap.ker δ ⧸ (lowCycles U δ).submoduleOf (LinearMap.ker δ)) = 1 := by
  refine finrank_eq_one (Submodule.Quotient.mk ⟨v, hv⟩) (fun h0 => hn ?_) fun w => ?_
  · exact (Submodule.Quotient.mk_eq_zero ((lowCycles U δ).submoduleOf (LinearMap.ker δ))).1 h0
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact (h w w.2).imp fun c hc => ((Submodule.Quotient.eq _).2 hc).symm

end Cycles

/-- **The homology modulo torsion and multiples of the variable.** -/
def towerTop : VariableComplex.{0, 0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 2) where
  obj C := .of _ (LinearMap.ker C.differential ⧸
    (lowCycles C.variableMap C.differential).submoduleOf (LinearMap.ker C.differential))
  map {C C'} := Quotient.lift (s := VariableComplex.homSetoid C C')
    (fun φ => ModuleCat.ofHom (topMap φ.2)) fun φ ψ h => congrArg _ (topMap_eq φ.2 ψ.2 h)
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)
  map_comp φ ψ := by
    induction φ, ψ using Quotient.inductionOn₂
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

instance : towerTop.Additive where
  map_add {_ _ φ ψ} := by
    induction φ, ψ using Quotient.inductionOn₂
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

variable {C C' : VariableComplex.{0, 0} (ZMod 2)}

/-- **A map that is not zero at the top** carries some cycle to one that is not low. -/
theorem exists_notMem_lowCycles {φ : C.carrier →ₗ[ZMod 2] C'.carrier}
    {hφ : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ}
    (h : towerTop.map (VariableComplex.homMk φ hφ) ≠ 0) :
    ∃ a, C.differential a = 0 ∧ φ a ∉ lowCycles C'.variableMap C'.differential := by
  by_contra! hno
  exact h (ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    (Submodule.Quotient.mk_eq_zero _).2 (hno v v.2))))

end FurtherProofs.FloerNaturality
