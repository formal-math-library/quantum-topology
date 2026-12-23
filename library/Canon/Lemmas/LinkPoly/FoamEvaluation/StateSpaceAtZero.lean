/-
State spaces of webs at zero as universal constructions.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialChain
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingExpansion
import Canon.Lemmas.LinkPoly.FoamEvaluation.UniversalClasses
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Trace

/-!
# State spaces at `x₁ = … = x_N = 0`

The state space of a web modulo the symmetric polynomials without constant term is again a
universal construction if the web has an integral splitting: a class vanishes there exactly when
its pairings with the foams out of the web have no constant term.  So over `ℤ` it is the group
spanned by the foams into the web, divided by the combinations that have the value zero with every
foam out of the web, closed foams being evaluated at `x₁ = … = x_N = 0`.  It is free, with as many
basis elements as the web has colourings.

* `GlFoam.StateSpace.AtZero`: the state space at zero, with the maps `GlFoam.StateSpace.mapAtZero`
  and the degrees `GlFoam.StateSpace.partAtZero`.
* `GlFoam.HasIntegralSplitting.zeroEquiv`: it is the universal construction at zero.
* `GlFoam.HasIntegralSplitting.exists_dual_atZero`: dual families of combinations of foams.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

section AtZero

variable (N : ℕ) (k : Type) [CommRing k] (Γ : PlaneWeb)

/-- The pairing of formal combinations of foams into a web and out of it at `x₁ = … = x_N = 0`: two
foams pair to the constant term of the evaluation of their composite. -/
noncomputable def zeroPairing : (FoamBetween PlaneWeb.empty Γ →₀ k) →ₗ[k]
    (FoamBetween Γ PlaneWeb.empty →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun F => Finsupp.linearCombination k fun G =>
    evalZero N k ((F.stack G).toDecoratedFoam.polynomialValue N k)

namespace StateSpace

/-- The state space of a web at `x₁ = … = x_N = 0`. -/
abbrev AtZero : Type :=
  StateSpace N k Γ ⧸ DrawnDiagram.augmentationIdeal N k •
    (⊤ : Submodule (SymPoly N k) (StateSpace N k Γ))

/-- The elements of degree `j` of the state space at zero. -/
noncomputable def partAtZero (j : ℤ) : Submodule k (AtZero N k Γ) :=
  (part N k Γ j).map ((Submodule.mkQ (DrawnDiagram.augmentationIdeal N k •
    (⊤ : Submodule (SymPoly N k) (StateSpace N k Γ)))).restrictScalars k)

variable {Γ}

variable {k} in
/-- A map of state spaces at zero. -/
noncomputable def mapAtZero {Γ' : PlaneWeb}
    (f : StateSpace N k Γ →ₗ[SymPoly N k] StateSpace N k Γ') : AtZero N k Γ →ₗ[k] AtZero N k Γ' :=
  (Submodule.mapQ _ _ f (Submodule.map_le_iff_le_comap.1 (by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top))).restrictScalars k

variable {k} in
/-- A map at zero on a class. -/
theorem mapAtZero_mk {Γ' : PlaneWeb} (f : StateSpace N k Γ →ₗ[SymPoly N k] StateSpace N k Γ')
    (x : StateSpace N k Γ) :
    mapAtZero N f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  rfl

/-- The class at zero of a foam into a web. -/
noncomputable def classAtZero (F : FoamBetween PlaneWeb.empty Γ) : AtZero N k Γ :=
  Submodule.Quotient.mk (foamClass N k F)

/-- The value at zero of the pairing of a class with a foam out of the web. -/
noncomputable def valueAtZero (G : FoamBetween Γ PlaneWeb.empty) : AtZero N k Γ →ₗ[k] k :=
  ((Submodule.restrictScalars k (DrawnDiagram.augmentationIdeal N k •
      (⊤ : Submodule (SymPoly N k) (StateSpace N k Γ)))).liftQ
    ((evalZero N k).toLinearMap ∘ₗ (pairingWith N k G).restrictScalars k) fun y hy =>
      Submodule.smul_induction_on ((Submodule.restrictScalars_mem k _ _).1 hy)
        (fun a ha m _ => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
            map_smul, smul_eq_mul, AlgHom.toLinearMap_apply, map_mul,
            show evalZero N k a = 0 from ha, zero_mul])
        fun y z hy hz => add_mem hy hz).comp
    (Submodule.Quotient.restrictScalarsEquiv k (DrawnDiagram.augmentationIdeal N k •
      (⊤ : Submodule (SymPoly N k) (StateSpace N k Γ)))).symm.toLinearMap

/-- The value at zero on a class. -/
theorem valueAtZero_mk (G : FoamBetween Γ PlaneWeb.empty) (x : StateSpace N k Γ) :
    valueAtZero N k G (Submodule.Quotient.mk x) = evalZero N k (pairingWith N k G x) :=
  rfl

/-- The pairing at zero of two foams. -/
theorem zeroPairing_single (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ PlaneWeb.empty) :
    zeroPairing N k Γ (Finsupp.single F 1) (Finsupp.single G 1) =
      valueAtZero N k G (classAtZero N k F) := by
  rw [classAtZero, valueAtZero_mk, pairingWith_foamClass]
  simp [zeroPairing]

/-- At zero a symmetric polynomial acts by its constant term. -/
theorem mk_smul_atZero (p : SymPoly N k) (x : StateSpace N k Γ) :
    (Submodule.Quotient.mk (p • x) : AtZero N k Γ) =
      evalZero N k p • Submodule.Quotient.mk x := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← algebraMap_smul (SymPoly N k)
    (evalZero N k p) x, ← sub_smul]
  refine Submodule.smul_mem_smul ?_ trivial
  show evalZero N k (p - algebraMap k _ (evalZero N k p)) = 0
  rw [map_sub, AlgHom.commutes]
  exact sub_self _

/-- The classes at zero of foams span. -/
theorem span_classAtZero :
    Submodule.span k (Set.range (classAtZero N k (Γ := Γ))) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction u using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add u v hu hv => exact add_mem hu hv
  | single F p =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, mk_smul_atZero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)

end StateSpace

end AtZero

open StateSpace

namespace HasIntegralSplitting

variable {N : ℕ} {Γ : PlaneWeb}

/-- The values at zero tell the classes at zero apart. -/
theorem eq_zero_of_valueAtZero (h : HasIntegralSplitting N Γ) {x : AtZero N ℤ Γ}
    (hx : ∀ G : FoamBetween Γ PlaneWeb.empty, valueAtZero N ℤ G x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 ((h.mem_smul_top_iff _ x).2 hx)

/-- **The state space at zero as a universal construction**: combinations of foams into the web
modulo those that pair to zero with all foams out of it, closed foams being evaluated at zero. -/
noncomputable def zeroEquiv (h : HasIntegralSplitting N Γ) :
    ((FoamBetween PlaneWeb.empty Γ →₀ ℤ) ⧸ LinearMap.ker (zeroPairing N ℤ Γ)) ≃ₗ[ℤ]
      AtZero N ℤ Γ :=
  LinkPoly.UniversalConstruction.equivOfClasses (zeroPairing N ℤ Γ) (span_classAtZero N ℤ)
    (fun _ => h.eq_zero_of_valueAtZero) (zeroPairing_single N ℤ)

/-- The isomorphism on the class of a foam. -/
theorem zeroEquiv_mk_single (h : HasIntegralSplitting N Γ) (F : FoamBetween PlaneWeb.empty Γ) :
    h.zeroEquiv (Submodule.Quotient.mk (Finsupp.single F 1)) = classAtZero N ℤ F :=
  LinkPoly.UniversalConstruction.equivOfClasses_mk_single ..

/-- **The identity at zero** is a sum of classes times linear forms, whose values at the classes
have the number of colourings as their sum, and every form is a combination of the pairings with
foams. -/
theorem exists_expansion_atZero (h : HasIntegralSplitting N Γ) :
    ∃ (n : ℕ) (φ : Fin n → AtZero N ℤ Γ →ₗ[ℤ] ℤ) (y : Fin n → AtZero N ℤ Γ),
      (∀ a, φ a ∈ Submodule.span ℤ (Set.range (valueAtZero N ℤ (Γ := Γ)))) ∧
      (∀ x, ∑ a, φ a x • y a = x) ∧ ∑ a, φ a (y a) = (Γ.colourings N).card := by
  obtain ⟨n, φ, y, hφ, hy, htr⟩ := h.exists_expansion
  have key : ∀ ψ ∈ Submodule.span (SymPoly N ℤ) (Set.range (pairingWith N ℤ (Γ := Γ))),
      ∃ ψ₀ ∈ Submodule.span ℤ (Set.range (valueAtZero N ℤ (Γ := Γ))),
        ∀ x, ψ₀ (Submodule.Quotient.mk x) = evalZero N ℤ (ψ x) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨G, rfl⟩ := hψ
      exact ⟨_, Submodule.subset_span ⟨G, rfl⟩, fun x => rfl⟩
    | zero => exact ⟨0, zero_mem _, fun x => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨ψ, hψ, h⟩ := ha
      obtain ⟨χ, hχ, h'⟩ := hb
      exact ⟨ψ + χ, add_mem hψ hχ, fun x => by
        rw [LinearMap.add_apply, LinearMap.add_apply, map_add, h, h']⟩
    | smul p b _ hb =>
      obtain ⟨ψ, hψ, h⟩ := hb
      exact ⟨evalZero N ℤ p • ψ, Submodule.smul_mem _ _ hψ, fun x => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, h, smul_eq_mul, smul_eq_mul, map_mul]⟩
  choose φ₀ hφ₀ h₀ using fun a => key (φ a) (hφ a)
  refine ⟨n, φ₀, fun a => Submodule.Quotient.mk (y a), hφ₀, fun x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    conv_rhs => rw [← hy x, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Submodule.mkQ_apply, mk_smul_atZero, h₀]
  · simp only [h₀]
    rw [← map_sum, htr, map_natCast]

/-- The values at zero of pairings span all linear forms. -/
theorem span_valueAtZero (h : HasIntegralSplitting N Γ) :
    Submodule.span ℤ (Set.range (valueAtZero N ℤ (Γ := Γ))) = ⊤ := by
  obtain ⟨n, φ, y, hφ, hy, -⟩ := h.exists_expansion_atZero
  refine Submodule.eq_top_iff'.2 fun ψ => ?_
  have e : ψ = ∑ a, ψ (y a) • φ a := LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← hy x, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hφ a)

/-- The state space at zero is free, with as many basis elements as the web has colourings. -/
theorem free_atZero (h : HasIntegralSplitting N Γ) :
    Module.Free ℤ (AtZero N ℤ Γ) ∧ Module.Finite ℤ (AtZero N ℤ Γ) ∧
      Module.finrank ℤ (AtZero N ℤ Γ) = (Γ.colourings N).card := by
  obtain ⟨n, φ, y, -, hy, htr⟩ := h.exists_expansion_atZero
  have hfin : Module.Finite ℤ (AtZero N ℤ Γ) :=
    Module.Finite.of_surjective (Fintype.linearCombination ℤ y) fun x => ⟨fun a => φ a x, hy x⟩
  have htf : Module.IsTorsionFree ℤ (AtZero N ℤ Γ) :=
    .of_smul_eq_zero fun m x hx => or_iff_not_imp_left.2 fun hm =>
      h.eq_zero_of_valueAtZero fun G => by
        have := congrArg (valueAtZero N ℤ G) hx
        rw [map_smul, map_zero, smul_eq_zero] at this
        exact this.resolve_left hm
  have hfree : Module.Free ℤ (AtZero N ℤ Γ) := inferInstance
  refine ⟨hfree, hfin, ?_⟩
  have hid : ∑ a, (φ a).smulRight (y a) = LinearMap.id := LinearMap.ext fun x => by
    simp [LinearMap.sum_apply, hy]
  have := LinearMap.trace_id ℤ (AtZero N ℤ Γ)
  rw [← hid, map_sum] at this
  simp only [LinearMap.trace_smulRight] at this
  rw [htr] at this
  exact_mod_cast this.symm

/-- **Dual families at zero.**  There are combinations of foams into the web and of foams out of
it, one of each for every colouring of the web, that pair to one if they belong to the same
colouring and to zero otherwise. -/
theorem exists_dual_atZero [DecidableEq {γ // γ ∈ Γ.colourings N}]
    (h : HasIntegralSplitting N Γ) :
    ∃ (v : {γ // γ ∈ Γ.colourings N} → (FoamBetween PlaneWeb.empty Γ →₀ ℤ))
      (w : {γ // γ ∈ Γ.colourings N} → (FoamBetween Γ PlaneWeb.empty →₀ ℤ)),
      ∀ γ γ', zeroPairing N ℤ Γ (v γ) (w γ') = if γ = γ' then 1 else 0 := by
  obtain ⟨hfree, hfin, hrank⟩ := h.free_atZero
  exact LinkPoly.UniversalConstruction.exists_dual
    ((Module.finBasisOfFinrankEq ℤ (AtZero N ℤ Γ) hrank).reindex
      (Finset.equivFin (Γ.colourings N)).symm) (zeroPairing N ℤ Γ)
    (span_classAtZero N ℤ) h.span_valueAtZero (zeroPairing_single N ℤ)

end HasIntegralSplitting

end GlFoam
