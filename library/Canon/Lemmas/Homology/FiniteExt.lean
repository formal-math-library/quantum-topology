import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Modules with finite `Ext` into finite-dimensional modules

For an algebra `A` over a field `k`, a module has finite `Ext` when all its `Ext` groups into a
finite-dimensional module are finite-dimensional and vanish in large degrees.

* `ModuleCat.HasFiniteExt`: the property.
* `ModuleCat.HasFiniteExt.of_shortExact_middle`, `ModuleCat.HasFiniteExt.of_shortExact_right`:
  the middle and last term of a short exact sequence.
* `ModuleCat.hasFiniteExt_self`: `A` has it.
* `ModuleCat.hasFiniteExt_pi`: finite products of modules with it have it.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace ModuleCat

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

variable (k) in
/-- All `Ext` groups into finite-dimensional modules are finite-dimensional and vanish in large
degrees. -/
def HasFiniteExt (X : ModuleCat.{u} A) : Prop :=
  ∀ V : ModuleCat.{u} A, FiniteDimensional k V →
    (∀ q, FiniteDimensional k (Ext X V q)) ∧ ∃ N, ∀ q, N ≤ q → Subsingleton (Ext X V q)

/-- The middle of an exact sequence of finite-dimensional spaces is finite-dimensional. -/
theorem finiteDimensional_of_forall_exists {U V W : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    [FiniteDimensional k U] [FiniteDimensional k W] (h : ∀ v, g v = 0 → ∃ u, f u = v) :
    FiniteDimensional k V := by
  refine Module.finite_def.mpr ?_
  refine Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_
  · exact IsNoetherian.noetherian _
  · have e : (⊤ : Submodule k V) ⊓ LinearMap.ker g = ((⊤ : Submodule k U).map f) ⊓ LinearMap.ker g
        := by
      refine le_antisymm (fun v hv => ⟨?_, hv.2⟩) (inf_le_inf_right _ le_top)
      obtain ⟨u, rfl⟩ := h v hv.2
      exact ⟨u, trivial, rfl⟩
    rw [e]
    have : FiniteDimensional k ((⊤ : Submodule k U).map f) := inferInstance
    have := Submodule.finiteDimensional_of_le
      (inf_le_left : ((⊤ : Submodule k U).map f) ⊓ LinearMap.ker g ≤ _)
    exact Module.Finite.iff_fg.mp inferInstance

/-- The middle of an exact sequence vanishes with its neighbours. -/
theorem subsingleton_of_forall_exists {U V W : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    [Subsingleton U] [Subsingleton W] (h : ∀ v, g v = 0 → ∃ u, f u = v) : Subsingleton V := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨u, rfl⟩ := h v (Subsingleton.elim _ _)
  rw [Subsingleton.elim u 0, map_zero]

variable {S : ShortComplex (ModuleCat.{u} A)}

/-- In a short exact sequence the middle has finite `Ext` if the outer terms have. -/
theorem HasFiniteExt.of_shortExact_middle (hS : S.ShortExact) (h₁ : HasFiniteExt k S.X₁)
    (h₃ : HasFiniteExt k S.X₃) : HasFiniteExt k S.X₂ := by
  intro V hV
  obtain ⟨f₁, N₁, z₁⟩ := h₁ V hV
  obtain ⟨f₃, N₃, z₃⟩ := h₃ V hV
  have key : ∀ q, ∀ x : Ext S.X₂ V q,
      (Ext.mk₀ S.f).precompOfLinear k V (zero_add q) x = 0 →
        ∃ y, (Ext.mk₀ S.g).precompOfLinear k V (zero_add q) y = x := fun q x hx =>
    Ext.contravariant_sequence_exact₂ hS V x hx
  refine ⟨fun q => ?_, max N₁ N₃, fun q hq => ?_⟩
  · have := f₁ q
    have := f₃ q
    exact finiteDimensional_of_forall_exists _ _ (key q)
  · have := z₁ q (le_trans (le_max_left _ _) hq)
    have := z₃ q (le_trans (le_max_right _ _) hq)
    exact subsingleton_of_forall_exists _ _ (key q)

/-- In a short exact sequence the last term has finite `Ext` if the other two have. -/
theorem HasFiniteExt.of_shortExact_right (hS : S.ShortExact) (h₁ : HasFiniteExt k S.X₁)
    (h₂ : HasFiniteExt k S.X₂) : HasFiniteExt k S.X₃ := by
  intro V hV
  obtain ⟨f₁, N₁, z₁⟩ := h₁ V hV
  obtain ⟨f₂, N₂, z₂⟩ := h₂ V hV
  have key : ∀ q, ∀ x : Ext S.X₃ V (1 + q),
      (Ext.mk₀ S.g).precompOfLinear k V (zero_add (1 + q)) x = 0 →
        ∃ y, hS.extClass.precompOfLinear k V (rfl : 1 + q = 1 + q) y = x := fun q x hx =>
    Ext.contravariant_sequence_exact₃ hS V x hx rfl
  refine ⟨fun q => ?_, max N₁ N₂ + 1, fun q hq => ?_⟩
  · rcases q with _ | q
    · have := f₂ 0
      have := hS.epi_g
      exact Module.Finite.of_injective ((Ext.mk₀ S.g).precompOfLinear k V (zero_add 0))
        (Ext.precomp_mk₀_injective_of_epi V S.g)
    · rw [add_comm q 1]
      have := f₁ q
      have := f₂ (1 + q)
      exact finiteDimensional_of_forall_exists _ _ (key q)
  · obtain ⟨q, rfl⟩ : ∃ r, q = 1 + r := ⟨q - 1, by omega⟩
    have := z₁ q (by omega)
    have := z₂ (1 + q) (by omega)
    exact subsingleton_of_forall_exists _ _ (key q)

/-- Isomorphic modules have finite `Ext` together. -/
theorem HasFiniteExt.of_iso {X Y : ModuleCat.{u} A} (e : X ≅ Y) (h : HasFiniteExt k X) :
    HasFiniteExt k Y := by
  intro V hV
  obtain ⟨f, N, z⟩ := h V hV
  have inj : ∀ q, Function.Injective ((Ext.mk₀ e.hom).precompOfLinear k V (zero_add q)) := by
    intro q x y hxy
    have := congrArg (fun t => (Ext.mk₀ e.inv).comp t (zero_add q)) hxy
    simpa [Ext.precompOfLinear, Ext.mk₀_comp_mk₀_assoc] using this
  refine ⟨fun q => ?_, N, fun q hq => ?_⟩
  · have := f q
    exact Module.Finite.of_injective _ (inj q)
  · have := z q hq
    exact (inj q).subsingleton

/-- The free module of rank one has finite `Ext`. -/
theorem hasFiniteExt_self : HasFiniteExt k (ModuleCat.of A A) := by
  intro V hV
  have hz : ∀ q, 1 ≤ q → Subsingleton (Ext (ModuleCat.of A A) V q) := by
    rintro (_ | q) hq
    · omega
    · exact Ext.subsingleton_of_projective _ _ q
  refine ⟨fun q => ?_, 1, hz⟩
  rcases q with _ | q
  · have : FiniteDimensional k V := hV
    let ev : (ModuleCat.of A A ⟶ V) →ₗ[k] V :=
      { toFun := fun f => f.hom 1
        map_add' := fun f g => rfl
        map_smul' := fun r f => rfl }
    refine Module.Finite.of_injective
      (ev.comp (Ext.linearEquiv₀ (R := k)).toLinearMap) fun x y hxy => ?_
    refine (Ext.linearEquiv₀ (R := k)).injective (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    have := congrArg (fun v => a • v) hxy
    simpa [ev, ← map_smul] using this
  · have := hz (q + 1) (by omega)
    infer_instance

/-- A trivial module has finite `Ext`. -/
theorem hasFiniteExt_of_subsingleton (X : ModuleCat.{u} A) [Subsingleton X] :
    HasFiniteExt k X := by
  intro V hV
  have hsub : ∀ q, Subsingleton (Ext X V q) := fun q => by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    rw [← Ext.mk₀_id_comp x, (ModuleCat.isZero_of_subsingleton X).eq_of_src (𝟙 X) 0, Ext.mk₀_zero,
      Ext.zero_comp]
  exact ⟨fun q => have := hsub q; inferInstance, 0, fun q _ => hsub q⟩

/-- A finite product of modules with finite `Ext` has finite `Ext`. -/
theorem hasFiniteExt_pi {ι : Type u} [Finite ι] (M : ι → ModuleCat.{u} A)
    (h : ∀ i, HasFiniteExt k (M i)) : HasFiniteExt k (ModuleCat.of A (∀ i, M i)) := by
  revert M
  refine Finite.induction_empty_option (P := fun ι : Type u => ∀ M : ι → ModuleCat.{u} A,
    (∀ i, HasFiniteExt k (M i)) → HasFiniteExt k (ModuleCat.of A (∀ i, M i))) ?_ ?_ ?_ ι
  · intro α β e hα M hM
    exact (hα (fun a => M (e a)) fun a => hM (e a)).of_iso
      (LinearEquiv.piCongrLeft A (fun b => (M b : Type u)) e).toModuleIso
  · intro M _
    have : IsEmpty PEmpty.{u + 1} := inferInstance
    exact hasFiniteExt_of_subsingleton _
  · intro α _ hα M hM
    let i : ModuleCat.of A (∀ a, M (some a)) ⟶ ModuleCat.of A (∀ o, M o) :=
      ModuleCat.ofHom
        { toFun := fun f o => match o with | none => 0 | some a => f a
          map_add' := fun f g => funext fun o => by cases o <;> simp
          map_smul' := fun r f => funext fun o => by cases o <;> simp }
    let p : ModuleCat.of A (∀ o, M o) ⟶ M none := ModuleCat.ofHom (LinearMap.proj none)
    have w : i ≫ p = 0 := by
      ext f
      rfl
    have hS : (ShortComplex.mk i p w).ShortExact := by
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun g =>
            ⟨fun hg => ?_, ?_⟩
        · exact ⟨fun a => g (some a), funext fun o => by
            cases o
            · exact hg.symm
            · rfl⟩
        · rintro ⟨f, rfl⟩
          rfl
      · exact (ModuleCat.mono_iff_injective _).2 fun f g hfg => funext fun a => congrFun hfg
            (some a)
      · exact (ModuleCat.epi_iff_surjective _).2 fun m => ⟨fun o => match o with
          | none => m
          | some a => 0, rfl⟩
    exact HasFiniteExt.of_shortExact_middle hS (hα _ fun a => hM (some a)) (hM none)

end ModuleCat

end
