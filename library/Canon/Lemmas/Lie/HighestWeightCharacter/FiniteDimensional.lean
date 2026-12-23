/-
Simple highest weight modules of dominant integral highest weight are finite dimensional.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Integrable
import Mathlib.Data.Set.Finite.List

/-!
# Finite-dimensionality of simple highest weight modules

A simple module with a vector of dominant integral highest weight has finitely many weights, as
their values at the coroots are values of the finitely many dominant ones, and it is finite
dimensional.

## Main statements

* `LieAlgebra.IsKilling.reflection_apply_coroot`: reflections permute the values at coroots.
* `LieAlgebra.IsKilling.finiteDimensional_of_isSimpleModule`: finite-dimensionality.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The value of a reflected form at a coroot is the value of the form at the reflected coroot. -/
theorem reflection_apply_coroot (γ δ : H.root) (ν : Dual K H) :
    (rootSystem H).reflection γ ν (coroot δ.1) =
      ν (coroot ((rootSystem H).reflectionPerm γ δ).1) := by
  have h := (rootSystem H).coroot_reflectionPerm γ δ
  rw [rootSystem_coroot_apply, rootSystem_coroot_apply] at h
  rw [h, RootPairing.coreflection_apply, map_sub, map_smul, RootPairing.reflection_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact congrArg (ν (coroot δ.1) - ·) (mul_comm _ _)

/-- A linear form is determined by its values at the coroots. -/
theorem injective_apply_coroot :
    Function.Injective fun (ν : Dual K H) (α : H.root) => ν (coroot α.1) := fun _ _ h =>
  LinearMap.ext_on (RootPairing.IsRootSystem.span_coroot_eq_top (P := rootSystem H))
    (Set.forall_mem_range.2 (congrFun h))

variable {b : (rootSystem H).Base} {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] {g : V} {μ : Dual K H}
  [IsSimpleModule (UniversalEnvelopingAlgebra K L) V] (hg : g ≠ 0)
  (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g) (hμ : IsDominantWeight H b μ)

include hg hn hh hμ

/-- A simple module with a vector of dominant integral highest weight has finitely many
weights. -/
theorem finite_weights : {ν : Dual K H | weightSpace H V ν ≠ ⊥}.Finite := by
  classical
  have hgen : ∀ m : V, ∃ r : UniversalEnvelopingAlgebra K L, r • g = m := fun m =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m
  obtain ⟨M, hM⟩ := hμ.exists_nat_sumPosCoroot
  set F₀ : Set (Dual K H) := (fun l : List H.root => μ + (l.map (rootSystem H).root).sum) ''
    {l : List H.root | l.length ≤ M} with hF₀
  have hF : F₀.Finite := (List.finite_length_le _ M).image _
  have key : ∀ (n : ℕ) (ν : Dual K H), weightSpace H V ν ≠ ⊥ →
      ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * n →
      ∃ ν' ∈ F₀, ∀ α : H.root, ∃ β : H.root, ν (coroot α.1) = ν' (coroot β.1) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ν hν hval
      choose z hz using exists_int_of_weightSpace_ne_bot hg hn hh hμ hν
      by_cases hdom : ∀ α : H.root, b.IsPos α → 0 ≤ z α
      · have hν' : IsDominantWeight H b ν := fun α hα =>
          ⟨(z α).toNat, by rw [hz, ← Int.cast_natCast (R := K), Int.toNat_of_nonneg (hdom α hα)]⟩
        obtain ⟨m, hm⟩ := hν'.exists_nat_sumPosCoroot
        obtain ⟨n', l, hl, hνl, hval'⟩ := exists_list_of_weightSpace_ne_bot hn hh hgen hν
        rw [hm, hM] at hval'
        have h1 : ((m + 2 * n' : ℕ) : K) = (M : ℕ) := by push_cast; linear_combination hval'
        have h2 := Nat.cast_injective h1
        exact ⟨ν, ⟨l, show l.length ≤ M by omega, hνl.symm⟩, fun α => ⟨α, rfl⟩⟩
      · push Not at hdom
        obtain ⟨γ, hγ, hneg⟩ := hdom
        have hν' := weightSpace_reflection_ne_bot hg hn hh hμ γ ν hν
        obtain ⟨n', -, -, -, hval'⟩ := exists_list_of_weightSpace_ne_bot hn hh hgen hν'
        have hlt : n' < n := by
          have h1 := hval'
          rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            root_apply_sum_coroot, hval,
            show (rootSystem H).coroot' γ ν = (z γ : K) from hz γ, smul_eq_mul] at h1
          have h2 : ((z γ * b.height γ + n : ℤ) : K) = ((n' : ℤ) : K) := by
            push_cast
            linear_combination -(h1 / 2)
          have h3 := Int.cast_injective h2
          have h4 : 0 < b.height γ := hγ
          nlinarith
        obtain ⟨ν', hmem, hν''⟩ := ih n' hlt _ hν' hval'
        refine ⟨ν', hmem, fun α => ?_⟩
        obtain ⟨β, hβ⟩ := hν'' ((rootSystem H).reflectionPerm γ α)
        rw [reflection_apply_coroot, RootPairing.reflectionPerm_self] at hβ
        exact ⟨β, hβ⟩
  refine Set.Finite.of_finite_image (f := fun (ν : Dual K H) (α : H.root) => ν (coroot α.1))
    (Set.Finite.subset (Set.Finite.pi fun _ : H.root =>
      (hF.prod (Set.finite_univ (α := H.root))).image fun p => p.1 (coroot p.2.1)) ?_)
    injective_apply_coroot.injOn
  rintro _ ⟨ν, hν, rfl⟩ α -
  obtain ⟨n, -, -, -, hval⟩ := exists_list_of_weightSpace_ne_bot hn hh hgen hν
  obtain ⟨ν', hmem, hν'⟩ := key n ν hν hval
  obtain ⟨β, hβ⟩ := hν' α
  exact ⟨(ν', β), ⟨hmem, trivial⟩, hβ.symm⟩

/-- A simple module with a vector of dominant integral highest weight is finite dimensional. -/
theorem finiteDimensional_of_isSimpleModule : FiniteDimensional K V := by
  classical
  have hgen : ∀ m : V, ∃ r : UniversalEnvelopingAlgebra K L, r • g = m := fun m =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m
  choose! depth hdepth using fun (ν : Dual K H) (hν : weightSpace H V ν ≠ ⊥) =>
    (exists_list_of_weightSpace_ne_bot hn hh hgen hν).imp fun _ ⟨_, _, _, h⟩ => h
  set N := (finite_weights hg hn hh hμ).toFinset.sup depth
  -- the span of the images of `g` by at most `j` elements of `g`
  let A : L →ₗ[K] V →ₗ[K] V := (envelopingAction K L V).toLinearMap
  let U : ℕ → Submodule K V := fun j => Nat.rec (K ∙ g) (fun _ W => W ⊔ Submodule.map₂ A ⊤ W) j
  have hU : ∀ j, (U j).FG := by
    intro j
    induction j with
    | zero => exact Submodule.fg_span_singleton g
    | succ j ih => exact ih.sup ((IsNoetherian.noetherian ⊤).map₂ A ih)
  have hmono : Monotone U := monotone_nat_of_le_succ fun j => le_sup_left
  have hlow : ∀ n w, IsLowered H b g n w → w ∈ U n := by
    intro n w hw
    induction hw with
    | zero => exact Submodule.mem_span_singleton_self g
    | @step n w α x hα _ _ ih =>
      have hlt : b.height α ≤ 0 := not_lt.1 hα
      have hne := b.height_ne_zero α
      refine hmono (show n + 1 ≤ n + (-b.height α).toNat by omega) ?_
      exact Submodule.mem_sup_right (Submodule.apply_mem_map₂ A Submodule.mem_top ih)
  have hle : (⊤ : Submodule K V) ≤ U N := by
    rw [← span_isLowered_eq_top H b hn hh hgen, Submodule.span_le]
    rintro w ⟨n, hw⟩
    by_cases hw0 : w = 0
    · rw [hw0]; exact (U N).zero_mem
    obtain ⟨l, -, hmem, hval⟩ := hw.exists_list hh
    have hν : weightSpace H V (μ + (l.map (rootSystem H).root).sum) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨w, hmem, hw0⟩
    have h1 : (depth (μ + (l.map (rootSystem H).root).sum) : K) = n := by
      linear_combination ((hdepth _ hν).symm.trans hval) * (-1 / 2)
    have h2 : n ≤ N := Nat.cast_injective h1 ▸
      Finset.le_sup ((finite_weights hg hn hh hμ).mem_toFinset.2 hν)
    exact hmono h2 (hlow n w hw)
  exact Module.finite_def.2 (top_le_iff.1 hle ▸ hU N)

end LieAlgebra.IsKilling

end
