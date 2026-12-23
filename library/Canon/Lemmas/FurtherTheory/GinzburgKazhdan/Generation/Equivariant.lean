/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Canon.Lemmas.Lie.ReductiveDecomposition

/-!
# Semi-invariant vectors and maps from an irreducible module

A primitive vector of a finite-dimensional module is the image of the highest weight vector under a
map from the irreducible module of its weight.  For multilinear maps on the Lie algebra this turns a
map that is equivariant for the Borel subalgebra up to a character into an equivariant family of
linear maps on the irreducible module.

## Main results

* `exists_hom_of_primitive`: the map from the irreducible module.
* `exists_equivariant_of_semiinvariant`: the case of multilinear maps.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling UniversalEnvelopingAlgebra

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {κ : Dual K H}

section Irreducible

variable {M S : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup S] [Module K S] [LieRingModule L S] [LieModule K L S]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [LieModule K L M] in
/-- An irreducible representation is a simple module over the enveloping algebra. -/
theorem isSimpleModule_of_isIrreducible [IsIrreducible K L M]
    [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    (h : ∀ (x : L) (m : M), ι K x • m = ⁅x, m⁆) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) M := by
  have := LieModule.nontrivial_of_isIrreducible K L M
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  let N' : LieSubmodule K L M :=
    { N.restrictScalars K with lie_mem := fun {x m} hm => h x m ▸ N.smul_mem _ hm }
  refine (IsSimpleOrder.eq_bot_or_eq_top N').imp (fun hN => ?_) fun hN => ?_
  · exact SetLike.ext fun w => SetLike.ext_iff.1 hN w
  · exact SetLike.ext fun w => SetLike.ext_iff.1 hN w

/-- Two irreducible modules with primitive vectors of the same weight are isomorphic. -/
theorem exists_hom_of_isIrreducible [IsIrreducible K L M] [IsIrreducible K L S] {v : M} {s : S}
    (hv0 : v ≠ 0) (hv : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hvκ : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) (hs0 : s ≠ 0)
    (hs : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, s⁆ = 0)
    (hsκ : ∀ h : H, ⁅(h : L), s⁆ = κ h • s) : ∃ F : M →ₗ⁅K,L⁆ S, F v = s := by
  let _ : Module (UniversalEnvelopingAlgebra K L) M :=
    Module.compHom M (lift K (toEnd K L M)).toRingHom
  let _ : Module (UniversalEnvelopingAlgebra K L) S :=
    Module.compHom S (lift K (toEnd K L S)).toRingHom
  have : IsScalarTower K (UniversalEnvelopingAlgebra K L) M :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (lift K (toEnd K L M)) c u) w⟩
  have : IsScalarTower K (UniversalEnvelopingAlgebra K L) S :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (lift K (toEnd K L S)) c u) w⟩
  have hM (x : L) (m : M) : ι K x • m = ⁅x, m⁆ := LinearMap.congr_fun (lift_ι_apply K _ x) m
  have hS (x : L) (m : S) : ι K x • m = ⁅x, m⁆ := LinearMap.congr_fun (lift_ι_apply K _ x) m
  have := isSimpleModule_of_isIrreducible hM
  have := isSimpleModule_of_isIrreducible hS
  have hs' : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • s = 0 :=
    fun α hα x hx => (hS x s).trans (hs α hα x hx)
  have hsκ' (h : H) : ι K (h : L) • s = κ h • s := (hS _ s).trans (hsκ h)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_highest H b hv0
    (fun α hα x hx => (hM x v).trans (hv α hα x hx)) fun h => (hM _ v).trans (hvκ h)
  obtain ⟨e'⟩ := nonempty_linearEquiv_of_highest H b hs0 hs' hsκ'
  let e'' := e.symm.trans e'
  have h1 := finrank_weightSpace_highest hs' hsκ'
    (IsSimpleModule.toSpanSingleton_surjective _ hs0) hs0
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨e'' v, formalCharacter.mem_weightSpace_iff.2 fun h => by
      rw [← map_smul, hM, hvκ, ← algebraMap_smul (UniversalEnvelopingAlgebra K L), map_smul,
        algebraMap_smul]⟩ : formalCharacter.weightSpace H S κ)
    fun h0 => hv0 (e''.map_eq_zero_iff.1 (congrArg Subtype.val h0))).1 h1
    ⟨s, formalCharacter.mem_weightSpace_iff.2 hsκ'⟩
  exact ⟨{ c • (e''.restrictScalars K).toLinearMap with
    map_lie' := fun {x m} => by
      change c • e'' ⁅x, m⁆ = ⁅x, c • e'' m⁆
      rw [lie_smul, ← hM, map_smul, hS] }, congrArg Subtype.val hc⟩

/-- A primitive vector of a finite-dimensional module is the image of the highest weight vector of
the irreducible module of its weight. -/
theorem exists_hom_of_primitive [IsIrreducible K L M] {v : M} (hv0 : v ≠ 0)
    (hv : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hvκ : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) [FiniteDimensional K S] {s : S}
    (hs : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, s⁆ = 0)
    (hsκ : ∀ h : H, ⁅(h : L), s⁆ = κ h • s) : ∃ F : M →ₗ⁅K,L⁆ S, F v = s := by
  suffices h : ∀ N : LieSubmodule K L S, ∀ s ∈ N,
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, s⁆ = 0) →
      (∀ h : H, ⁅(h : L), s⁆ = κ h • s) → ∃ F : M →ₗ⁅K,L⁆ S, F v = s from
    h ⊤ s (LieSubmodule.mem_top s) hs hsκ
  have := LieSubmodule.wellFoundedLT_of_isArtinian K L S
  intro N
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    intro s hsN hs hsκ
    by_cases hs0 : s = 0
    · exact ⟨0, hs0.symm⟩
    have hN : Nontrivial N := ⟨⟨⟨s, hsN⟩, 0, fun h => hs0 (congrArg Subtype.val h)⟩⟩
    by_cases hirr : ∀ A : LieSubmodule K L S, A ≤ N → A ≠ ⊥ → A = N
    · have : IsIrreducible K L N := IsIrreducible.mk fun A hA => by
        have h1 := hirr (A.map N.incl) (by
          rw [LieSubmodule.map_le_iff_le_comap]
          exact fun a _ => a.2) fun h => hA (eq_bot_iff.2 fun a ha => by
            have h2 := h ▸ LieSubmodule.mem_map_of_mem (f := N.incl) ha
            exact Subtype.ext ((LieSubmodule.mem_bot _).1 h2))
        refine eq_top_iff.2 fun n _ => ?_
        obtain ⟨a, ha, han⟩ := (LieSubmodule.mem_map _).1 (h1.ge n.2)
        exact Subtype.ext han ▸ ha
      obtain ⟨F, hF⟩ := exists_hom_of_isIrreducible (S := N) (s := ⟨s, hsN⟩) hv0 hv hvκ
        (fun h => hs0 (congrArg Subtype.val h)) (fun α hα x hx => Subtype.ext (hs α hα x hx))
        fun h => Subtype.ext (hsκ h)
      exact ⟨N.incl.comp F, congrArg Subtype.val hF⟩
    · push Not at hirr
      obtain ⟨A, hAN, hA0, hA⟩ := hirr
      obtain ⟨A', hA'⟩ := exists_isCompl_lieSubmodule K L A
      obtain ⟨a, ha, a', ha', rfl⟩ := (LieSubmodule.mem_sup _ _ _).1
        (hA'.sup_eq_top ▸ LieSubmodule.mem_top s)
      have hdis {y y' : S} (hy : y ∈ A) (hy' : y' ∈ A') (h : y + y' = 0) : y = 0 ∧ y' = 0 := by
        have h1 : y = 0 := (LieSubmodule.mem_bot _).1 (hA'.inf_eq_bot ▸
          (LieSubmodule.mem_inf _ _ _).2 ⟨hy, eq_neg_of_add_eq_zero_left h ▸ neg_mem hy'⟩)
        exact ⟨h1, by rwa [h1, zero_add] at h⟩
      have h1 (α : H.root) (hα : b.IsPos α) (x : L) (hx : x ∈ rootSpace H (α.1 : H → K)) :=
        hdis (A.lie_mem ha) (A'.lie_mem ha') ((lie_add x a a').symm.trans (hs α hα x hx))
      have h2 (h : H) := hdis (sub_mem (A.lie_mem (x := (h : L)) ha) (A.smul_mem (κ h) ha))
        (sub_mem (A'.lie_mem (x := (h : L)) ha') (A'.smul_mem (κ h) ha')) (by
          rw [sub_add_sub_comm, ← lie_add, ← smul_add, hsκ, sub_self])
      obtain ⟨F, hF⟩ := ih A (lt_of_le_of_ne hAN hA) a ha (fun α hα x hx => (h1 α hα x hx).1)
        fun h => sub_eq_zero.1 (h2 h).1
      obtain ⟨F', hF'⟩ := ih (N ⊓ A') (lt_of_le_of_ne inf_le_left fun h => hA0 (eq_bot_iff.2 (by
          rw [← hA'.inf_eq_bot]
          exact le_inf le_rfl (hAN.trans (inf_eq_left.1 h))))) a'
        ((LieSubmodule.mem_inf _ _ _).2 ⟨by simpa using sub_mem hsN (hAN ha), ha'⟩)
        (fun α hα x hx => (h1 α hα x hx).2) fun h => sub_eq_zero.1 (h2 h).2
      exact ⟨F + F', by rw [LieModuleHom.add_apply, hF, hF']⟩

end Irreducible

section Graded

variable {θ : H} {S : Set ℤ}

/-- The graded parts contain the root spaces of their degrees. -/
theorem mem_gradedPart_of_mem_rootSpace {α : H.root} {n : ℤ} (hα : (rootSystem H).root α θ = n)
    (hn : n ∈ S) {x : L} (hx : x ∈ rootSpace H (α.1 : H → K)) :
    x ∈ gradedPart (K := K) (θ : L) S := by
  refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ?_)
  rw [End.mem_eigenspace_iff, ← hα]
  exact lie_eq_smul_of_mem_rootSpace hx θ

omit [CharZero K] [IsTriangularizable K H L] in
/-- The Cartan subalgebra has degree zero. -/
theorem coe_mem_gradedPart (hS : 0 ∈ S) (h : H) : (h : L) ∈ gradedPart (K := K) (θ : L) S := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem hS ?_)
  rw [End.mem_eigenspace_iff, Int.cast_zero, zero_smul]
  exact congrArg Subtype.val (trivial_lie_zero H H θ h)

end Graded

section Multilinear

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {κ : Dual K H}
  {V : Type u} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [FiniteDimensional K V]

/-- From a semi-invariant multilinear map to an equivariant one on the irreducible module. -/
theorem exists_equivariant_of_semiinvariant {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [IsIrreducible K L M] {v : M}
    (hv0 : v ≠ 0) (hv : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hκ : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) {n : ℕ} (Φ : MultilinearMap K (fun _ : Fin n => L) V)
    (hΦ : ∀ z ∈ parabolic (K := K) (principalElement b : L), ∀ y : Fin n → L,
      ⁅z, Φ y⁆ = ∑ i, Φ (Function.update y i ⁅z, y i⁆) + cartanForm κ z • Φ y) :
    ∃ Ψ : MultilinearMap K (fun _ : Fin n => L) (M →ₗ[K] V),
      (∀ (z : L) y u, ⁅z, Ψ y u⁆ = ∑ i, Ψ (Function.update y i ⁅z, y i⁆) u + Ψ y ⁅z, u⁆) ∧
      ∀ y, Ψ y v = Φ y := by
  induction n generalizing V with
  | zero =>
    obtain ⟨F, hF⟩ := exists_hom_of_primitive (s := Φ 0) hv0 hv hκ (fun α hα x hx => by
        rw [hΦ x (mem_gradedPart_of_mem_rootSpace (root_principalElement b α)
          (b.isPos_iff'.1 hα) hx), cartanForm_of_mem_rootSpace κ hx, zero_smul, add_zero]
        simp) fun h => by
        rw [hΦ h (coe_mem_gradedPart le_rfl h), cartanForm_coe]
        simp
    exact ⟨MultilinearMap.constOfIsEmpty K _ (F : M →ₗ[K] V), fun z y u => by simp, fun y => by
      simp [hF, Subsingleton.elim y 0]⟩
  | succ n ih =>
    obtain ⟨Ψ, hΨ, hΨv⟩ := ih (V := L →ₗ[K] V) Φ.curryRight fun z hz y => by
      refine LinearMap.ext fun y₀ => ?_
      have h := hΦ z hz (Fin.snoc y y₀)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.update_snoc_last, ← Fin.snoc_update] at h
      simp only [LieHom.lie_apply, MultilinearMap.curryRight_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, h]
      abel
    let Ψ' : MultilinearMap K (fun _ : Fin (n + 1) => L) (M →ₗ[K] V) :=
      (LinearMap.lflip.toLinearMap.compMultilinearMap Ψ).uncurryRight
    have hΨ' (y : Fin (n + 1) → L) (u : M) : Ψ' y u = Ψ (Fin.init y) u (y (Fin.last n)) := rfl
    refine ⟨Ψ', fun z y u => ?_, fun y => ?_⟩
    · have h := LinearMap.congr_fun (hΨ z (Fin.init y) u) (y (Fin.last n))
      rw [LieHom.lie_apply, sub_eq_iff_eq_add, LinearMap.add_apply, LinearMap.sum_apply] at h
      simp only [Fin.sum_univ_castSucc, hΨ', Fin.init_update_castSucc, Fin.init_update_last,
        Function.update_self, Function.update_of_ne (Fin.castSucc_lt_last _).ne', h]
      rw [add_right_comm]
      rfl
    · have h := LinearMap.congr_fun (hΨv (Fin.init y)) (y (Fin.last n))
      rwa [MultilinearMap.curryRight_apply, Fin.snoc_init_self] at h

end Multilinear

end FurtherTheory.GinzburgKazhdan.Generation
