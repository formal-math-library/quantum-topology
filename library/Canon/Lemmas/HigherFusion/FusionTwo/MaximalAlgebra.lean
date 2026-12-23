/-
A connected étale algebra of largest dimension in a braided fusion category.
-/
import Canon.Lemmas.TensorCat.CondensableHom
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim

/-!
# A largest connected étale algebra

A connected étale algebra of a braided fusion category has at most the Frobenius–Perron dimension
of the category, so only finitely many multiplicity vectors occur and one algebra has the largest
dimension.

* `HigherFusion.FPdim_le_FPdimCat_of_isCondensable`: the bound.
* `HigherFusion.exists_isCondensable_maximal`: a largest algebra.
* `HigherFusion.isIso_of_isMonHom_of_maximal`: morphisms out of it are isomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace HigherFusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A connected étale algebra has at most the dimension of the category. -/
theorem FPdim_le_FPdimCat_of_isCondensable {A : C} [MonObj A] (hA : IsCondensable k A) :
    FPdim A ≤ FPdimCat k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsCommMonObj A := hA.1
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  rw [← ProjMod.FPdimCat_mul_FPdim k (A := A)]
  exact le_mul_of_one_le_left (FrobeniusPerron.FPdim_nonneg A)
    (one_le_FPdimCat_of_isFusion k (ProjMod A))

/-- **Some connected étale algebra has the largest dimension.** -/
theorem exists_isCondensable_maximal :
    ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧
      ∀ (B : C) [MonObj B], IsCondensable k B → FPdim B ≤ FPdim A := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let S : Set ℝ := {r | ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧ FPdim A = r}
  have hS : S.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (FPdimCat k C)
    let val : (SimpleClass C → Fin (N + 1)) → ℝ := fun m =>
      ∑ x : SimpleClass C, ((m x : ℕ) : ℝ) * FPdim x.out
    refine (Set.finite_range val).subset ?_
    rintro _ ⟨A, _, hA, rfl⟩
    have h₁ : ∀ x : SimpleClass C, 1 ≤ FPdim x.out := fun x =>
      FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _)
    have he := FrobeniusPerron.FPdim_eq_sum_finrank_mul k A
    have hb : ∀ x : SimpleClass C, Module.finrank k (x.out ⟶ A) < N + 1 := fun x => by
      have h₂ : (Module.finrank k (x.out ⟶ A) : ℝ) * FPdim x.out ≤ FPdim A := by
        rw [he]
        exact Finset.single_le_sum
          (f := fun y : SimpleClass C => (Module.finrank k (y.out ⟶ A) : ℝ) * FPdim y.out)
          (fun y _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (h₁ y)))
          (Finset.mem_univ x)
      have h₃ : (Module.finrank k (x.out ⟶ A) : ℝ) ≤ N :=
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (h₁ x)).trans
          (h₂.trans ((FPdim_le_FPdimCat_of_isCondensable k hA).trans hN))
      exact Nat.lt_succ_of_le (by exact_mod_cast h₃)
    exact ⟨fun x => ⟨_, hb x⟩, he.symm⟩
  have hne : S.Nonempty := by
    refine ⟨_, 𝟙_ C, inferInstance, ⟨inferInstance, ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩,
      (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
        IsFusion.unit_end).finrank_eq.symm.trans (Module.finrank_self k)⟩, rfl⟩
    · simp
    · simp
      monoidal_coherence
    · simp
      monoidal_coherence
  obtain ⟨A, _, hA, hr⟩ := hne.csSup_mem hS
  exact ⟨A, inferInstance, hA, fun B _ hB =>
    hr ▸ le_csSup hS.bddAbove ⟨B, inferInstance, hB, rfl⟩⟩

omit [IsAlgClosed k] in
/-- A morphism of connected étale algebras out of one of largest dimension is an isomorphism. -/
theorem isIso_of_isMonHom_of_maximal {A B : C} [MonObj A] [MonObj B] (hA : IsCondensable k A)
    (hB : IsCondensable k B) (h : FPdim B ≤ FPdim A) (f : A ⟶ B) [IsMonHom f] : IsIso f := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine hA.isIso_of_isMonHom_of_FPdim_eq hB f (le_antisymm ?_ h)
  have : Mono f := hA.mono_of_isMonHom f fun h0 => by
    have hid : 𝟙 B = 0 := by
      rw [← Iso.inv_hom_id (ρ_ B), ← MonObj.mul_one B, h0, MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp, Limits.comp_zero]
    have : Subsingleton (𝟙_ C ⟶ B) := ⟨fun g g' => by
      rw [← Category.comp_id g, ← Category.comp_id g', hid, Limits.comp_zero, Limits.comp_zero]⟩
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hB.2.2)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hT : (ShortComplex.mk f (Limits.cokernel.π f) (Limits.cokernel.condition f)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel _))
      inferInstance inferInstance
  have h1 := FrobeniusPerron.FPdim_shortExact k hT
  change FPdim B = FPdim A + FPdim (Limits.cokernel f) at h1
  have h2 := FrobeniusPerron.FPdim_nonneg (Limits.cokernel f)
  linarith

end HigherFusion
