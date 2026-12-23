/-
Cancellation of finitely generated abelian groups.
-/
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.GridConcordance.Algebra.Cancellation
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Cancellation of finitely generated abelian groups

If `A × C` and `B × C` are isomorphic for finitely generated abelian groups `A`, `B`, `C`, then so
are `A` and `B` (`FurtherTheorems.ReducedOdd.nonempty_addEquiv_of_prod`).  The ranks agree, and the
torsion subgroups are determined by the numbers of maps from finite groups.
-/

namespace FurtherTheorems.ReducedOdd

open GridConcordance

/-- A finite abelian group as a levelled module in degree zero. -/
def levelledOfFinite (A : Type) [AddCommGroup A] [Finite A] : FiniteLevelled ℤ where
  carrier := A
  grade m := if m = 0 then ⊤ else ⊥
  level _ := ⊤
  d := 0
  iSup_grade := eq_top_iff.2 (le_iSup_of_le 0 (by simp))
  exists_bound := ⟨0, fun m hm => if_neg fun h => by simp [h] at hm⟩

/-- The maps from a levelled module to an abelian group in degree zero. -/
def DegreeZeroHom (Z : FiniteLevelled ℤ) (A : Type) [AddCommGroup A] : Type :=
  {f : Z.carrier →+ A // (∀ z, f (Z.d z) = 0) ∧ ∀ m ≠ 0, ∀ z ∈ Z.grade m, f z = 0}

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- For a finite group they are the maps of levelled modules. -/
theorem card_hom_levelledOfFinite [Finite A] (Z : FiniteLevelled ℤ) :
    Nat.card (FiniteLevelled.Hom Z (levelledOfFinite A)) = Nat.card (DegreeZeroHom Z A) := by
  obtain ⟨M, grade, level, d, h₁, h₂⟩ := Z
  rename_i i₁ i₂ i₃
  obtain rfl : i₂ = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1.toAddMonoidHom, fun z => LinearMap.congr_fun f.2.1 z,
        fun m hm z hz => ?_⟩
      invFun := fun f => ⟨f.1.toIntLinearMap, LinearMap.ext f.2.1, fun m => ?_, fun m => le_top⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  · have := f.2.2.1 m ⟨z, hz, rfl⟩
    rwa [show (levelledOfFinite A).grade m = ⊥ from if_neg hm, Submodule.mem_bot] at this
  · rintro _ ⟨z, hz, rfl⟩
    by_cases hm : m = 0
    · rw [show (levelledOfFinite A).grade m = ⊤ from if_pos hm]
      trivial
    · exact (f.2.2 m hm z hz).symm ▸ Submodule.zero_mem _

/-- The maps to a product are the pairs of maps. -/
theorem card_degreeZeroHom_prod (Z : FiniteLevelled ℤ) :
    Nat.card (DegreeZeroHom Z (A × C)) =
      Nat.card (DegreeZeroHom Z A) * Nat.card (DegreeZeroHom Z C) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun f => (⟨(AddMonoidHom.fst A C).comp f.1, fun z => congrArg Prod.fst (f.2.1 z),
          fun m hm z hz => congrArg Prod.fst (f.2.2 m hm z hz)⟩,
        ⟨(AddMonoidHom.snd A C).comp f.1, fun z => congrArg Prod.snd (f.2.1 z),
          fun m hm z hz => congrArg Prod.snd (f.2.2 m hm z hz)⟩)
      invFun := fun g => ⟨g.1.1.prod g.2.1, fun z => Prod.ext (g.1.2.1 z) (g.2.2.1 z),
        fun m hm z hz => Prod.ext (g.1.2.2 m hm z hz) (g.2.2.2 m hm z hz)⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl }

/-- Isomorphic groups have equally many maps. -/
theorem card_degreeZeroHom_congr (e : A ≃+ B) (Z : FiniteLevelled ℤ) :
    Nat.card (DegreeZeroHom Z A) = Nat.card (DegreeZeroHom Z B) :=
  Nat.card_congr
    { toFun := fun f => ⟨e.toAddMonoidHom.comp f.1,
        fun z => (congrArg e (f.2.1 z)).trans (map_zero e),
        fun m hm z hz => (congrArg e (f.2.2 m hm z hz)).trans (map_zero e)⟩
      invFun := fun f => ⟨e.symm.toAddMonoidHom.comp f.1,
        fun z => (congrArg e.symm (f.2.1 z)).trans (map_zero e.symm),
        fun m hm z hz => (congrArg e.symm (f.2.2 m hm z hz)).trans (map_zero e.symm)⟩
      left_inv := fun _ => Subtype.ext (AddMonoidHom.ext fun _ => e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (AddMonoidHom.ext fun _ => e.apply_symm_apply _) }

/-- A finite group has only the zero map to a free abelian group. -/
theorem card_degreeZeroHom_free (Z : FiniteLevelled ℤ) (n : ℕ) :
    Nat.card (DegreeZeroHom Z (Fin n →₀ ℤ)) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨0, fun _ => rfl, fun _ _ _ _ => rfl⟩, fun f => ?_⟩
  refine Subtype.ext (AddMonoidHom.ext fun z => ?_)
  have h := map_nsmul f.1 (Nat.card Z.carrier) z
  rw [card_nsmul_eq_zero', map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left Nat.card_pos.ne'

/-- A finitely generated abelian group is the sum of a free and a finite one. -/
theorem exists_free_prod_finite (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ (n : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Finite T), Nonempty (A ≃+ (Fin n →₀ ℤ) × T) := by
  have : AddGroup.FG A := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact ⟨n, _, _, Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm, ⟨f⟩⟩

/-- The rank of the sum of a free and a finite group. -/
theorem finrank_free_prod_finite (n : ℕ) (T : Type) [AddCommGroup T] [Finite T] :
    Module.finrank ℤ ((Fin n →₀ ℤ) × T) = n := by
  have hT : Module.finrank ℤ T = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.2 fun {x} =>
      ⟨⟨Nat.card T, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.card_pos.ne')⟩, by
        show ((Nat.card T : ℕ) : ℤ) • x = 0
        rw [natCast_zsmul, card_nsmul_eq_zero']⟩
  rw [Module.finrank_prod_of_finite, hT, add_zero, Module.finrank_finsupp_self, Fintype.card_fin]

/-- **Cancellation of finitely generated abelian groups.** -/
theorem nonempty_addEquiv_of_prod [Module.Finite ℤ A] [Module.Finite ℤ B] [Module.Finite ℤ C]
    (e : A × C ≃+ B × C) : Nonempty (A ≃+ B) := by
  obtain ⟨a, S, _, _, ⟨eA⟩⟩ := exists_free_prod_finite A
  obtain ⟨b, T, _, _, ⟨eB⟩⟩ := exists_free_prod_finite B
  obtain ⟨c, U, _, _, ⟨eC⟩⟩ := exists_free_prod_finite C
  have hrank : a = b := by
    have h := e.toIntLinearEquiv.finrank_eq
    rw [Module.finrank_prod_of_finite, Module.finrank_prod_of_finite] at h
    rw [← finrank_free_prod_finite a S, ← finrank_free_prod_finite b T,
      ← eA.toIntLinearEquiv.finrank_eq, ← eB.toIntLinearEquiv.finrank_eq]
    exact Nat.add_right_cancel h
  have hST : ∀ Z : FiniteLevelled ℤ, Nat.card (FiniteLevelled.Hom Z (levelledOfFinite S)) =
      Nat.card (FiniteLevelled.Hom Z (levelledOfFinite T)) := by
    intro Z
    have h := card_degreeZeroHom_congr e Z
    rw [card_degreeZeroHom_prod, card_degreeZeroHom_prod, card_degreeZeroHom_congr eA,
      card_degreeZeroHom_congr eB, card_degreeZeroHom_congr eC, card_degreeZeroHom_prod,
      card_degreeZeroHom_prod, card_degreeZeroHom_prod, card_degreeZeroHom_free,
      card_degreeZeroHom_free, card_degreeZeroHom_free, one_mul, one_mul, one_mul,
      ← card_hom_levelledOfFinite, ← card_hom_levelledOfFinite, ← card_hom_levelledOfFinite] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩) h
  obtain ⟨f, g, hgf, hfg⟩ := FiniteLevelled.isIso_of_card_hom_eq hST
  have eST : S ≃+ T :=
    { toFun := f.1
      invFun := g.1
      left_inv := LinearMap.congr_fun hgf
      right_inv := LinearMap.congr_fun hfg
      map_add' := map_add f.1 }
  subst hrank
  exact ⟨eA.trans (((AddEquiv.refl _).prodCongr eST).trans eB.symm)⟩

end FurtherTheorems.ReducedOdd
