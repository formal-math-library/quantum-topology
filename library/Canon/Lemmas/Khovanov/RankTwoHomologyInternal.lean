/-
The homology of the rank two complex is the direct sum of its parts of one quantum degree.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.GradedModule.Restriction

/-!
# The degree parts of the homology make it a direct sum

When the chain groups of a complex of modules are internal direct sums of subgroups and the
differential respects these, the homology is the internal direct sum of the classes of the cycles
in each subgroup.

## Main results

* `CochainComplex.isInternal_classes`: the general statement.
* `KhovanovB.RankTwo.isInternal_rankTwoHomologyPart`: the rank two complex of a diagram.
-/

open CategoryTheory

universe u w

namespace GradedModule

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : ℤ → AddSubgroup M}
  {Q : ℤ → AddSubgroup N} (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q)

/-- A homomorphism that respects two decompositions commutes with taking components. -/
theorem map_component (f : M →+ N) (hf : ∀ k, ∀ m ∈ P k, f m ∈ Q k) (q : ℤ) (m : M) :
    f (component hP q m) = component hQ q (f m) := by
  induction m using induction_of_isInternal hP with
  | zero => simp
  | homogeneous k m hm =>
    by_cases h : k = q
    · subst h
      rw [component_of_mem hP hm, component_of_mem hQ (hf k m hm)]
    · rw [component_of_mem_ne hP hm h, component_of_mem_ne hQ (hf k m hm) h, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end GradedModule

namespace CochainComplex

open GradedModule

variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The homology of a complex whose chain groups decompose compatibly with the differential is
the internal direct sum of the classes of the cycles in each summand. -/
theorem isInternal_classes (P : ∀ n : ℤ, ℤ → AddSubgroup (K.X n))
    (hP : ∀ n, DirectSum.IsInternal (P n))
    (hd : ∀ n k, ∀ m ∈ P n k, (K.d n (n + 1)).hom m ∈ P (n + 1) k) (i : ℤ) :
    DirectSum.IsInternal fun q : ℤ => ((P i q).comap (K.iCycles i).hom.toAddMonoidHom).map
      (K.homologyπ i).hom.toAddMonoidHom := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have hinj : Function.Injective (K.iCycles (p + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcyc : ∀ z, (K.d (p + 1) (p + 1 + 1)).hom z = 0 →
      ∃ c : K.cycles (p + 1), (K.iCycles (p + 1)).hom c = z := fun z hz =>
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (K.iCycles (p + 1)) (K.d (p + 1) (p + 1 + 1)) (K.iCycles_d _ _))
      (K.cyclesIsKernel (p + 1) (p + 1 + 1) (by simp))) z hz
  have hdd : ∀ c : K.cycles (p + 1),
      (K.d (p + 1) (p + 1 + 1)).hom ((K.iCycles (p + 1)).hom c) = 0 := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d (p + 1) (p + 1 + 1))) c
  rw [GradedModule.isInternal_addSubgroup_iff]
  constructor
  · intro q
    rw [disjoint_iff_inf_le]
    rintro _ ⟨⟨c, hc, rfl⟩, hsup⟩
    simp only [← AddSubgroup.map_iSup] at hsup
    obtain ⟨c', hc', heq⟩ := hsup
    have hc'' : component (hP (p + 1)) q ((K.iCycles (p + 1)).hom c') = 0 := by
      refine (show (⨆ k, ⨆ (_ : k ≠ q),
          (P (p + 1) k).comap (K.iCycles (p + 1)).hom.toAddMonoidHom) ≤
        (component (hP (p + 1)) q).ker.comap (K.iCycles (p + 1)).hom.toAddMonoidHom from
          iSup₂_le fun k hk m hm => ?_) hc'
      exact component_of_mem_ne (hP (p + 1)) hm hk
    have hex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (K.toCycles p (p + 1))
      (K.homologyπ (p + 1)) (K.toCycles_comp_homologyπ p (p + 1)))
      (K.homologyIsCokernel p (p + 1) (by simp))
    obtain ⟨y, hy : (K.toCycles p (p + 1)).hom y = c - c'⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 hex (c - c') (by
        show (K.homologyπ (p + 1)).hom (c - c') = 0
        rw [map_sub, sub_eq_zero]
        exact heq.symm)
    have hi : ∀ z, (K.iCycles (p + 1)).hom ((K.toCycles p (p + 1)).hom z) =
        (K.d p (p + 1)).hom z := fun z =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i p (p + 1))) z
    have h1 : (K.iCycles (p + 1)).hom c =
        (K.d p (p + 1)).hom (component (hP p) q y) := by
      have h2 := map_component (hP p) (hP (p + 1)) (K.d p (p + 1)).hom.toAddMonoidHom (hd p) q y
      refine Eq.trans ?_ h2.symm
      show (K.iCycles (p + 1)).hom c = component (hP (p + 1)) q ((K.d p (p + 1)).hom y)
      rw [← hi y, hy, map_sub, map_sub, hc'', sub_zero,
        component_of_mem (hP (p + 1)) (x := (K.iCycles (p + 1)).hom c) hc]
    rw [← hi] at h1
    show (K.homologyπ (p + 1)).hom c = 0
    rw [hinj h1]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ p (p + 1))) _
  · rw [eq_top_iff]
    intro x _
    obtain ⟨c, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (K.homologyπ (p + 1))).1 inferInstance x
    have hm : (K.iCycles (p + 1)).hom c ∈
        ⨆ k, ((P (p + 1) k) ⊓ (K.d (p + 1) (p + 1 + 1)).hom.toAddMonoidHom.ker) := by
      obtain ⟨T, hT⟩ := exists_sum_component (hP (p + 1)) ((K.iCycles (p + 1)).hom c)
      rw [← hT]
      refine sum_mem fun k _ =>
        AddSubgroup.mem_iSup_of_mem k ⟨component_mem (hP (p + 1)) k _, ?_⟩
      exact (map_component (hP (p + 1)) (hP (p + 1 + 1))
        (K.d (p + 1) (p + 1 + 1)).hom.toAddMonoidHom (hd (p + 1)) k _).trans (by simp [hdd c])
    have hle : (⨆ k, (P (p + 1) k) ⊓ (K.d (p + 1) (p + 1 + 1)).hom.toAddMonoidHom.ker) ≤
        (⨆ k, (P (p + 1) k).comap (K.iCycles (p + 1)).hom.toAddMonoidHom).map
          (K.iCycles (p + 1)).hom.toAddMonoidHom := by
      rw [AddSubgroup.map_iSup]
      refine iSup_mono fun k => ?_
      rintro z ⟨hz, hz0⟩
      obtain ⟨a, rfl⟩ := hcyc z hz0
      exact ⟨a, hz, rfl⟩
    obtain ⟨a, ha, hac⟩ := hle hm
    rw [← hinj hac, ← AddSubgroup.map_iSup]
    exact ⟨a, ha, rfl⟩

end CochainComplex

namespace KhovanovB

open Diagram

namespace RankTwo

variable {R : Type u} [CommRing R] {h t : R} {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R]
  (𝒜 : ℤ → τ) [GradedRing 𝒜]

/-- **The homology of the rank two complex is bigraded.**  In every place it is the internal
direct sum of its parts of one quantum degree. -/
theorem isInternal_rankTwoHomologyPart (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (D : PD)
    (o : D.Orientation) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i : ℤ) :
    DirectSum.IsInternal fun j : ℤ => rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j := by
  refine CochainComplex.isInternal_classes (rankTwoComplex h t D o σ hσ)
    (fun n => ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X n).deg)
    (fun n => ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X n).isInternal) (fun n k m hm => ?_) i
  have h1 := GradedModuleCatB.hom_mem_deg
    ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).d n (n + 1)) hm
  simpa only [rankTwoComplex, rankTwoGradedComplex, CochainComplex.of_d] using! h1

end RankTwo

end KhovanovB
