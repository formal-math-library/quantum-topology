import Canon.Lemmas.GradedModule.InduceAdjunction
import Mathlib.Algebra.Module.Projective

/-!
# Induction along a surjection of graded rings

Along a degree-preserving surjection `φ : A → B` of rings with kernel `I` the module induced from
`M` is `M / I M`: every homogeneous element comes from one of the same degree, projectives go to
projectives, finitely generated modules to finitely generated ones, and on a projective module
the kernel of `m ↦ 1 ⊗ m` is `I M`.

## Main results

* `GradedModuleCatB.exists_induceMk_one_eq`
* `GradedModuleCatB.mem_ker_smul_top_of_induceMk_eq_zero`
* `GradedModuleCatB.projective_induce_obj`
* `GradedModuleCatB.finite_induce_obj`
-/

noncomputable section

universe u w w'

open CategoryTheory TensorProduct

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
  (M : GradedModuleCatB 𝒜)

/-- An element killed by the kernel maps to zero. -/
theorem induceMk_one_eq_zero_of_mem {m : M}
    (hm : m ∈ RingHom.ker φ • (⊤ : Submodule A M)) :
    induceMk φ.toNonUnitalRingHom M 1 m = 0 := by
  refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) fun x y hx hy => ?_
  · rw [induceMk_one_smul]
    exact (congrArg (· • induceMk φ.toNonUnitalRingHom M 1 x) (RingHom.mem_ker.1 ha)).trans
      (zero_smul B _)
  · rw [induceMk_add_right, hx, hy, add_zero]

/-- Along a surjection every element of the induced module is the class of a `1 ⊗ m`. -/
theorem surjective_induceMk_one (hsurj : Function.Surjective φ) :
    Function.Surjective (induceMk φ.toNonUnitalRingHom M 1) := fun y => by
  refine induce_induction φ.toNonUnitalRingHom M
    (motive := fun y => ∃ m, induceMk φ.toNonUnitalRingHom M 1 m = y)
    ⟨0, induceMk_zero_right _ M 1⟩ ?_ (fun b m => ?_) y
  · rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    exact ⟨x + x', induceMk_add_right _ M 1 x x'⟩
  · obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨a • m, (induceMk_one_smul _ M a m).trans (induceMk_eq_smul _ M (φ a) m).symm⟩

/-- Along a surjection every homogeneous element of the induced module is the class of `1 ⊗ m`
with `m` homogeneous of the same degree. -/
theorem exists_induceMk_one_eq (hsurj : Function.Surjective φ) {n : ℤ}
    {y : ((induce φ.toNonUnitalRingHom hφ).obj M).carrier}
    (hy : y ∈ ((induce φ.toNonUnitalRingHom hφ).obj M).deg n) :
    ∃ m ∈ M.deg n, induceMk φ.toNonUnitalRingHom M 1 m = y := by
  let η : M →+ ((induce φ.toNonUnitalRingHom hφ).obj M).carrier :=
    induceMkHom φ.toNonUnitalRingHom M 1
  obtain ⟨x, rfl⟩ := surjective_induceMk_one φ M hsurj y
  refine ⟨GradedModule.component M.isInternal n x, GradedModule.component_mem _ n x, ?_⟩
  change η (GradedModule.component M.isInternal n x) = η x
  refine Eq.trans ?_ (GradedModule.component_of_mem
    ((induce φ.toNonUnitalRingHom hφ).obj M).isInternal hy)
  have hη : ∀ l, ∀ x ∈ M.deg l, η x ∈ ((induce φ.toNonUnitalRingHom hφ).obj M).deg l :=
    fun l x hx => by
      have h := GradedModule.mk_tmul_mem_quotientTensorDeg ℬ
        (induceRel φ.toNonUnitalRingHom M) (SetLike.GradedOne.one_mem (A := ℬ)) hx
      rwa [zero_add] at h
  change _ = GradedModule.component ((induce φ.toNonUnitalRingHom hφ).obj M).isInternal n (η x)
  clear hy
  induction x using GradedModule.induction_of_isInternal M.isInternal with
  | zero => simp
  | homogeneous l x hx =>
    by_cases h : l = n
    · subst h
      rw [GradedModule.component_of_mem _ hx, GradedModule.component_of_mem _ (hη l x hx)]
    · rw [GradedModule.component_of_mem_ne _ hx h, map_zero,
        GradedModule.component_of_mem_ne _ (hη l x hx) h]
  | add x y hx' hy' => simp only [map_add, hx', hy']

/-- On a projective module only `I M` goes to zero, `I` the kernel. -/
theorem mem_ker_smul_top_of_induceMk_eq_zero [Module.Projective A M] {m : M}
    (hm : induceMk φ.toNonUnitalRingHom M 1 m = 0) :
    m ∈ RingHom.ker φ • (⊤ : Submodule A M) := by
  obtain ⟨s, hs⟩ := Module.projective_def.1 (inferInstance : Module.Projective A M)
  rw [← hs m, Finsupp.linearCombination_apply]
  refine sum_mem fun i _ => Submodule.smul_mem_smul (RingHom.mem_ker.2 ?_) Submodule.mem_top
  let g : M →+ B := (φ.toAddMonoidHom.comp (Finsupp.applyAddHom i)).comp s.toAddMonoidHom
  have hg : ∀ (a : A) (x : M), g (a • x) = φ.toNonUnitalRingHom a • g x := fun a x => by
    change φ (s (a • x) i) = φ a * φ (s x i)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  have h := congrArg (induceLift φ.toNonUnitalRingHom g hg) hm
  rw [induceLift_mk, map_zero, one_smul] at h
  exact h

/-- Induction keeps projective modules projective. -/
theorem projective_induce_obj [Module.Projective A M] :
    Module.Projective B ((induce φ.toNonUnitalRingHom hφ).obj M) := by
  obtain ⟨s, hs⟩ := Module.projective_def.1 (inferInstance : Module.Projective A M)
  let N := ((induce φ.toNonUnitalRingHom hφ).obj M).carrier
  let η : M → N := induceMk φ.toNonUnitalRingHom M 1
  let g : M →+ (N →₀ B) := (Finsupp.mapDomain.addMonoidHom η).comp
    ((Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom).comp s.toAddMonoidHom)
  have hg : ∀ (a : A) (x : M), g (a • x) = φ.toNonUnitalRingHom a • g x := fun a x => by
    change Finsupp.mapDomain η (Finsupp.mapRange φ (map_zero φ) (s (a • x))) =
      φ a • Finsupp.mapDomain η (Finsupp.mapRange φ (map_zero φ) (s x))
    rw [map_smul, ← Finsupp.mapDomain_smul]
    congr 1
    ext i
    simp
  refine Module.projective_def.2 ⟨(induceLift φ.toNonUnitalRingHom g hg : N →ₗ[B] N →₀ B),
    fun y => ?_⟩
  refine induce_induction φ.toNonUnitalRingHom M (motive := fun y =>
      Finsupp.linearCombination B (id : N → N) (induceLift φ.toNonUnitalRingHom g hg y) = y)
    (by rw [map_zero, map_zero]; rfl) (fun y z hy hz => ?_) (fun b m => ?_) y
  · rw [map_add, map_add, hy, hz]; rfl
  · rw [induceLift_mk, map_smul]
    refine Eq.trans (congrArg (b • ·) ?_) (induceMk_eq_smul _ M b m).symm
    change Finsupp.linearCombination B id (Finsupp.mapDomain η
      (Finsupp.mapRange φ (map_zero φ) (s m))) = η m
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    refine (Finsupp.sum_mapRange_index fun i => zero_smul B ((id ∘ η) i)).trans ?_
    conv_rhs => rw [← hs m, Finsupp.linearCombination_apply]
    refine Eq.trans (Finsupp.sum_congr fun i _ => ?_)
      (map_finsuppSum (induceMkHom φ.toNonUnitalRingHom M 1) (s m) fun i a => a • i).symm
    exact (induceMk_one_smul φ.toNonUnitalRingHom M (s m i) i).symm

/-- Induction along a surjection keeps finitely generated modules finitely generated. -/
theorem finite_induce_obj [Module.Finite A M] (hsurj : Function.Surjective φ) :
    Module.Finite B ((induce φ.toNonUnitalRingHom hφ).obj M) := by
  let := Module.compHom ((induce φ.toNonUnitalRingHom hφ).obj M).carrier φ
  let η : M →ₗ[A] ((induce φ.toNonUnitalRingHom hφ).obj M).carrier :=
    { toFun := induceMk φ.toNonUnitalRingHom M 1
      map_add' := induceMk_add_right _ M 1
      map_smul' := induceMk_one_smul _ M }
  have : Module.Finite A ((induce φ.toNonUnitalRingHom hφ).obj M).carrier :=
    Module.Finite.of_surjective η (surjective_induceMk_one φ M hsurj)
  obtain ⟨t, ht⟩ := this.fg_top
  refine ⟨⟨t, eq_top_iff.2 fun y hy' => ?_⟩⟩
  clear hy'
  have hy : y ∈ Submodule.span A (t : Set _) := ht ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (φ a) hx

end GradedModuleCatB
