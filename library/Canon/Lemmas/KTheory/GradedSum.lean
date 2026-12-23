import Canon.Lemmas.KTheory.GradedK0
import Canon.Lemmas.KTheory.GradedVectorSpace

/-!
# The class of a finite direct sum of graded modules

A bijective degree-preserving linear map of graded modules is an isomorphism of graded modules:
its inverse preserves the degrees, as an injective degree-preserving map reflects them
(`GradedModuleCatB.mem_deg_of_injective`, `GradedModuleCatB.isoOfBijective`). Hence a finitely
generated graded projective module `X` that is the direct sum of the images of finitely many
injective degree-preserving linear maps `g j : P j → X` has the class `∑ⱼ [P j]` in the
Grothendieck group (`KTheory.GradedK0.of_eq_sum_of_bijective`).
-/

universe u w

open CategoryTheory CategoryTheory.Limits

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- An injective degree-preserving linear map reflects the degrees: an element with a
homogeneous image of degree `n` is homogeneous of degree `n`. -/
theorem mem_deg_of_injective {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)
    (hf : Function.Injective f.1) {n : ℤ} {x : M} (hx : f.1 x ∈ N.deg n) : x ∈ M.deg n := by
  classical
  let _ : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  let _ : DirectSum.Decomposition N.deg := N.isInternal.chooseDecomposition
  have h1 : ∀ m, f.1 (DirectSum.decompose M.deg x m : M) =
      (DirectSum.decompose N.deg (f.1 x) m : N) := fun m => by
    conv_rhs => rw [← DirectSum.sum_support_decompose M.deg x, map_sum, DirectSum.decompose_sum,
      DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single m]
    · rw [DirectSum.decompose_of_mem_same _ (f.2 m _ (SetLike.coe_mem _))]
    · intro i _ him
      rw [DirectSum.decompose_of_mem_ne _ (f.2 i _ (SetLike.coe_mem _)) him]
    · intro hm
      rw [DFinsupp.notMem_support_iff.1 hm]
      simp
  have h2 : ∀ m, m ≠ n → (DirectSum.decompose M.deg x m : M) = 0 := fun m hm => by
    refine hf ?_
    rw [h1, DirectSum.decompose_of_mem_ne _ hx (Ne.symm hm), map_zero]
  rw [← DirectSum.sum_support_decompose M.deg x]
  refine sum_mem fun m _ => ?_
  by_cases hm : m = n
  · subst hm
    exact SetLike.coe_mem _
  · rw [h2 m hm]
    exact zero_mem _

/-- A bijective degree-preserving linear map is an isomorphism of graded modules. -/
noncomputable def isoOfBijective {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)
    (hf : Function.Bijective f.1) : M ≅ N :=
  isoOfLinearEquiv (LinearEquiv.ofBijective f.1 hf)
    fun n _ => ⟨fun hx => f.2 n _ hx, fun hx => mem_deg_of_injective f hf.1 hx⟩

/-- A finite sum of degree-preserving linear maps is evaluated termwise. -/
theorem sum_val_apply {M N : GradedModuleCatB 𝒜} {J : Type*} (s : Finset J) (h : J → (M ⟶ N))
    (x : M) : (∑ j ∈ s, h j).1 x = ∑ j ∈ s, (h j).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_val,
      LinearMap.add_apply, ih]

end GradedModuleCatB

namespace KTheory.GradedK0

open GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A finitely generated graded projective module `X` that is the direct sum of the images of
finitely many injective degree-preserving linear maps `g j : P j → X` has the sum of the
classes of the `P j` as its class. -/
theorem of_eq_sum_of_bijective {J : Type} [Fintype J] (X : (isFGProjective 𝒜).FullSubcategory)
    (P : J → (isFGProjective 𝒜).FullSubcategory) (g : ∀ j, (P j).obj ⟶ X.obj)
    (hinj : ∀ p : ∀ j, (P j).obj, ∑ j, (g j).1 (p j) = 0 → ∀ j, p j = 0)
    (hsurj : ∀ x : X.obj, ∃ p : ∀ j, (P j).obj, ∑ j, (g j).1 (p j) = x) :
    (SplitK0.of X : GradedK0 𝒜) = ∑ j, SplitK0.of (P j) := by
  classical
  let d : ⨁ P ⟶ X := biproduct.desc fun j => ObjectProperty.homMk (g j)
  have ha : ∀ y : (⨁ P).obj,
      ∑ j, (biproduct.ι P j).hom.1 ((biproduct.π P j).hom.1 y) = y := fun y => by
    have h := congrArg (fun f : ⨁ P ⟶ ⨁ P => ((isFGProjective 𝒜).ι.map f).1 y)
      (biproduct.total (f := P))
    simp only [Functor.map_sum, Functor.map_comp] at h
    rw [sum_val_apply] at h
    exact h
  have hb : ∀ (j : J) (z : (P j).obj), d.hom.1 ((biproduct.ι P j).hom.1 z) = (g j).1 z :=
    fun j z => congrArg (fun f : P j ⟶ X => f.hom.1 z)
      (biproduct.ι_desc (fun j => ObjectProperty.homMk (g j)) j)
  have hd : ∀ y : (⨁ P).obj, d.hom.1 y = ∑ j, (g j).1 ((biproduct.π P j).hom.1 y) := fun y => by
    conv_lhs => rw [← ha y, map_sum]
    exact Finset.sum_congr rfl fun j _ => hb j _
  have hbij : Function.Bijective d.hom.1 := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun x => ?_⟩
    · rw [hd] at hy
      have h0 := hinj _ hy
      rw [← ha y]
      exact Finset.sum_eq_zero fun j _ => by rw [h0 j, map_zero]
    · obtain ⟨p, rfl⟩ := hsurj x
      refine ⟨∑ j, (biproduct.ι P j).hom.1 (p j), ?_⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => hb j _
  rw [← SplitK0.of_biproduct P]
  exact (of_iso (isoOfBijective d.hom hbij)).symm

end KTheory.GradedK0
