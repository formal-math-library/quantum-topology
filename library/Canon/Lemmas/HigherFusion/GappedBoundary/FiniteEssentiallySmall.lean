/-
Finite abelian categories are essentially small and finitely cocomplete.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Finite abelian categories as objects of the 2-category of finitely cocomplete categories

In a finite linear abelian category every object is a quotient of a finite direct sum of projective
objects that cover the simple ones, so it is the cokernel of a morphism between two such sums. So
the category is essentially small; being abelian, it has all finite colimits. So finite tensor
categories and finite bimodule categories are cells of `Alg_1(Cat_ℂ)`.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits

universe w v u

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} (P : ι → C)

open ZeroObject in
/-- The direct sum of a finite list of members of a family of objects. -/
noncomputable def listSum : List ι → C
  | [] => 0
  | i :: l => P i ⊞ listSum l

/-- If a family of projective objects covers all simple objects, then every object of finite length
is a quotient of a direct sum of a finite list of its members. -/
theorem exists_epi_listSum [∀ i, Projective (P i)]
    (hP : ∀ Z : C, Simple Z → ∃ (i : ι) (p : P i ⟶ Z), Epi p) {X : C}
    (hX : TensorCat.HasFiniteLength X) : ∃ (l : List ι) (q : listSum P l ⟶ X), Epi q := by
  induction hX with
  | zero X hX => exact ⟨[], 0, ⟨fun _ _ _ => hX.eq_of_src _ _⟩⟩
  | @step X Y Z i p w hi hp _ hZ ih =>
    obtain ⟨l, q, hq⟩ := ih
    obtain ⟨j, r, hr⟩ := hP Z hZ
    obtain ⟨hp⟩ := hp
    have : Epi p := Cofork.IsColimit.epi hp
    refine ⟨j :: l, biprod.desc (Projective.factorThru r p) (q ≫ i),
      Preadditive.epi_of_cancel_zero _ fun f hf => ?_⟩
    have h₁ : Projective.factorThru r p ≫ f = 0 :=
      (biprod.inl_desc_assoc _ _ _).symm.trans ((biprod.inl ≫= hf).trans comp_zero)
    have h₂ : (q ≫ i) ≫ f = 0 :=
      (biprod.inr_desc_assoc _ _ _).symm.trans ((biprod.inr ≫= hf).trans comp_zero)
    rw [Category.assoc, ← comp_zero, cancel_epi] at h₂
    obtain ⟨g, rfl⟩ := CokernelCofork.IsColimit.desc' hp f h₂
    have h₃ : r ≫ g = 0 := by
      rw [← Projective.factorThru_comp r p, Category.assoc]
      exact h₁
    rw [← comp_zero, cancel_epi] at h₃
    exact h₃ ▸ comp_zero

end Abelian

/-- A finite linear abelian category is essentially small. -/
theorem essentiallySmall_of_isFiniteAbelian (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [TensorCat.IsFiniteAbelian k C] : EssentiallySmall.{v} C := by
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨n, S, -, hS⟩ := TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := C)
  let P (i : Fin n) := Projective.over (S i)
  have key (X : C) : ∃ (l : List (Fin n)) (q : listSum P l ⟶ X), Epi q :=
    exists_epi_listSum P (fun Z hZ => (hS Z hZ).imp fun i ⟨e⟩ => ⟨Projective.π _ ≫ e.inv,
      inferInstance⟩) (TensorCat.IsLocallyFinite.hasFiniteLength k X)
  let F (s : Σ l l' : List (Fin n), listSum P l ⟶ listSum P l') : Skeleton C :=
    toSkeleton (cokernel s.2.2)
  refine (essentiallySmall_iff C).2 ⟨small_of_surjective (f := F) fun X => ?_, inferInstance⟩
  obtain ⟨l, q, hq⟩ := key ((fromSkeleton C).obj X)
  obtain ⟨l', q', hq'⟩ := key (kernel q)
  refine ⟨⟨l', l, q' ≫ kernel.ι q⟩, (congr_toSkeleton_of_iso (cokernelEpiComp q' (kernel.ι q) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso (Abelian.epiIsCokernelOfKernel _
      (limit.isLimit _)))).trans (toSkeleton_fromSkeleton_obj X)⟩

/-- A finite linear abelian category has all finite colimits. -/
theorem hasFiniteColimits_of_isFiniteAbelian (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [TensorCat.IsFiniteAbelian k C] :
    HasFiniteColimits C := by
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  infer_instance

end HigherFusion
